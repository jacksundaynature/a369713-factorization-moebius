import ClassificationCor

/-!
# Proposition 3.7 (local isomorphisms)

A local isomorphism `V_B ≅ V_{ψ B}` acting on non-unit blocks by `ψ` (`LocalIso ψ B`) is, on a
block `B` of degree `≥ 3`, induced by an injective map of the colours of `B`, except on a block
`B = u²v` of shape `(2,1)`, where it may also be such a map composed with the exchange
`u² ↔ uv` (`localIso_deg3`). The proof uses only that `ψ` is a bijection `M(B) → M(ψ B)` which
preserves and reflects `≤` (hence the degree); the colour of `B / c` is read off the coatom
`ψ (B / c)`, and the multiplicities come from the degree-`(n-2)` part, together with the shape
recovery `shape_eq_of_iso` for the shape `(n-1,1)`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section localIsoSec

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem eq_erase_of_le_card {Y X : Multiset β} (hle : X ≤ Y) (hc : X.card + 1 = Y.card) :
    ∃ d ∈ Y, X = Y.erase d := by
  have h1 : (Y - X).card = 1 := by
    rw [Multiset.card_sub hle]; omega
  obtain ⟨d, hd⟩ := Multiset.card_eq_one.mp h1
  have hY : Y = d ::ₘ X := by
    rw [← Multiset.singleton_add, ← hd, tsub_add_cancel_of_le hle]
  refine ⟨d, by rw [hY]; exact Multiset.mem_cons_self d X, ?_⟩
  rw [hY, Multiset.erase_cons_head]

theorem erase_inj_of_mem {Y : Multiset β} {d d' : β} (hd : d ∈ Y) (hd' : d' ∈ Y)
    (h : Y.erase d = Y.erase d') : d = d' := by
  have e1 := Multiset.cons_erase hd
  have e2 := Multiset.cons_erase hd'
  rw [h] at e1
  exact (Multiset.cons_inj_left _).mp (e1.trans e2.symm)

theorem sub_cons' (s t : Multiset β) (a : β) : s - (a ::ₘ t) = (s - t).erase a := by
  rw [← Multiset.singleton_add, add_comm, ← tsub_tsub, Multiset.sub_singleton]

theorem cons_le_of_mem_sub {s t : Multiset β} {a : β} (ht : t ≤ s) (ha : a ∈ s - t) :
    a ::ₘ t ≤ s := by
  rw [Multiset.le_iff_count]
  intro x
  have hcp := Multiset.count_pos.mpr ha
  rw [Multiset.count_sub] at hcp
  by_cases hx : x = a
  · rw [hx, Multiset.count_cons_self]; omega
  · rw [Multiset.count_cons_of_ne hx]; exact Multiset.le_iff_count.mp ht x

theorem rep_add_rep_le (B : Multiset α) {x c : α} (h : x ≠ c) {m k : ℕ} (hm : m ≤ B.count x)
    (hk : k ≤ B.count c) : Multiset.replicate m x + Multiset.replicate k c ≤ B := by
  rw [Multiset.le_iff_count]
  intro y
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hy : x = y
  · subst hy; simp [Ne.symm h]; exact hm
  · by_cases hyc : c = y
    · subst hyc; simp [hy]; exact hk
    · simp [hy, hyc]

theorem count_add_count_le (B : Multiset α) {x c : α} (h : x ≠ c) :
    B.count x + B.count c ≤ B.card := by
  have := Multiset.card_le_card (rep_add_rep_le B h le_rfl le_rfl)
  simpa using this

/-- Strictly monotone maps from a down-closed family of non-unit multisets do not lower the
degree. -/
theorem card_le_of_strictMono {γ δ : Type*} [DecidableEq γ] (P : Multiset γ → Prop)
    (hP2 : ∀ D, P D → 2 ≤ D.card) (hdown : ∀ D, P D → 3 ≤ D.card → ∀ a ∈ D, P (D.erase a))
    (f : Multiset γ → Multiset δ) (hf2 : ∀ D, P D → 2 ≤ (f D).card)
    (hmono : ∀ D T, P D → P T → D < T → f D < f T) : ∀ D, P D → D.card ≤ (f D).card := by
  classical
  suffices H : ∀ n, ∀ D, D.card = n → P D → D.card ≤ (f D).card from fun D hD => H _ D rfl hD
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hn hD
    by_cases h3 : 3 ≤ n
    · obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < D.card)
      have hP' := hdown D hD (by omega) a ha
      have hlt := hmono _ _ hP' hD (Multiset.erase_lt.mpr ha)
      have h1 := Multiset.card_lt_card hlt
      have hc := Multiset.card_erase_add_one ha
      have := ih (D.erase a).card (by omega) (D.erase a) rfl hP'
      omega
    · have := hf2 D hD
      have := hP2 D hD
      omega

/-- Basic facts of a local isomorphism: `ψ` maps `M(B)` into `M(ψ B)`, injectively and onto. -/
theorem localIso_facts (ψ : Multiset α → Multiset β) {B : Multiset α} (h : LocalIso ψ B) :
    (∀ D, 2 ≤ D.card → D ≤ B → 2 ≤ (ψ D).card ∧ ψ D ≤ ψ B) ∧
    (∀ D D', 2 ≤ D.card → D ≤ B → 2 ≤ D'.card → D' ≤ B → ψ D = ψ D' → D = D') ∧
    (∀ E, 2 ≤ E.card → E ≤ ψ B → ∃ D, 2 ≤ D.card ∧ D ≤ B ∧ ψ D = E) := by
  obtain ⟨hB0, hψB0, Θ, hΘ⟩ := h
  have single : ∀ D, 2 ≤ D.card → D ≤ B →
      ∃ z : Set.Iic (oneBlock B hB0), nonunit z.1.blocks = {D} := by
    intro D h2 hDB
    obtain ⟨z, hz, hnz⟩ :=
      exists_single_le (oneBlock B hB0) ((inM_oneBlock_iff hB0 D).mpr ⟨h2, hDB⟩)
    exact ⟨⟨z, hz⟩, hnz⟩
  refine ⟨?_, ?_, ?_⟩
  · intro D h2 hDB
    obtain ⟨z, hz⟩ := single D h2 hDB
    have hw := hΘ z
    rw [hz, Multiset.map_singleton] at hw
    have hmem : ψ D ∈ nonunit (Θ z).1.blocks := by
      rw [hw]; exact Multiset.mem_singleton_self _
    exact (inM_oneBlock_iff hψB0 _).mp (inM_of_le (Θ z).2 hmem)
  · intro D D' h2 hDB h2' hDB' e
    obtain ⟨z, hz⟩ := single D h2 hDB
    obtain ⟨z', hz'⟩ := single D' h2' hDB'
    have hzz : z = z' := by
      apply Θ.injective
      apply Subtype.ext
      apply eq_of_nonunit_eq
      rw [hΘ z, hΘ z', hz, hz', Multiset.map_singleton, Multiset.map_singleton, e]
    rw [hzz, hz'] at hz
    exact (Multiset.singleton_inj.mp hz).symm
  · intro E h2 hEB
    obtain ⟨w, hw, hnw⟩ :=
      exists_single_le (oneBlock (ψ B) hψB0) ((inM_oneBlock_iff hψB0 E).mpr ⟨h2, hEB⟩)
    have hz := hΘ (Θ.symm ⟨w, hw⟩)
    rw [Θ.apply_symm_apply] at hz
    change nonunit w.blocks = _ at hz
    rw [hnw] at hz
    have hc : (nonunit (Θ.symm ⟨w, hw⟩).1.blocks).card = 1 := by
      have := congrArg Multiset.card hz
      simp only [Multiset.card_singleton, Multiset.card_map] at this
      omega
    obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp hc
    rw [hD, Multiset.map_singleton] at hz
    have hDm : D ∈ nonunit (Θ.symm ⟨w, hw⟩).1.blocks := by
      rw [hD]; exact Multiset.mem_singleton_self _
    obtain ⟨h2D, hDB⟩ := (inM_oneBlock_iff hB0 D).mp (inM_of_le (Θ.symm ⟨w, hw⟩).2 hDm)
    exact ⟨D, h2D, hDB, (Multiset.singleton_inj.mp hz).symm⟩

/-- A local isomorphism preserves and reflects divisibility on `M(B)`. -/
theorem localIso_le_iff (ψ : Multiset α → Multiset β) {B : Multiset α} (h : LocalIso ψ B)
    {D T : Multiset α} (hD2 : 2 ≤ D.card) (hDB : D ≤ B) (hT2 : 2 ≤ T.card) (hTB : T ≤ B) :
    D ≤ T ↔ ψ D ≤ ψ T := by
  have hinj : Set.InjOn ψ {D | 2 ≤ D.card ∧ D ≤ B} := fun D hD D' hD' e =>
    (localIso_facts ψ h).2.1 D D' hD.1 hD.2 hD'.1 hD'.2 e
  have := condA_of_localIso ψ hinj h T hT2 hTB {D} (by simpa using ⟨hD2, hDB⟩)
  simpa using this

/-- A local isomorphism preserves the degree on `M(B)`. -/
theorem localIso_card (ψ : Multiset α → Multiset β) {B : Multiset α} (h : LocalIso ψ B) :
    ∀ D, 2 ≤ D.card → D ≤ B → (ψ D).card = D.card := by
  classical
  obtain ⟨hmap, hinj, hsurj⟩ := localIso_facts ψ h
  have h1 := card_le_of_strictMono (fun D => 2 ≤ D.card ∧ D ≤ B) (fun D hD => hD.1)
    (fun D hD h3 a ha => ⟨by have := Multiset.card_erase_add_one ha; omega,
      (Multiset.erase_le a D).trans hD.2⟩) ψ (fun D hD => (hmap D hD.1 hD.2).1)
    (fun D T hD hT hlt => lt_of_le_of_ne
      ((localIso_le_iff ψ h hD.1 hD.2 hT.1 hT.2).mp hlt.le)
      (fun e => hlt.ne (hinj D T hD.1 hD.2 hT.1 hT.2 e)))
  let g : Multiset β → Multiset α := fun E =>
    if hE : ∃ D, 2 ≤ D.card ∧ D ≤ B ∧ ψ D = E then hE.choose else 0
  have hg : ∀ E, 2 ≤ E.card → E ≤ ψ B → (2 ≤ (g E).card ∧ g E ≤ B) ∧ ψ (g E) = E := by
    intro E h2 hE
    have hex := hsurj E h2 hE
    have : g E = hex.choose := dif_pos hex
    rw [this]
    exact ⟨⟨hex.choose_spec.1, hex.choose_spec.2.1⟩, hex.choose_spec.2.2⟩
  have h2 := card_le_of_strictMono (fun E => 2 ≤ E.card ∧ E ≤ ψ B) (fun E hE => hE.1)
    (fun E hE h3 a ha => ⟨by have := Multiset.card_erase_add_one ha; omega,
      (Multiset.erase_le a E).trans hE.2⟩) g (fun E hE => (hg E hE.1 hE.2).1.1)
    (fun E T hE hT hlt => by
      obtain ⟨⟨a1, a2⟩, a3⟩ := hg E hE.1 hE.2
      obtain ⟨⟨b1, b2⟩, b3⟩ := hg T hT.1 hT.2
      refine lt_of_le_of_ne ((localIso_le_iff ψ h a1 a2 b1 b2).mpr ?_) ?_
      · rw [a3, b3]; exact hlt.le
      · intro e
        apply hlt.ne
        rw [← a3, ← b3, e])
  intro D hD2 hDB
  obtain ⟨hψ2, hψB⟩ := hmap D hD2 hDB
  have hc2 := h2 (ψ D) ⟨hψ2, hψB⟩
  obtain ⟨⟨c1, c2⟩, c3⟩ := hg (ψ D) hψ2 hψB
  have hgD : g (ψ D) = D := hinj _ _ c1 c2 hD2 hDB c3
  rw [hgD] at hc2
  have hc1 := h1 D ⟨hD2, hDB⟩
  omega

/-- **Proposition 3.7, degree `≥ 3`.** A local isomorphism on a block `B` with `|B| ≥ 3` is
induced by a map `σ` of colours, injective on the colours of `B`; or `B = u²v` (shape `(2,1)`)
and it is such a map (`u ↦ a`, `v ↦ b`) composed with the exchange `u² ↔ uv`. (The elements of
`M(u²v)` are `u²`, `uv`, `u²v`, so the second alternative describes `ψ` on all of `M(B)`.) -/
theorem localIso_deg3 (ψ : Multiset α → Multiset β) {B : Multiset α} (h : LocalIso ψ B)
    (h3 : 3 ≤ B.card) :
    (∃ σ : α → β, Set.InjOn σ {a | a ∈ B} ∧ ∀ D, D ≤ B → 2 ≤ D.card → ψ D = D.map σ) ∨
    (∃ u v : α, ∃ a b : β, u ≠ v ∧ a ≠ b ∧ B = {u, u, v} ∧
      ψ {u, u} = {a, b} ∧ ψ {u, v} = {a, a} ∧ ψ B = {a, a, b}) := by
  obtain ⟨hmap, hinj, hsurj⟩ := localIso_facts ψ h
  have hcard := localIso_card ψ h
  have hle : ∀ {D T : Multiset α}, 2 ≤ D.card → D ≤ B → 2 ≤ T.card → T ≤ B →
      (D ≤ T ↔ ψ D ≤ ψ T) := fun hD2 hDB hT2 hTB => localIso_le_iff ψ h hD2 hDB hT2 hTB
  have hcB : (ψ B).card = B.card := hcard B (by omega) le_rfl
  obtain ⟨d0, hd0⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (ψ B).card)
  -- the colour map, read off the coatoms `B / c`
  have hσex : ∀ c, ∃ d, c ∈ B → d ∈ ψ B ∧ ψ (B.erase c) = (ψ B).erase d := by
    intro c
    by_cases hc : c ∈ B
    · have hc1 := Multiset.card_erase_add_one hc
      have h2 : 2 ≤ (B.erase c).card := by omega
      have hl : ψ (B.erase c) ≤ ψ B := (hmap _ h2 (Multiset.erase_le c B)).2
      have hcc := hcard (B.erase c) h2 (Multiset.erase_le c B)
      obtain ⟨d, hd, e⟩ := eq_erase_of_le_card hl (by omega)
      exact ⟨d, fun _ => ⟨hd, e⟩⟩
    · exact ⟨d0, fun h' => absurd h' hc⟩
  choose σ hσ using hσex
  have hσinj : ∀ c ∈ B, ∀ e ∈ B, σ c = σ e → c = e := by
    intro c hc e he hce
    have hc1 := Multiset.card_erase_add_one hc
    have he1 := Multiset.card_erase_add_one he
    have := hinj (B.erase c) (B.erase e) (by omega) (Multiset.erase_le c B) (by omega)
      (Multiset.erase_le e B) (by rw [(hσ c hc).2, (hσ e he).2, hce])
    exact erase_inj_of_mem hc he this
  have hσinj' : Set.InjOn σ {a | a ∈ B} := fun c hc e he hce => hσinj c hc e he hce
  have hσsurj : ∀ d ∈ ψ B, ∃ e ∈ B, σ e = d := by
    intro d hd
    have hc1 := Multiset.card_erase_add_one hd
    obtain ⟨D, hD2, hDB, hψD⟩ := hsurj ((ψ B).erase d) (by omega) (Multiset.erase_le d _)
    have hcD := hcard D hD2 hDB
    rw [hψD] at hcD
    obtain ⟨e, he, rfl⟩ := eq_erase_of_le_card hDB (by omega)
    refine ⟨e, he, erase_inj_of_mem (hσ e he).1 hd ?_⟩
    rw [← (hσ e he).2, hψD]
  have hS : ∀ F, F ≤ B → F.card + 2 ≤ B.card → 2 ≤ (B - F).card ∧ B - F ≤ B :=
    fun F hF hFc => ⟨by rw [Multiset.card_sub hF]; omega, tsub_le_self⟩
  -- `ψ (B - E) = ψ B - σ(E)` for `|E| ≤ |B| - 2`
  have key : ∀ k, ∀ E, E.card = k → E ≤ B → k + 2 ≤ B.card →
      E.map σ ≤ ψ B ∧ ψ (B - E) = ψ B - E.map σ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro E hEk hEB hk
      have dist : ∀ E', E'.card = k → E' ≤ B → ∀ c ∈ E', ∀ e ∈ E', c ≠ e →
          E'.map σ ≤ ψ B ∧ ψ (B - E') = ψ B - E'.map σ := by
        intro E' hk' hE'B c hc e he hce
        have hc1 := Multiset.card_erase_add_one hc
        have he1 := Multiset.card_erase_add_one he
        have hE1B : E'.erase c ≤ B := (Multiset.erase_le c E').trans hE'B
        have hE2B : E'.erase e ≤ B := (Multiset.erase_le e E').trans hE'B
        obtain ⟨m1, i1⟩ := ih _ (by omega) (E'.erase c) rfl hE1B (by omega)
        obtain ⟨m2, i2⟩ := ih _ (by omega) (E'.erase e) rfl hE2B (by omega)
        have hσce : σ c ≠ σ e := fun h' => hce (hσinj c (Multiset.mem_of_le hE'B hc) e
          (Multiset.mem_of_le hE'B he) h')
        have eqc : E'.map σ = σ c ::ₘ (E'.erase c).map σ := by
          rw [← Multiset.map_cons, Multiset.cons_erase hc]
        have eqe : E'.map σ = σ e ::ₘ (E'.erase e).map σ := by
          rw [← Multiset.map_cons, Multiset.cons_erase he]
        have hcount : ∀ b, (E'.map σ).count b = ((E'.erase c).map σ).count b ∨
            (E'.map σ).count b = ((E'.erase e).map σ).count b := by
          intro b
          by_cases hb : b = σ c
          · right; rw [eqe, Multiset.count_cons_of_ne (by rw [hb]; exact hσce)]
          · left; rw [eqc, Multiset.count_cons_of_ne hb]
        have hmap' : E'.map σ ≤ ψ B := by
          rw [Multiset.le_iff_count]
          intro b
          rcases hcount b with h' | h' <;> rw [h']
          · exact Multiset.le_iff_count.mp m1 b
          · exact Multiset.le_iff_count.mp m2 b
        refine ⟨hmap', ?_⟩
        obtain ⟨hS0, hS0B⟩ := hS E' hE'B (by omega)
        obtain ⟨hS1, hS1B⟩ := hS (E'.erase c) hE1B (by omega)
        obtain ⟨hS2, hS2B⟩ := hS (E'.erase e) hE2B (by omega)
        have l1 : ψ (B - E') ≤ ψ (B - E'.erase c) :=
          (hle hS0 hS0B hS1 hS1B).mp (tsub_le_tsub_left (Multiset.erase_le c E') B)
        have l2 : ψ (B - E') ≤ ψ (B - E'.erase e) :=
          (hle hS0 hS0B hS2 hS2B).mp (tsub_le_tsub_left (Multiset.erase_le e E') B)
        rw [i1] at l1
        rw [i2] at l2
        apply Multiset.eq_of_le_of_card_le
        · rw [Multiset.le_iff_count]
          intro b
          rw [Multiset.count_sub]
          rcases hcount b with h' | h' <;> rw [h', ← Multiset.count_sub]
          · exact Multiset.le_iff_count.mp l1 b
          · exact Multiset.le_iff_count.mp l2 b
        · have a1 := Multiset.card_sub hmap'
          have a2 := hcard _ hS0 hS0B
          have a3 := Multiset.card_sub hE'B
          rw [Multiset.card_map] at a1
          omega
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · interval_cases k
        · rw [Multiset.card_eq_zero] at hEk
          subst hEk
          simp
        · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp hEk
          have hc : c ∈ B := Multiset.singleton_le.mp hEB
          refine ⟨by simpa using (hσ c hc).1, ?_⟩
          rw [Multiset.map_singleton, Multiset.sub_singleton, Multiset.sub_singleton,
            (hσ c hc).2]
      · obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < E.card)
        by_cases hex : ∃ e ∈ E, e ≠ c
        · obtain ⟨e, he, hne⟩ := hex
          exact dist E hEk hEB c hc e he (Ne.symm hne)
        · push Not at hex
          have hc1 := Multiset.card_erase_add_one hc
          have hE1B : E.erase c ≤ B := (Multiset.erase_le c E).trans hEB
          obtain ⟨m1, i1⟩ := ih _ (by omega) (E.erase c) rfl hE1B (by omega)
          obtain ⟨hS0, hS0B⟩ := hS E hEB (by omega)
          obtain ⟨hS1, hS1B⟩ := hS (E.erase c) hE1B (by omega)
          have l1 : ψ (B - E) ≤ ψ (B - E.erase c) :=
            (hle hS0 hS0B hS1 hS1B).mp (tsub_le_tsub_left (Multiset.erase_le c E) B)
          have cc : (ψ (B - E)).card + 1 = (ψ (B - E.erase c)).card := by
            rw [hcard _ hS0 hS0B, hcard _ hS1 hS1B, Multiset.card_sub hEB,
              Multiset.card_sub hE1B]
            omega
          obtain ⟨d, hd, hdE⟩ := eq_erase_of_le_card l1 cc
          rw [i1] at hd hdE
          have hdB : d ∈ ψ B := Multiset.mem_of_le tsub_le_self hd
          obtain ⟨e, heB, rfl⟩ := hσsurj d hdB
          have hEeq : E.map σ = σ c ::ₘ (E.erase c).map σ := by
            rw [← Multiset.map_cons, Multiset.cons_erase hc]
          by_cases hec : e = c
          · rw [hec] at hd hdE
            refine ⟨?_, ?_⟩
            · rw [hEeq]; exact cons_le_of_mem_sub m1 hd
            · rw [hdE, hEeq, sub_cons']
          · exfalso
            have hcE1 : c ∈ E.erase c := by
              obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp
                (by omega : 0 < (E.erase c).card)
              have := hex x (Multiset.mem_of_le (Multiset.erase_le c E) hx)
              rw [this] at hx
              exact hx
            have heE1 : e ∉ E.erase c := fun h' =>
              hec (hex e (Multiset.mem_of_le (Multiset.erase_le c E) h'))
            have hE'B : e ::ₘ E.erase c ≤ B := by
              rw [Multiset.le_iff_count]
              intro x
              by_cases hxe : x = e
              · rw [hxe, Multiset.count_cons_self, Multiset.count_eq_zero.mpr heE1]
                exact Multiset.count_pos.mpr heB
              · rw [Multiset.count_cons_of_ne hxe]
                exact Multiset.le_iff_count.mp hE1B x
            have dE' := dist (e ::ₘ E.erase c) (by rw [Multiset.card_cons]; omega) hE'B c
              (Multiset.mem_cons_of_mem hcE1) e (Multiset.mem_cons_self e _) (Ne.symm hec)
            obtain ⟨hS3, hS3B⟩ := hS _ hE'B (by rw [Multiset.card_cons]; omega)
            have heq : ψ (B - (e ::ₘ E.erase c)) = ψ (B - E) := by
              rw [dE'.2, hdE, Multiset.map_cons, sub_cons']
            have hBB := hinj _ _ hS3 hS3B hS0 hS0B heq
            have hEE : e ::ₘ E.erase c = E := by
              rw [← tsub_tsub_cancel_of_le hE'B, hBB, tsub_tsub_cancel_of_le hEB]
            have : e ∈ E := by rw [← hEE]; exact Multiset.mem_cons_self e _
            exact hec (hex e this)
  -- from `ψ B = σ(B)` to the conclusion
  have hD : ∀ D, D ≤ B → 2 ≤ D.card → ψ D = ψ B - (B - D).map σ := by
    intro D hDB hD2
    have := (key _ (B - D) rfl tsub_le_self (by rw [Multiset.card_sub hDB]; omega)).2
    rwa [tsub_tsub_cancel_of_le hDB] at this
  have hfin : ψ B = B.map σ → ∀ D, D ≤ B → 2 ≤ D.card → ψ D = D.map σ := by
    intro hB D hDB hD2
    have e : B.map σ = D.map σ + (B - D).map σ := by
      rw [← Multiset.map_add, add_tsub_cancel_of_le hDB]
    rw [hD D hDB hD2, hB, e, add_tsub_cancel_right]
  have hcnt : ∀ c ∈ B, B.count c + 2 ≤ B.card → B.count c ≤ (ψ B).count (σ c) := by
    intro c hc hm
    have hrep : Multiset.replicate (B.count c) c ≤ B :=
      Multiset.le_count_iff_replicate_le.mp le_rfl
    have := (key _ _ rfl hrep (by rw [Multiset.card_replicate]; omega)).1
    rw [Multiset.map_replicate] at this
    exact Multiset.le_count_iff_replicate_le.mpr this
  have hmapLe : (∀ c ∈ B, B.count c ≤ (ψ B).count (σ c)) → ψ B = B.map σ := by
    intro h'
    symm
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_count]
      intro b
      by_cases hb : b ∈ B.map σ
      · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
        rw [Multiset.count_map_eq_count σ B hσinj' c hc]
        exact h' c hc
      · rw [Multiset.count_eq_zero.mpr hb]
        exact Nat.zero_le _
    · rw [Multiset.card_map, hcB]
  have hone : ∀ x ∈ B, 1 ≤ (ψ B).count (σ x) := fun x hx =>
    Multiset.count_pos.mpr (hσ x hx).1
  by_cases hall : ∀ c ∈ B, B.count c + 2 ≤ B.card
  · exact Or.inl ⟨σ, hσinj', hfin (hmapLe fun c hc => hcnt c hc (hall c hc))⟩
  push Not at hall
  obtain ⟨c, hc, hcbig⟩ := hall
  have hcle : B.count c ≤ B.card := Multiset.count_le_card c B
  have hother : ∀ x ∈ B, x ≠ c → B.count x + B.count c ≤ B.card :=
    fun x _ hx => count_add_count_le B hx
  rcases (by omega : B.count c = B.card ∨ B.count c + 1 = B.card) with hfull | hsub
  · -- shape `(n)`
    have hallc : ∀ x ∈ B, c = x := Multiset.count_eq_card.mp hfull
    refine Or.inl ⟨σ, hσinj', hfin (hmapLe fun x hx => ?_)⟩
    rw [← hallc x hx]
    have : (ψ B).count (σ c) = (ψ B).card := by
      apply Multiset.count_eq_card.mpr
      intro d hd
      obtain ⟨e, he, rfl⟩ := hσsurj d hd
      rw [← hallc e he]
    rw [this, hcB, hfull]
  rcases (by omega : 4 ≤ B.card ∨ B.card = 3) with h4 | h3'
  · -- shape `(n-1,1)`, `n ≥ 4`: the multiplicities by shape recovery
    have hrep : Multiset.replicate (B.card - 2) c ≤ B :=
      Multiset.le_count_iff_replicate_le.mp (by omega)
    have hk := (key _ _ rfl hrep (by rw [Multiset.card_replicate]; omega)).1
    rw [Multiset.map_replicate] at hk
    have hk' := Multiset.le_count_iff_replicate_le.mpr hk
    obtain ⟨hB0, hψB0, Θ, -⟩ := h
    have hsh : shape B = shape (ψ B) := shape_eq_of_iso B (ψ B) h3
      (((iicOneBlockIso B hB0).symm.trans Θ).trans (iicOneBlockIso (ψ B) hψB0))
    have hmem : (ψ B).count (σ c) ∈ shape B := by
      rw [hsh]
      exact Multiset.mem_map_of_mem _ (Multiset.mem_dedup.mpr (hσ c hc).1)
    obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.mp hmem
    have hxB := Multiset.mem_dedup.mp hx
    have hcc : B.count c ≤ (ψ B).count (σ c) := by
      by_cases hxc : x = c
      · rw [← hxe, hxc]
      · have := hother x hxB hxc
        omega
    refine Or.inl ⟨σ, hσinj', hfin (hmapLe fun y hy => ?_)⟩
    by_cases hyc : y = c
    · rw [hyc]; exact hcc
    · have := hother y hy hyc
      have := hone y hy
      omega
  · -- shape `(2,1)`
    have hc2 : B.count c = 2 := by omega
    obtain ⟨e, heB, hec⟩ : ∃ e ∈ B, e ≠ c := by
      by_contra hne
      push Not at hne
      have := Multiset.count_eq_card.mpr (fun x hx => (hne x hx).symm)
      omega
    have hce : c ≠ e := Ne.symm hec
    have hBe : B = c ::ₘ c ::ₘ e ::ₘ 0 := by
      have hl := rep_add_rep_le B hce (m := 2) (k := 1) (by omega)
        (Multiset.count_pos.mpr heB)
      have := Multiset.eq_of_le_of_card_le hl (by simp; omega)
      rw [← this]
      rfl
    by_cases hbig : 2 ≤ (ψ B).count (σ c)
    · refine Or.inl ⟨σ, hσinj', hfin (hmapLe fun y hy => ?_)⟩
      by_cases hyc : y = c
      · rw [hyc, hc2]; exact hbig
      · have := hother y hy hyc
        have := hone y hy
        omega
    · right
      have hσce : σ c ≠ σ e := fun h' => hce (hσinj c hc e heB h')
      -- `ψ B / σ c` consists of `σ e` only
      have hEr : (ψ B).erase (σ c) = Multiset.replicate 2 (σ e) := by
        apply Multiset.eq_replicate.mpr
        refine ⟨by have := Multiset.card_erase_add_one (hσ c hc).1; omega, ?_⟩
        intro d hd
        have hdB := Multiset.mem_of_le (Multiset.erase_le _ _) hd
        obtain ⟨y, hy, rfl⟩ := hσsurj d hdB
        rw [hBe] at hy
        have hy' : y = c ∨ y = e := by simp at hy; tauto
        rcases hy' with rfl | rfl
        · exfalso
          have h1 := Multiset.count_erase_self (σ y) (ψ B)
          have h2 := Multiset.count_pos.mpr hd
          have := hone y hc
          omega
        · rfl
      have hψB : ψ B = σ c ::ₘ σ e ::ₘ σ e ::ₘ 0 := by
        rw [← Multiset.cons_erase (hσ c hc).1, hEr]
        rfl
      refine ⟨c, e, σ e, σ c, hce, Ne.symm hσce, ?_, ?_, ?_, ?_⟩
      · rw [hBe]; simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
      · have h1 : ({c, c} : Multiset α) = B.erase e := by
          rw [hBe, Multiset.erase_cons_tail _ hce, Multiset.erase_cons_tail _ hce,
            Multiset.erase_cons_head]
          simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
        rw [h1, (hσ e heB).2, hψB, Multiset.erase_cons_tail _ hσce, Multiset.erase_cons_head]
        simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
        exact Multiset.cons_swap _ _ _
      · have h1 : ({c, e} : Multiset α) = B.erase c := by
          rw [hBe, Multiset.erase_cons_head]
          simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
        rw [h1, (hσ c hc).2, hEr]
        rfl
      · rw [hψB]
        simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
        rw [Multiset.cons_swap (σ c)]
        exact congrArg _ (Multiset.cons_swap _ _ _)

theorem card_sum_ge_four {γ : Type*} {G : Multiset (Multiset γ)} (hG : ∀ D ∈ G, 2 ≤ D.card)
    (h2 : 2 ≤ G.card) : 4 ≤ G.sum.card := by
  classical
  obtain ⟨D1, h1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < G.card)
  have hc1 := Multiset.card_erase_add_one h1
  obtain ⟨D2, h2'⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (G.erase D1).card)
  rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2', Multiset.sum_cons, Multiset.sum_cons,
    Multiset.card_add, Multiset.card_add]
  have := hG D1 h1
  have := hG D2 (Multiset.mem_of_le (Multiset.erase_le _ _) h2')
  omega

/-- **Converse for small blocks.** If `|B|, |ψ B| ≤ 3` and `ψ` is a bijection `M(B) → M(ψ B)`
that preserves and reflects `≤`, then `ψ` is a local isomorphism on `B`. -/
theorem localIso_of_small (ψ : Multiset α → Multiset β) {B : Multiset α} (hB2 : 2 ≤ B.card)
    (hB3 : B.card ≤ 3) (hψB3 : (ψ B).card ≤ 3)
    (hmap : ∀ D, 2 ≤ D.card → D ≤ B → 2 ≤ (ψ D).card ∧ ψ D ≤ ψ B)
    (hinj : ∀ D D', 2 ≤ D.card → D ≤ B → 2 ≤ D'.card → D' ≤ B → ψ D = ψ D' → D = D')
    (hsurj : ∀ E, 2 ≤ E.card → E ≤ ψ B → ∃ D, 2 ≤ D.card ∧ D ≤ B ∧ ψ D = E)
    (hle : ∀ D T, 2 ≤ D.card → D ≤ B → 2 ≤ T.card → T ≤ B → (D ≤ T ↔ ψ D ≤ ψ T)) :
    LocalIso ψ B := by
  classical
  have hB0 := ne_zero_of_two_le hB2
  have hψB2 := (hmap B hB2 le_rfl).1
  have hψB0 := ne_zero_of_two_le hψB2
  let φ : Multiset β → Multiset α := fun E =>
    if hE : ∃ D, 2 ≤ D.card ∧ D ≤ B ∧ ψ D = E then hE.choose else 0
  have hφ : ∀ E, 2 ≤ E.card → E ≤ ψ B → (2 ≤ (φ E).card ∧ φ E ≤ B) ∧ ψ (φ E) = E := by
    intro E h2 hE
    have hex := hsurj E h2 hE
    have : φ E = hex.choose := dif_pos hex
    rw [this]
    exact ⟨⟨hex.choose_spec.1, hex.choose_spec.2.1⟩, hex.choose_spec.2.2⟩
  refine ⟨hB0, hψB0, ?_⟩
  obtain ⟨Θ, hΘ⟩ := theoremI (oneBlock B hB0) (oneBlock (ψ B) hψB0) ψ φ
    (fun D hD => by
      rw [inM_oneBlock_iff] at hD ⊢
      exact hmap D hD.1 hD.2)
    (fun E hE => by
      rw [inM_oneBlock_iff] at hE ⊢
      exact (hφ E hE.1 hE.2).1)
    (fun D hD => by
      rw [inM_oneBlock_iff] at hD
      obtain ⟨⟨a1, a2⟩, a3⟩ := hφ (ψ D) (hmap D hD.1 hD.2).1 (hmap D hD.1 hD.2).2
      exact hinj _ _ a1 a2 hD.1 hD.2 a3)
    (fun E hE => by
      rw [inM_oneBlock_iff] at hE
      exact (hφ E hE.1 hE.2).2)
    (fun T hT G hG => by
      rw [inM_oneBlock_iff] at hT
      have hG' : ∀ D ∈ G, 2 ≤ D.card ∧ D ≤ B := fun D hD => (inM_oneBlock_iff hB0 D).mp (hG D hD)
      rcases (by omega : G.card = 0 ∨ G.card = 1 ∨ 2 ≤ G.card) with h0 | h1 | h2
      · rw [Multiset.card_eq_zero.mp h0]; simp
      · obtain ⟨D, rfl⟩ := Multiset.card_eq_one.mp h1
        have := hG' D (Multiset.mem_singleton_self D)
        simpa using hle D T this.1 this.2 hT.1 hT.2
      · have c1 := card_sum_ge_four (fun D hD => (hG' D hD).1) h2
        have c2 := card_sum_ge_four (G := G.map ψ)
          (fun E hE => by
            obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
            exact (hmap D (hG' D hD).1 (hG' D hD).2).1) (by rw [Multiset.card_map]; exact h2)
        have t1 := Multiset.card_le_card hT.2
        have t2 := Multiset.card_le_card (hmap T hT.1 hT.2).2
        constructor
        · intro hle'; have := Multiset.card_le_card hle'; omega
        · intro hle'; have := Multiset.card_le_card hle'; omega)
    (by rw [nonunit_oneBlock hB0 hB2, nonunit_oneBlock hψB0 hψB2, Multiset.map_singleton])
  exact ⟨Θ, hΘ⟩

/-- **Proposition 3.7, degree `2`.** On a block of degree two, `ψ` is a local isomorphism iff
`ψ B` has degree two (any `B ↦ B'`, e.g. `u² ↦ vw`). -/
theorem localIso_deg2 (ψ : Multiset α → Multiset β) {B : Multiset α} (hB : B.card = 2) :
    LocalIso ψ B ↔ (ψ B).card = 2 := by
  constructor
  · intro h
    rw [localIso_card ψ h B (by omega) le_rfl, hB]
  · intro h
    have onlyB : ∀ D, 2 ≤ D.card → D ≤ B → D = B := fun D h2 hD =>
      Multiset.eq_of_le_of_card_le hD (by omega)
    refine localIso_of_small ψ (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    · intro D h2 hD
      rw [onlyB D h2 hD]
      exact ⟨by omega, le_rfl⟩
    · intro D D' h2 hD h2' hD' _
      rw [onlyB D h2 hD, onlyB D' h2' hD']
    · intro E h2 hE
      exact ⟨B, by omega, le_rfl, Multiset.eq_of_le_of_card_le hE (by omega) |>.symm⟩
    · intro D T h2 hD h2' hT
      rw [onlyB D h2 hD, onlyB T h2' hT]
      simp

/-- **Converse, colour maps.** A map of colours injective on `B` induces a local isomorphism. -/
theorem localIso_of_colour (ψ : Multiset α → Multiset β) {B : Multiset α} (hB2 : 2 ≤ B.card)
    (σ : α → β) (hσ : Set.InjOn σ {a | a ∈ B})
    (hψ : ∀ D, D ≤ B → 2 ≤ D.card → ψ D = D.map σ) : LocalIso ψ B := by
  classical
  have hB0 := ne_zero_of_two_le hB2
  obtain ⟨a0, ha0⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B.card)
  haveI : Nonempty α := ⟨a0⟩
  have hψB : ψ B = B.map σ := hψ B le_rfl hB2
  have hψB2 : 2 ≤ (ψ B).card := by rw [hψB, Multiset.card_map]; exact hB2
  have hψB0 := ne_zero_of_two_le hψB2
  refine ⟨hB0, hψB0, ?_⟩
  obtain ⟨Θ, hΘ⟩ := iic_iso_map_on σ (Function.invFunOn σ {a | a ∈ B}) (oneBlock B hB0)
    (oneBlock (ψ B) hψB0)
    (fun D hD a ha => by
      rw [nonunit_oneBlock hB0 hB2, Multiset.mem_singleton] at hD
      subst hD
      exact hσ.leftInvOn_invFunOn ha)
    (by rw [nonunit_oneBlock hB0 hB2, nonunit_oneBlock hψB0 hψB2, Multiset.map_singleton, hψB])
  refine ⟨Θ, fun z => ?_⟩
  rw [hΘ z]
  apply Multiset.map_congr rfl
  intro D hD
  obtain ⟨h2, hDB⟩ := (inM_oneBlock_iff hB0 D).mp (inM_of_le z.2 hD)
  exact (hψ D hDB h2).symm

theorem S_uuv {u v : α} (huv : u ≠ v) {D : Multiset α} (hD : D ≤ u ::ₘ u ::ₘ v ::ₘ 0)
    (h2 : 2 ≤ D.card) : D = u ::ₘ u ::ₘ 0 ∨ D = u ::ₘ v ::ₘ 0 ∨ D = u ::ₘ u ::ₘ v ::ₘ 0 := by
  have hc := Multiset.card_le_card hD
  simp only [Multiset.card_cons, Multiset.card_zero] at hc
  rcases (by omega : D.card = 3 ∨ D.card + 1 = 3) with h3 | h2'
  · right; right
    exact Multiset.eq_of_le_of_card_le hD (by simp; omega)
  · obtain ⟨d, hd, rfl⟩ := eq_erase_of_le_card hD (by simpa using h2')
    have hd' : d = u ∨ d = v := by simp at hd; tauto
    rcases hd' with rfl | rfl
    · right; left; rw [Multiset.erase_cons_head]
    · left
      rw [Multiset.erase_cons_tail _ huv, Multiset.erase_cons_tail _ huv, Multiset.erase_cons_head]

/-- The three elements of `M(u²v)` and of the exchanged model, on `Fin 2`. -/
def mUUV : Fin 3 → Multiset (Fin 2) := ![{0, 0}, {0, 1}, {0, 0, 1}]
def mSwap : Fin 3 → Multiset (Fin 2) := ![{0, 1}, {0, 0}, {0, 0, 1}]

theorem mSwap_le_iff : ∀ i j : Fin 3, (mUUV i ≤ mUUV j ↔ mSwap i ≤ mSwap j) := by decide

theorem mUUV_inj : ∀ i j : Fin 3, mUUV i = mUUV j → i = j := by decide

theorem mSwap_inj : ∀ i j : Fin 3, mSwap i = mSwap j → i = j := by decide

/-- **Converse, the exchange on `u²v`.** -/
theorem localIso_of_swap (ψ : Multiset α → Multiset β) {u v : α} {a b : β} (huv : u ≠ v)
    (hab : a ≠ b) (h1 : ψ {u, u} = {a, b}) (h2 : ψ {u, v} = {a, a}) (h3 : ψ {u, u, v} = {a, a, b}) :
    LocalIso ψ {u, u, v} := by
  let fu : Fin 2 → α := ![u, v]
  let fb : Fin 2 → β := ![a, b]
  have ifu : Function.Injective fu := by
    intro i j e; fin_cases i <;> fin_cases j <;> simp_all [fu, eq_comm]
  have ifb : Function.Injective fb := by
    intro i j e; fin_cases i <;> fin_cases j <;> simp_all [fb, eq_comm]
  have hB : ({u, u, v} : Multiset α) = u ::ₘ u ::ₘ v ::ₘ 0 := by
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
  -- every element of `M(u²v)` is `mUUV i` renamed, with image `mSwap i` renamed
  have hidx : ∀ D, 2 ≤ D.card → D ≤ {u, u, v} →
      ∃ i, D = (mUUV i).map fu ∧ ψ D = (mSwap i).map fb := by
    intro D hD2 hD
    rw [hB] at hD
    rcases S_uuv huv hD hD2 with rfl | rfl | rfl
    · refine ⟨0, by simp [mUUV, fu], ?_⟩
      have : (u ::ₘ u ::ₘ 0 : Multiset α) = {u, u} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
      rw [this, h1]; simp [mSwap, fb]
    · refine ⟨1, by simp [mUUV, fu], ?_⟩
      have : (u ::ₘ v ::ₘ 0 : Multiset α) = {u, v} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
      rw [this, h2]; simp [mSwap, fb]
    · refine ⟨2, by simp [mUUV, fu], ?_⟩
      rw [← hB, h3]; simp [mSwap, fb]
  have hS : ∀ i, 2 ≤ ((mUUV i).map fu).card ∧ (mUUV i).map fu ≤ {u, u, v} := by
    intro i
    rw [hB]
    fin_cases i <;> simp [mUUV, fu]
  have hT : ∀ i, 2 ≤ ((mSwap i).map fb).card ∧ (mSwap i).map fb ≤ {a, a, b} := by
    intro i
    have : ({a, a, b} : Multiset β) = a ::ₘ a ::ₘ b ::ₘ 0 := by
      simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
    rw [this]
    fin_cases i <;> simp [mSwap, fb]
  have hψ2 : ∀ i, ψ ((mUUV i).map fu) = (mSwap i).map fb := by
    intro i
    obtain ⟨j, hj, hj'⟩ := hidx _ (hS i).1 (hS i).2
    have hij := mUUV_inj i j ((Multiset.map_injective ifu) hj)
    subst hij
    exact hj'
  refine localIso_of_small ψ (by rw [hB]; simp) (by rw [hB]; simp) (by rw [h3]; simp) ?_ ?_ ?_ ?_
  · intro D hD2 hD
    obtain ⟨i, rfl, -⟩ := hidx D hD2 hD
    rw [hψ2, h3]
    exact hT i
  · intro D D' hD2 hD hD2' hD' e
    obtain ⟨i, rfl, -⟩ := hidx D hD2 hD
    obtain ⟨j, rfl, -⟩ := hidx D' hD2' hD'
    rw [hψ2, hψ2] at e
    rw [mSwap_inj i j ((Multiset.map_injective ifb) e)]
  · intro E hE2 hE
    rw [h3] at hE
    have hab' : ({a, a, b} : Multiset β) = a ::ₘ a ::ₘ b ::ₘ 0 := by
      simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
    rw [hab'] at hE
    rcases S_uuv hab hE hE2 with rfl | rfl | rfl
    · exact ⟨(mUUV 1).map fu, (hS 1).1, (hS 1).2, by rw [hψ2]; simp [mSwap, fb]⟩
    · exact ⟨(mUUV 0).map fu, (hS 0).1, (hS 0).2, by rw [hψ2]; simp [mSwap, fb]⟩
    · exact ⟨(mUUV 2).map fu, (hS 2).1, (hS 2).2, by rw [hψ2]; simp [mSwap, fb]⟩
  · intro D T hD2 hD hT2 hT
    obtain ⟨i, rfl, -⟩ := hidx D hD2 hD
    obtain ⟨j, rfl, -⟩ := hidx T hT2 hT
    rw [hψ2, hψ2, Multiset.map_le_map_iff ifu, Multiset.map_le_map_iff ifb]
    exact mSwap_le_iff i j

/-- **Proposition 3.7, degree `≥ 3`, as an equivalence.** -/
theorem localIso_deg3_iff (ψ : Multiset α → Multiset β) {B : Multiset α} (h3 : 3 ≤ B.card) :
    LocalIso ψ B ↔
      ((∃ σ : α → β, Set.InjOn σ {a | a ∈ B} ∧ ∀ D, D ≤ B → 2 ≤ D.card → ψ D = D.map σ) ∨
      (∃ u v : α, ∃ a b : β, u ≠ v ∧ a ≠ b ∧ B = {u, u, v} ∧
        ψ {u, u} = {a, b} ∧ ψ {u, v} = {a, a} ∧ ψ B = {a, a, b})) := by
  constructor
  · exact fun h => localIso_deg3 ψ h h3
  · rintro (⟨σ, hσ, hψ⟩ | ⟨u, v, a, b, huv, hab, rfl, h1, h2, h3'⟩)
    · exact localIso_of_colour ψ (by omega) σ hσ hψ
    · exact localIso_of_swap ψ huv hab h1 h2 h3'

theorem shape_uuv {u v : α} (huv : u ≠ v) : shape ({u, u, v} : Multiset α) = {2, 1} := by
  simp [shape, huv, Ne.symm huv]

theorem shape_uuv_mem_XA {u v : α} (huv : u ≠ v) : shape ({u, u, v} : Multiset α) ∈ XA := by
  rw [shape_uuv huv]
  simp [XA]

/-- **Corollary 6.12 (Theorem W), with the last clause.** If no maximal block of `x̄` or of `ȳ`
has shape in `X`, every isomorphism `↓x ≅ ↓y` is good and induced by a gluing `ψ` (inverse `φ`),
and on every maximal block of degree `≥ 3` the gluing is a colour bijection (on `x̄` for `ψ`, on
`ȳ` for `φ`; the exchange on `u²v` does not occur, as `(2,1) ∈ X`). -/
theorem theoremW_colour {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hx : NoMaxXA x) (hy : NoMaxXA y) (Φ : Set.Iic x ≃o Set.Iic y) :
    Good Φ ∧ ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
      (∀ z, nonunit (Φ z).1.blocks = (nonunit z.1.blocks).map ψ) ∧
      (∀ B, IsMaxBlock x B → 3 ≤ B.card → ∃ σ : α → β, Set.InjOn σ {a | a ∈ B} ∧
        ∀ D, D ≤ B → 2 ≤ D.card → ψ D = D.map σ) ∧
      (∀ B, IsMaxBlock y B → 3 ≤ B.card → ∃ τ : β → α, Set.InjOn τ {b | b ∈ B} ∧
        ∀ E, E ≤ B → 2 ≤ E.card → φ E = E.map τ) := by
  obtain ⟨hg, ψ, φ, hgl, hact⟩ := theoremW hx hy Φ
  have hgl' := hgl
  obtain ⟨h1, h2, h3, h4, -, hb⟩ := hgl'
  obtain ⟨lx, ly⟩ := (gluing_iff_localIso (x := x) (y := y) h1 h2 h3 h4 hb).mp hgl
  refine ⟨hg, ψ, φ, hgl, hact, ?_, ?_⟩
  · intro B hB hB3
    rcases localIso_deg3 ψ (lx B hB (by omega)) hB3 with hσ | ⟨u, v, a, b, huv, -, hBe, -⟩
    · exact hσ
    · exact absurd (by rw [hBe]; exact shape_uuv_mem_XA huv) (hx B hB (by omega))
  · intro B hB hB3
    rcases localIso_deg3 φ (ly B hB (by omega)) hB3 with hτ | ⟨u, v, a, b, huv, -, hBe, -⟩
    · exact hτ
    · exact absurd (by rw [hBe]; exact shape_uuv_mem_XA huv) (hy B hB (by omega))

end localIsoSec

end OMA.S_oeis_a369713
