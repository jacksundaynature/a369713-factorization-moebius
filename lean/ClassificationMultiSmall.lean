import ClassificationMultiTwo

/-!
# `(B)` for small `x` whose blocks are multiples of one block

Values above `x = {j • c}` are images `emb c Q = Q.map (· • c)` of multisets of naturals. Covers
become merges of two parts (`mergesN`), so the possible values of `Φ` at each rank are cut down
by finite checks with `decide` on small multisets of naturals.

* `fix_step`: the image of `emb c v` is a common upper cover of the images of the fixed lower
  covers; it is cut down by the number of covers (`npairs_iso`) and by injectivity.
* `good_all_smallN`: `(B)` for all partitions from the levels and the checks.
* `good_c5`: `x = {2c, c^5}` (`π (2c) = 2 π c` from the covers of the atom `c + c`).
* `good_a6`: `x = {a^6}`.
* `good_type1_all`: `x = {a^k}`, `k ≥ 6`; `good_one_double_all`: `x = {2c, c^n}`, `n ≥ 5`.
* `good_le2`: at most two different blocks, `k ≥ 6`, given a `TB` (and `HA3`, `HA2`, `HA21`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section small

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The merges of two parts. -/
def mergesN (Q : Multiset ℕ) : Multiset (Multiset ℕ) :=
  (Q.powersetCard 2).map (fun P => P.sum ::ₘ (Q - P))

/-- The blocks `j • c`. -/
def emb {γ : Type*} (c : Multiset γ) (Q : Multiset ℕ) : Multiset (Multiset γ) :=
  Q.map (fun j => j • c)

theorem nsmul_inj {γ : Type*} {c : Multiset γ} (hc : c ≠ 0) :
    Function.Injective (fun j : ℕ => j • c) := by
  intro i j h
  have := congrArg Multiset.card h
  simp only [Multiset.card_nsmul] at this
  exact Nat.eq_of_mul_eq_mul_right (Multiset.card_pos.mpr hc) this

theorem emb_inj {γ : Type*} {c : Multiset γ} (hc : c ≠ 0) : Function.Injective (emb c) :=
  Multiset.map_injective (nsmul_inj hc)

theorem mem_emb {γ : Type*} {c : Multiset γ} {Q : Multiset ℕ} {u : Multiset γ}
    (h : u ∈ emb c Q) : ∃ j ∈ Q, u = j • c := by
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp h
  exact ⟨j, hj, rfl⟩

/-- **Covers of `emb c Q` are `emb c` of merges.** -/
theorem cov_emb {γ : Type*} [DecidableEq γ] {s' : Multiset γ} {c : Multiset γ}
    {z w : MultisetPartition s'} {Q : Multiset ℕ} (hz : z.blocks = emb c Q) (h : z ⋖ w) :
    ∃ Q' ∈ mergesN Q, w.blocks = emb c Q' := by
  obtain ⟨P, P', R, -, -, hzb, hwb⟩ := (covBy_iff_split z w).mp h
  have hP : P ∈ emb c Q := by rw [← hz, hzb]; simp
  obtain ⟨i, hi, rfl⟩ := mem_emb hP
  obtain ⟨Q1, rfl⟩ := Multiset.exists_cons_of_mem hi
  have e1 : emb c Q1 = P' ::ₘ R := by
    have := hz.symm.trans hzb
    simp only [emb, Multiset.map_cons] at this
    exact (Multiset.cons_inj_right _).mp this
  have hP' : P' ∈ emb c Q1 := by rw [e1]; simp
  obtain ⟨j, hj, rfl⟩ := mem_emb hP'
  obtain ⟨Q2, rfl⟩ := Multiset.exists_cons_of_mem hj
  have e2 : emb c Q2 = R := by
    simp only [emb, Multiset.map_cons] at e1
    exact (Multiset.cons_inj_right _).mp e1
  refine ⟨(i + j) ::ₘ Q2, ?_, ?_⟩
  · unfold mergesN
    refine Multiset.mem_map.mpr ⟨i ::ₘ {j}, ?_, ?_⟩
    · rw [Multiset.mem_powersetCard]
      refine ⟨?_, by simp⟩
      rw [Multiset.cons_le_cons_iff]
      exact Multiset.singleton_le.mpr (Multiset.mem_cons_self _ _)
    · have : i ::ₘ j ::ₘ Q2 - i ::ₘ {j} = Q2 := by
        rw [show i ::ₘ j ::ₘ Q2 = (i ::ₘ {j}) + Q2 by simp]
        exact add_tsub_cancel_left _ _
      rw [this]; simp
  · rw [hwb, ← e2]; simp [emb, add_nsmul]

theorem mem_mergesN {Q v : Multiset ℕ} (h : v ∈ mergesN Q) :
    ∃ i j R, Q = i ::ₘ j ::ₘ R ∧ v = (i + j) ::ₘ R := by
  unfold mergesN at h
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp h
  rw [Multiset.mem_powersetCard] at hP
  obtain ⟨hle, hc⟩ := hP
  obtain ⟨i, j, rfl⟩ := Multiset.card_eq_two.mp hc
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
  refine ⟨i, j, R, by rw [hR]; simp, ?_⟩
  rw [hR, add_tsub_cancel_left]; simp

theorem npairs_emb {γ : Type*} [DecidableEq γ] {c : Multiset γ} (hc : c ≠ 0) (Q : Multiset ℕ) :
    npairs (emb c Q) = npairs Q :=
  npairs_map (fun a _ b _ h => nsmul_inj hc h)

/-- A merge of `emb c d` is a cover. -/
theorem cov_of_mergeN {γ : Type*} [DecidableEq γ] {s' : Multiset γ} {c : Multiset γ}
    {z w : MultisetPartition s'} {d v : Multiset ℕ} (hz : z.blocks = emb c d)
    (hw : w.blocks = emb c v) (h : v ∈ mergesN d) : z ⋖ w := by
  obtain ⟨i, j, R, rfl, rfl⟩ := mem_mergesN h
  rw [covBy_iff_split]
  refine ⟨i • c, j • c, emb c R, z.blocks_ne_zero _ (by rw [hz]; simp [emb]),
    z.blocks_ne_zero _ (by rw [hz]; simp [emb]), by rw [hz]; simp [emb], ?_⟩
  rw [hw]; simp [emb, add_nsmul]

variable {x : MultisetPartition s} {y : MultisetPartition t}

/-- The value `emb c Q` occurs above `x`. -/
def Real (x : MultisetPartition s) (c : Multiset α) (Q : Multiset ℕ) : Prop :=
  ∃ e : Set.Ici x, e.1.blocks = emb c Q

/-- `Φ` sends the value `emb c Q` to `emb u Q`. -/
def Fix (Φ : Set.Ici x ≃o Set.Ici y) (c : Multiset α) (u : Multiset β) (Q : Multiset ℕ) : Prop :=
  ∀ e : Set.Ici x, e.1.blocks = emb c Q → (Φ e).1.blocks = emb u Q

theorem real_merge {c : Multiset α} {d v : Multiset ℕ} (hd : Real x c d) (h : v ∈ mergesN d) :
    Real x c v := by
  obtain ⟨e, he⟩ := hd
  obtain ⟨i, j, R, rfl, rfl⟩ := mem_mergesN h
  have hb : e.1.blocks = i • c ::ₘ j • c ::ₘ emb c R := by rw [he]; simp [emb]
  obtain ⟨f, hf, hfb⟩ := isAt_exists e.1 hb
  refine ⟨⟨f, le_trans e.2 hf.cov.le⟩, ?_⟩
  show f.blocks = _
  rw [hfb]; simp [emb, add_nsmul]

theorem ici_ext {e f : Set.Ici x} (h : e.1.blocks = f.1.blocks) : e = f :=
  Subtype.ext (MultisetPartition.ext h)

/-- **One step**: the value of `Φ` at `emb c v` is cut down by the fixed values below `v`, the
number of covers, and the fixed values at the same rank. -/
theorem fix_step (Φ : Set.Ici x ≃o Set.Ici y) {c : Multiset α} {u : Multiset β} (hc : c ≠ 0)
    (hu : u ≠ 0) {v : Multiset ℕ} (Lprev Lcur S : List (Multiset ℕ))
    (hprev : ∀ d ∈ Lprev, Real x c d ∧ Fix Φ c u d) (hex : ∃ d ∈ Lprev, v ∈ mergesN d)
    (hcur : ∀ d ∈ Lprev, ∀ w ∈ mergesN d, w ∈ Lcur)
    (hS : ∀ w ∈ S, Real x c w ∧ Fix Φ c u w)
    (cert : ∀ w ∈ Lcur, (∀ d ∈ Lprev, v ∈ mergesN d → w ∈ mergesN d) →
      w = v ∨ npairs w ≠ npairs v ∨ w ∈ S) :
    Fix Φ c u v := by
  intro e he
  have img : ∀ d ∈ Lprev, v ∈ mergesN d → ∃ w ∈ mergesN d, (Φ e).1.blocks = emb u w := by
    intro d hd hvd
    obtain ⟨⟨ed, hed⟩, fd⟩ := hprev d hd
    have cv : ed ⋖ e := (covBy_ici_iff x ed e).mpr (cov_of_mergeN hed he hvd)
    have cv' : Φ ed ⋖ Φ e := (apply_covBy_apply_iff Φ).mpr cv
    exact cov_emb (fd ed hed) ((covBy_ici_iff y _ _).mp cv')
  obtain ⟨d0, hd0, hv0⟩ := hex
  obtain ⟨w, hw, hwb⟩ := img d0 hd0 hv0
  have hall : ∀ d ∈ Lprev, v ∈ mergesN d → w ∈ mergesN d := by
    intro d hd hvd
    obtain ⟨w', hw', hwb'⟩ := img d hd hvd
    rw [emb_inj hu (hwb.symm.trans hwb')]; exact hw'
  rcases cert w (hcur d0 hd0 w hw) hall with rfl | hn | hS'
  · exact hwb
  · exfalso; apply hn
    have := npairs_iso Φ e
    rw [he, hwb, npairs_emb hc, npairs_emb hu] at this
    exact this.symm
  · obtain ⟨⟨ew, hew⟩, fw⟩ := hS w hS'
    have h1 : Φ ew = Φ e := ici_ext ((fw ew hew).trans hwb.symm)
    have h2 := Φ.injective h1
    have : w = v := emb_inj hc (by rw [← hew, ← he, h2])
    rw [← this]; exact hwb

/-- A lower cover above `x` of any element other than `x`. -/
theorem exists_lower (e : Set.Ici x) (he : e.1.blocks.card < x.blocks.card) :
    ∃ d : Set.Ici x, d ⋖ e ∧ d.1.blocks.card = e.1.blocks.card + 1 := by
  obtain ⟨A, rfl⟩ := upMap_surjective x e
  have cW := card_W A
  rw [upMap_blocks, Multiset.card_map] at he
  obtain ⟨G, hG, h2⟩ := exists_big A.blocks (by unfold exc at cW; omega)
  obtain ⟨rest, hr⟩ := Multiset.exists_cons_of_mem hG
  obtain ⟨c0, hc0⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
  obtain ⟨A', hA', -, -⟩ := split_one A hr hc0 h2
  have memx : ∀ w ∈ G, w ∈ x.blocks := fun w hw => by
    rw [← A.sum_blocks]; exact Multiset.mem_of_le (Multiset.le_sum_of_mem hG) hw
  have hne : G.erase c0 ≠ 0 := by
    intro h0
    have := Multiset.card_erase_of_mem hc0
    rw [h0] at this; simp at this; omega
  have hs0 : (G.erase c0).sum ≠ 0 := by
    intro h0
    apply hne
    exact eq_zero_of_sum_eq_zero (fun H hH => x.blocks_ne_zero H
      (memx H (Multiset.mem_of_mem_erase hH))) h0
  refine ⟨upMap x A', ?_, ?_⟩
  · rw [covBy_ici_iff, covBy_iff_split]
    refine ⟨c0, (G.erase c0).sum, rest.map Multiset.sum, x.blocks_ne_zero c0 (memx c0 hc0),
      hs0, ?_, ?_⟩
    · show A'.blocks.map Multiset.sum = _
      rw [hA']; simp
    · show A.blocks.map Multiset.sum = _
      rw [hr, Multiset.map_cons, ← Multiset.sum_cons, Multiset.cons_erase hc0]
  · rw [upMap_blocks, upMap_blocks, Multiset.card_map, Multiset.card_map, hA', hr]; simp

/-- **Every value above `x` is in the levels.** -/
theorem complete {c : Multiset α} {X : Multiset ℕ} (hx : x.blocks = emb c X)
    (L : ℕ → List (Multiset ℕ)) (h0 : X ∈ L 0)
    (hstep : ∀ r, ∀ d ∈ L r, ∀ w ∈ mergesN d, w ∈ L (r + 1)) :
    ∀ r (e : Set.Ici x), x.blocks.card = e.1.blocks.card + r →
      ∃ Q ∈ L r, e.1.blocks = emb c Q := by
  intro r
  induction r with
  | zero =>
    intro e he
    have : e = ⟨x, le_refl x⟩ := fI_zero x e (by simp [fI]; omega)
    exact ⟨X, h0, by rw [this]; exact hx⟩
  | succ r ih =>
    intro e he
    obtain ⟨d, hd, hdc⟩ := exists_lower e (by omega)
    obtain ⟨Q, hQ, hdQ⟩ := ih d (by omega)
    obtain ⟨Q', hQ', heQ⟩ := cov_emb hdQ ((covBy_ici_iff x d e).mp hd)
    exact ⟨Q', hstep r Q hQ Q' hQ', heQ⟩

theorem real_levels {c : Multiset α} {X : Multiset ℕ} (hx : x.blocks = emb c X)
    (L : ℕ → List (Multiset ℕ)) (h0 : ∀ Q ∈ L 0, Q = X)
    (hback : ∀ r, ∀ w ∈ L (r + 1), ∃ d ∈ L r, w ∈ mergesN d) :
    ∀ r, ∀ Q ∈ L r, Real x c Q := by
  intro r
  induction r with
  | zero => intro Q hQ; rw [h0 Q hQ]; exact ⟨⟨x, le_refl x⟩, hx⟩
  | succ r ih =>
    intro Q hQ
    obtain ⟨d, hd, hQd⟩ := hback r Q hQ
    exact real_merge (ih d hd) hQd

namespace TB

variable {Φ : Set.Ici x ≃o Set.Ici y} (C : TB x y Φ)

/-- Groups of blocks `j • c` with images `j • u`. -/
theorem group_deg {c : Multiset α} {u : Multiset β}
    (hdeg : ∀ w ∈ x.blocks, ∃ j : ℕ, w = j • c ∧ C.π w = j • u) (G : Multiset (Multiset α))
    (hG : ∀ w ∈ G, w ∈ x.blocks) : ∃ j : ℕ, G.sum = j • c ∧ sπ C.π G = j • u := by
  induction G using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp [sπ]⟩
  | cons w G ih =>
    obtain ⟨j, h1, h2⟩ := ih (fun v hv => hG v (Multiset.mem_cons_of_mem hv))
    obtain ⟨i, e1, e2⟩ := hdeg w (hG w (Multiset.mem_cons_self _ _))
    refine ⟨i + j, ?_, ?_⟩
    · rw [Multiset.sum_cons, h1, e1, add_nsmul]
    · simp only [sπ, Multiset.map_cons, Multiset.sum_cons] at h2 ⊢
      rw [h2, e2, add_nsmul]

theorem part_deg {c : Multiset α} {u : Multiset β}
    (hdeg : ∀ w ∈ x.blocks, ∃ j : ℕ, w = j • c ∧ C.π w = j • u) (A : MultisetPartition x.blocks) :
    ∃ Q : Multiset ℕ, A.blocks.map Multiset.sum = emb c Q ∧ A.blocks.map (sπ C.π) = emb u Q := by
  have key : ∀ S : Multiset (Multiset (Multiset α)), (∀ G ∈ S, ∀ w ∈ G, w ∈ x.blocks) →
      ∃ Q : Multiset ℕ, S.map Multiset.sum = emb c Q ∧ S.map (sπ C.π) = emb u Q := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro; exact ⟨0, rfl, rfl⟩
    | cons G S ih =>
      intro h
      obtain ⟨Q, h1, h2⟩ := ih (fun H hH => h H (Multiset.mem_cons_of_mem hH))
      obtain ⟨j, e1, e2⟩ := C.group_deg hdeg G (h G (Multiset.mem_cons_self _ _))
      refine ⟨j ::ₘ Q, ?_, ?_⟩
      · rw [Multiset.map_cons, h1, e1]; simp [emb]
      · rw [Multiset.map_cons, h2, e2]; simp [emb]
  exact key A.blocks (fun G hG w hw => by
    rw [← A.sum_blocks]; exact Multiset.mem_of_le (Multiset.le_sum_of_mem hG) hw)

theorem good_of_fix {c : Multiset α} {u : Multiset β} (hc : c ≠ 0)
    (hdeg : ∀ w ∈ x.blocks, ∃ j : ℕ, w = j • c ∧ C.π w = j • u) {Q : Multiset ℕ}
    (hf : Fix Φ c u Q) (A : MultisetPartition x.blocks)
    (hA : (upMap x A).1.blocks = emb c Q) : C.Good A := by
  obtain ⟨Q', h1, h2⟩ := C.part_deg hdeg A
  rw [upMap_blocks, h1] at hA
  have := emb_inj hc hA
  subst this
  rw [C.good_iff, hf _ (by rw [upMap_blocks, h1]), h2]

theorem fix_of_good {c : Multiset α} {u : Multiset β} (hc : c ≠ 0)
    (hdeg : ∀ w ∈ x.blocks, ∃ j : ℕ, w = j • c ∧ C.π w = j • u) {Q : Multiset ℕ}
    (hg : ∀ A : MultisetPartition x.blocks, (upMap x A).1.blocks = emb c Q → C.Good A) :
    Fix Φ c u Q := by
  intro e he
  obtain ⟨A, rfl⟩ := upMap_surjective x e
  obtain ⟨Q', h1, h2⟩ := C.part_deg hdeg A
  have := emb_inj hc ((h1.symm.trans (upMap_blocks x A).symm).trans he)
  subst this
  rw [(C.good_iff A).mp (hg A he), h2]

end TB

/-- A value whose image is cut down to itself by the lower covers and the number of covers. -/
def Pass1 (L : ℕ → List (Multiset ℕ)) (r : ℕ) (w : Multiset ℕ) : Prop :=
  ∀ w' ∈ L (r + 2), (∀ d ∈ L (r + 1), w ∈ mergesN d → w' ∈ mergesN d) →
    w' = w ∨ npairs w' ≠ npairs w

/-- Iterated cutting down: the candidates other than `w` either differ in the number of covers or
are themselves cut down at the previous depth. -/
def PassN (L : ℕ → List (Multiset ℕ)) (r : ℕ) : ℕ → Multiset ℕ → Prop
  | 0, w => Pass1 L r w
  | n + 1, w => ∀ w' ∈ L (r + 2), (∀ d ∈ L (r + 1), w ∈ mergesN d → w' ∈ mergesN d) →
      w' = w ∨ npairs w' ≠ npairs w ∨ PassN L r n w'

theorem card_levels (L : ℕ → List (Multiset ℕ)) {X : Multiset ℕ} (h0 : ∀ Q ∈ L 0, Q = X)
    (hback : ∀ r, ∀ w ∈ L (r + 1), ∃ d ∈ L r, w ∈ mergesN d) :
    ∀ r, ∀ Q ∈ L r, Q.card + r = X.card := by
  intro r
  induction r with
  | zero => intro Q hQ; rw [h0 Q hQ]; rfl
  | succ r ih =>
    intro Q hQ
    obtain ⟨d, hd, hQd⟩ := hback r Q hQ
    obtain ⟨i, j, R, rfl, rfl⟩ := mem_mergesN hQd
    have := ih _ hd
    simp at this ⊢; omega

namespace TB

variable {Φ : Set.Ici x ≃o Set.Ici y} (C : TB x y Φ)

/-- **`(B)` when the blocks are multiples of one block**, from finite checks on the levels. -/
theorem good_all_small {c : Multiset α} {u : Multiset β} (hc : c ≠ 0) (hu : u ≠ 0)
    (hdeg : ∀ w ∈ x.blocks, ∃ j : ℕ, w = j • c ∧ C.π w = j • u) {X : Multiset ℕ}
    (hx : x.blocks = emb c X) (L : ℕ → List (Multiset ℕ)) (h0 : L 0 = [X])
    (hstep : ∀ r, ∀ d ∈ L r, ∀ w ∈ mergesN d, w ∈ L (r + 1))
    (hback : ∀ r, ∀ w ∈ L (r + 1), ∃ d ∈ L r, w ∈ mergesN d)
    (hcert : ∀ r, ∀ v ∈ L (r + 2), ∀ w ∈ L (r + 2),
      (∀ d ∈ L (r + 1), v ∈ mergesN d → w ∈ mergesN d) →
        w = v ∨ npairs w ≠ npairs v ∨ Pass1 L r w) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  classical
  have h0' : ∀ Q ∈ L 0, Q = X := by rw [h0]; simp
  have hreal := real_levels hx L h0' hback
  have hcard := card_levels L h0' hback
  have hxc : x.blocks.card = X.card := by rw [hx]; simp [emb]
  have low : ∀ r ≤ 1, ∀ Q ∈ L r, Fix Φ c u Q := by
    intro r hr Q hQ
    apply C.fix_of_good hc hdeg
    intro A hA
    apply C.good_le1
    have cW := card_W A
    have : A.blocks.card = Q.card := by
      have := congrArg Multiset.card hA
      rw [upMap_blocks, Multiset.card_map] at this
      rw [this]; simp [emb]
    have := hcard r Q hQ
    omega
  have fixall : ∀ r, ∀ Q ∈ L r, Fix Φ c u Q := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases (show r ≤ 1 ∨ ∃ r', r = r' + 2 by
        rcases r with _ | _ | r' <;> simp) with hr | ⟨r', rfl⟩
      · exact low r hr
      have prev : ∀ d ∈ L (r' + 1), Real x c d ∧ Fix Φ c u d :=
        fun d hd => ⟨hreal _ d hd, ih (r' + 1) (by omega) d hd⟩
      have p1 : ∀ w ∈ L (r' + 2), Pass1 L r' w → Fix Φ c u w := by
        intro w hw hp
        refine fix_step Φ hc hu (L (r' + 1)) (L (r' + 2)) [] prev (hback _ w hw)
          (hstep _) (by simp) ?_
        intro w' hw' hc'
        rcases hp w' hw' hc' with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      intro v hv
      refine fix_step Φ hc hu (L (r' + 1)) (L (r' + 2)) ((L (r' + 2)).filter (Pass1 L r'))
        prev (hback _ v hv) (hstep _) ?_ ?_
      · intro w hw
        rw [List.mem_filter, decide_eq_true_iff] at hw
        exact ⟨hreal _ w hw.1, p1 w hw.1 hw.2⟩
      · intro w hw hc'
        rcases hcert r' v hv w hw hc' with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hw, h⟩))
  intro A
  obtain ⟨Q, hQ, hAQ⟩ := complete hx L (by rw [h0]; simp) hstep
    (x.blocks.card - (upMap x A).1.blocks.card) (upMap x A) (by
      have := card_le_of_le (show x ≤ (upMap x A).1 from (upMap x A).2)
      omega)
  exact C.good_of_fix hc hdeg (fixall _ Q hQ) A hAQ

end TB

namespace TB

variable {Φ : Set.Ici x ≃o Set.Ici y} (C : TB x y Φ)

/-- **`(B)` when the blocks are multiples of one block**, with cutting down to depth `D`. -/
theorem good_all_smallN {c : Multiset α} {u : Multiset β} (hc : c ≠ 0) (hu : u ≠ 0)
    (hdeg : ∀ w ∈ x.blocks, ∃ j : ℕ, w = j • c ∧ C.π w = j • u) {X : Multiset ℕ}
    (hx : x.blocks = emb c X) (L : ℕ → List (Multiset ℕ)) (h0 : L 0 = [X])
    (hstep : ∀ r, ∀ d ∈ L r, ∀ w ∈ mergesN d, w ∈ L (r + 1))
    (hback : ∀ r, ∀ w ∈ L (r + 1), ∃ d ∈ L r, w ∈ mergesN d) (D : ℕ)
    (hcert : ∀ r, ∀ v ∈ L (r + 2), PassN L r D v) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  classical
  have h0' : ∀ Q ∈ L 0, Q = X := by rw [h0]; simp
  have hreal := real_levels hx L h0' hback
  have hcard := card_levels L h0' hback
  have low : ∀ r ≤ 1, ∀ Q ∈ L r, Fix Φ c u Q := by
    intro r hr Q hQ
    apply C.fix_of_good hc hdeg
    intro A hA
    apply C.good_le1
    have cW := card_W A
    have : A.blocks.card = Q.card := by
      have := congrArg Multiset.card hA
      rw [upMap_blocks, Multiset.card_map] at this
      rw [this]; simp [emb]
    have hxc : x.blocks.card = X.card := by rw [hx]; simp [emb]
    have := hcard r Q hQ
    omega
  have fixall : ∀ r, ∀ Q ∈ L r, Fix Φ c u Q := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases (show r ≤ 1 ∨ ∃ r', r = r' + 2 by
        rcases r with _ | _ | r' <;> simp) with hr | ⟨r', rfl⟩
      · exact low r hr
      have prev : ∀ d ∈ L (r' + 1), Real x c d ∧ Fix Φ c u d :=
        fun d hd => ⟨hreal _ d hd, ih (r' + 1) (by omega) d hd⟩
      have pn : ∀ n, ∀ w ∈ L (r' + 2), PassN L r' n w → Fix Φ c u w := by
        intro n
        induction n with
        | zero =>
          intro w hw hp
          refine fix_step Φ hc hu (L (r' + 1)) (L (r' + 2)) [] prev (hback _ w hw)
            (hstep _) (by simp) ?_
          intro w' hw' hc'
          rcases hp w' hw' hc' with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        | succ n ihn =>
          intro w hw hp
          refine fix_step Φ hc hu (L (r' + 1)) (L (r' + 2))
            ((L (r' + 2)).filter (PassN L r' n)) prev (hback _ w hw) (hstep _) ?_ ?_
          · intro w' hw'
            rw [List.mem_filter, decide_eq_true_iff] at hw'
            exact ⟨hreal _ w' hw'.1, ihn w' hw'.1 hw'.2⟩
          · intro w' hw' hc'
            rcases hp w' hw' hc' with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (by rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hw', h⟩))
      intro v hv
      exact pn D v hv (hcert r' v hv)
  intro A
  obtain ⟨Q, hQ, hAQ⟩ := complete hx L (by rw [h0]; simp) hstep
    (x.blocks.card - (upMap x A).1.blocks.card) (upMap x A) (by
      have := card_le_of_le (show x ≤ (upMap x A).1 from (upMap x A).2)
      omega)
  exact C.good_of_fix hc hdeg (fixall _ Q hQ) A hAQ

end TB


instance (L : ℕ → List (Multiset ℕ)) (r : ℕ) (w : Multiset ℕ) : Decidable (Pass1 L r w) := by
  unfold Pass1; infer_instance

instance (L : ℕ → List (Multiset ℕ)) (r n : ℕ) (w : Multiset ℕ) : Decidable (PassN L r n w) := by
  induction n generalizing w with
  | zero => unfold PassN; infer_instance
  | succ n ih => unfold PassN; infer_instance

/-! ### `x = {2c, c^5}` -/

/-- The levels of `{2, 1^5}` (computed; checked below by `decide`). -/
def lv512 : ℕ → List (Multiset ℕ)
  | 0 => [{2,1,1,1,1,1}]
  | 1 => [{2,2,1,1,1}, {3,1,1,1,1}]
  | 2 => [{2,2,2,1}, {3,2,1,1}, {4,1,1,1}]
  | 3 => [{3,2,2}, {3,3,1}, {4,2,1}, {5,1,1}]
  | 4 => [{4,3}, {5,2}, {6,1}]
  | 5 => [{7}]
  | _ => []


theorem lv512_step : ∀ r, ∀ d ∈ lv512 r, ∀ w ∈ mergesN d, w ∈ lv512 (r + 1) := by
  intro r
  rcases (show r < 6 ∨ 6 ≤ r by omega) with h | h
  · revert r; decide
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 6 := ⟨r - 6, by omega⟩
    simp [lv512]

theorem lv512_back : ∀ r, ∀ w ∈ lv512 (r + 1), ∃ d ∈ lv512 r, w ∈ mergesN d := by
  intro r
  rcases (show r < 5 ∨ 5 ≤ r by omega) with h | h
  · revert r; decide
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 5 := ⟨r - 5, by omega⟩
    simp [lv512]

theorem lv512_cert : ∀ r, ∀ v ∈ lv512 (r + 2), ∀ w ∈ lv512 (r + 2),
    (∀ d ∈ lv512 (r + 1), v ∈ mergesN d → w ∈ mergesN d) →
      w = v ∨ npairs w ≠ npairs v ∨ Pass1 lv512 r w := by
  intro r
  rcases (show r < 4 ∨ 4 ≤ r by omega) with h | h
  · revert r; decide
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 4 := ⟨r - 4, by omega⟩
    simp [lv512]

namespace TB

variable {Φ : Set.Ici x ≃o Set.Ici y} (C : TB x y Φ)

/-- **`(B)` for `x = {2c, c^5}`.** -/
theorem good_c5 {c : Multiset α} (hx : x.blocks = (c + c) ::ₘ Multiset.replicate 5 c) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  have hcx : c ∈ x.blocks := by rw [hx]; simp
  have hc2 : c + c ∈ x.blocks := by rw [hx]; simp
  have hc : c ≠ 0 := x.blocks_ne_zero c hcx
  have hu : C.π c ≠ 0 := y.blocks_ne_zero _ (by rw [← C.map]; exact Multiset.mem_map_of_mem _ hcx)
  have hcc : c + c ≠ c := by
    intro e; apply hc
    have : c + c = c + 0 := by rw [add_zero]; exact e
    exact add_left_cancel this
  have huu : C.π c + C.π c ≠ C.π c := by
    intro e; apply hu
    have : C.π c + C.π c = C.π c + 0 := by rw [add_zero]; exact e
    exact add_left_cancel this
  -- `π (c + c) = π c + π c` from the number of covers of the atom `c + c`
  have hrel : C.π (c + c) = C.π c + C.π c := by
    by_contra hne
    have hW : x.blocks = c ::ₘ c ::ₘ ((c + c) ::ₘ Multiset.replicate 3 c) := by
      rw [hx]; simp only [Multiset.replicate_succ, Multiset.replicate_zero]
      rw [Multiset.cons_swap (c + c) c, Multiset.cons_swap (c + c) c]
    have e1 := npairs_iso Φ (upMap x (atomP hW))
    rw [upMap_atomP hW, (C.good_iff _).mp (C.good_atom hW)] at e1
    have l : (c + c) ::ₘ (c + c) ::ₘ Multiset.replicate 3 c = emb c {2, 2, 1, 1, 1} := by
      simp [emb, two_nsmul, Multiset.replicate_succ]
    rw [l, npairs_emb hc] at e1
    have r : (atomP hW).blocks.map (sπ C.π) =
        (C.π c + C.π c) ::ₘ C.π (c + c) ::ₘ Multiset.replicate 3 (C.π c) := by
      show ((c ::ₘ {c}) ::ₘ ((c + c) ::ₘ Multiset.replicate 3 c).map (fun r => {r})).map
        (sπ C.π) = _
      simp [sπ, Multiset.map_replicate]
    have hw1 : C.π (c + c) ≠ C.π c := fun e => hcc (C.inj _ hc2 _ hcx e)
    rw [r, npairs_cons_out (by
        simp only [Multiset.mem_cons, Multiset.mem_replicate]
        rintro (h | ⟨-, h⟩)
        · exact hne h.symm
        · exact huu h),
      npairs_cons_out (by
        simp only [Multiset.mem_replicate]
        rintro ⟨-, h⟩; exact hw1 h),
      npairs_rep _ 3 (by omega)] at e1
    have t1 : (Multiset.replicate 3 (C.π c)).toFinset = {C.π c} := by
      ext z
      simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [Multiset.toFinset_cons, t1, Finset.card_pair hw1] at e1
    simp only [Finset.card_singleton] at e1
    have : npairs ({2, 2, 1, 1, 1} : Multiset ℕ) = 3 := by decide
    omega
  have hdeg : ∀ w ∈ x.blocks, ∃ j : ℕ, w = j • c ∧ C.π w = j • C.π c := by
    intro w hw
    rw [hx] at hw
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hw
    rcases hw with rfl | ⟨-, rfl⟩
    · exact ⟨2, by rw [two_nsmul], by rw [hrel, two_nsmul]⟩
    · exact ⟨1, by rw [one_nsmul], by rw [one_nsmul]⟩
  have hX : x.blocks = emb c {2, 1, 1, 1, 1, 1} := by
    rw [hx]; simp [emb, two_nsmul, Multiset.replicate_succ]
  exact C.good_all_small hc hu hdeg hX lv512 rfl lv512_step lv512_back lv512_cert

end TB

/-! ### `x = {a^6}` -/

/-- The levels of `{1^6}` (computed; checked below by `decide`). -/
def lv6 : ℕ → List (Multiset ℕ)
  | 0 => [{1,1,1,1,1,1}]
  | 1 => [{2,1,1,1,1}]
  | 2 => [{2,2,1,1}, {3,1,1,1}]
  | 3 => [{2,2,2}, {3,2,1}, {4,1,1}]
  | 4 => [{3,3}, {4,2}, {5,1}]
  | 5 => [{6}]
  | _ => []


theorem lv6_step : ∀ r, ∀ d ∈ lv6 r, ∀ w ∈ mergesN d, w ∈ lv6 (r + 1) := by
  intro r
  rcases (show r < 6 ∨ 6 ≤ r by omega) with h | h
  · revert r; decide
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 6 := ⟨r - 6, by omega⟩
    simp [lv6]

theorem lv6_back : ∀ r, ∀ w ∈ lv6 (r + 1), ∃ d ∈ lv6 r, w ∈ mergesN d := by
  intro r
  rcases (show r < 5 ∨ 5 ≤ r by omega) with h | h
  · revert r; decide
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 5 := ⟨r - 5, by omega⟩
    simp [lv6]

theorem lv6_cert : ∀ r, ∀ v ∈ lv6 (r + 2), PassN lv6 r 2 v := by
  intro r
  rcases (show r < 4 ∨ 4 ≤ r by omega) with h | h
  · revert r; decide
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 4 := ⟨r - 4, by omega⟩
    simp [lv6]

namespace TB

variable {Φ : Set.Ici x ≃o Set.Ici y} (C : TB x y Φ)

/-- **`(B)` for `x = {a^6}`.** -/
theorem good_a6 {a : Multiset α} (hx : x.blocks = Multiset.replicate 6 a) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  have hax : a ∈ x.blocks := by rw [hx]; simp
  have ha : a ≠ 0 := x.blocks_ne_zero a hax
  have hu : C.π a ≠ 0 := y.blocks_ne_zero _ (by rw [← C.map]; exact Multiset.mem_map_of_mem _ hax)
  have hdeg : ∀ w ∈ x.blocks, ∃ j : ℕ, w = j • a ∧ C.π w = j • C.π a := by
    intro w hw
    rw [hx, Multiset.mem_replicate] at hw
    rw [hw.2]; exact ⟨1, by rw [one_nsmul], by rw [one_nsmul]⟩
  have hX : x.blocks = emb a {1, 1, 1, 1, 1, 1} := by
    rw [hx]; simp [emb, Multiset.replicate_succ]
  exact C.good_all_smallN ha hu hdeg hX lv6 rfl lv6_step lv6_back 2 lv6_cert

end TB

/-! ### Type one and `{2c, c^n}` for all `k ≥ 6` -/

namespace TB

variable {Φ : Set.Ici x ≃o Set.Ici y} (C : TB x y Φ)

/-- **`(B)` for `x = {a^k}`, `k ≥ 6`.** -/
theorem good_type1_all (hA3 : HA3 α β) (hA2 : HA2 α β) (hA21 : HA21 α β) {a : Multiset α}
    {k : ℕ} (hk : 6 ≤ k) (hx : x.blocks = Multiset.replicate k a) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  obtain ⟨k2, rfl⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
  have hx' : x.blocks = a ::ₘ a ::ₘ Multiset.replicate k2 a := by
    rw [hx]; simp [Multiset.replicate_succ]
  rcases (show k2 = 4 ∨ k2 = 5 ∨ 6 ≤ k2 by omega) with h | h | h
  · subst h; exact C.good_a6 hx
  · subst h
    have hup := upMap_atomP hx'
    obtain ⟨C'⟩ := hA21 _ _ (upMap x (atomP hx')).1 (Φ (upMap x (atomP hx'))).1
      (restr Φ (upMap x (atomP hx'))) a 5 le_rfl hup
    exact C.good_type1_of (by omega) hx' ⟨C', C'.good_c5 hup⟩
  · exact C.good_type1 hA3 hA2 hA21 h hx'

/-- **`(B)` for `x = {2c, c^n}`, `n ≥ 5`.** -/
theorem good_one_double_all (hA3 : HA3 α β) (hA2 : HA2 α β) {c : Multiset α} {n : ℕ}
    (hn : 5 ≤ n) (hx : x.blocks = (c + c) ::ₘ Multiset.replicate n c) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  rcases (show n = 5 ∨ 6 ≤ n by omega) with h | h
  · subst h; exact C.good_c5 hx
  · exact C.good_one_double hA3 hA2 h hx

end TB

/-! ### At most two different blocks, `k ≥ 6` -/

/-- **`(B)` for at most two different blocks and `k ≥ 6`**: for the type-two case with both
values at least twice the `TB` comes from `HA2`; otherwise any `TB` works. -/
theorem good_le2 (hA3 : HA3 α β) (hA2 : HA2 α β) (hA21 : HA21 α β) {Φ : Set.Ici x ≃o Set.Ici y}
    (hC : Nonempty (TB x y Φ)) (h2 : x.blocks.toFinset.card ≤ 2) (hk : 6 ≤ x.blocks.card) :
    ∃ C : TB x y Φ, ∀ A : MultisetPartition x.blocks, C.Good A := by
  obtain ⟨C⟩ := hC
  have hpos : 0 < x.blocks.toFinset.card := by
    rw [Finset.card_pos, Multiset.toFinset_nonempty]
    intro h; rw [h] at hk; simp at hk
  rcases (show x.blocks.toFinset.card = 1 ∨ x.blocks.toFinset.card = 2 by omega) with h1 | h2'
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hall : ∀ w ∈ x.blocks, w = a := fun w hw => by
      have : w ∈ x.blocks.toFinset := Multiset.mem_toFinset.mpr hw
      rw [ha] at this; simpa using this
    have hx : x.blocks = Multiset.replicate x.blocks.card a := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    exact ⟨C, C.good_type1_all hA3 hA2 hA21 hk hx⟩
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h2'
  have hval : ∀ w ∈ x.blocks, w = a ∨ w = b := fun w hw => by
    have : w ∈ x.blocks.toFinset := Multiset.mem_toFinset.mpr hw
    rw [he] at this; simpa using this
  have hax : a ∈ x.blocks := Multiset.mem_toFinset.mp (by rw [he]; simp)
  have hbx : b ∈ x.blocks := Multiset.mem_toFinset.mp (by rw [he]; simp)
  have e := two_val_eq hab x.blocks hval
  have ca : 1 ≤ x.blocks.count a := Multiset.count_pos.mpr hax
  have cb : 1 ≤ x.blocks.count b := Multiset.count_pos.mpr hbx
  have ck : x.blocks.card = x.blocks.count a + x.blocks.count b := by
    conv_lhs => rw [e]
    simp
  -- one value once
  have one : ∀ p q : Multiset α, p ≠ q → x.blocks = p ::ₘ Multiset.replicate (x.blocks.card - 1) q →
      ∃ C : TB x y Φ, ∀ A : MultisetPartition x.blocks, C.Good A := by
    intro p q hpq hx
    by_cases d : p = q + q
    · rw [d] at hx
      exact ⟨C, C.good_one_double_all hA3 hA2 (by omega) hx⟩
    · exact ⟨C, C.good_one_gen hA3 hpq d (by omega) hx⟩
  rcases (show x.blocks.count a = 1 ∨ x.blocks.count b = 1 ∨
      (2 ≤ x.blocks.count a ∧ 2 ≤ x.blocks.count b) by omega) with h | h | ⟨h1, h2⟩
  · apply one a b hab
    conv_lhs => rw [e]
    rw [h, show x.blocks.card - 1 = x.blocks.count b by omega]; simp
  · apply one b a (Ne.symm hab)
    conv_lhs => rw [e]
    rw [h, show x.blocks.card - 1 = x.blocks.count a by omega, Multiset.replicate_one,
      Multiset.add_comm, Multiset.singleton_add]
  · exact two_all hA3 hA2 Φ hab hval h1 h2 hk

end small

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.cov_emb
#print axioms OMA.S_oeis_a369713.fix_step
#print axioms OMA.S_oeis_a369713.TB.good_all_small
#print axioms OMA.S_oeis_a369713.TB.good_c5
#print axioms OMA.S_oeis_a369713.TB.good_a6
#print axioms OMA.S_oeis_a369713.TB.good_type1_all
#print axioms OMA.S_oeis_a369713.TB.good_one_double_all
#print axioms OMA.S_oeis_a369713.good_le2
