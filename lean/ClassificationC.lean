import ClassificationBase

/-!
# Theorem C without hypotheses (paper 5, Theorem 4.1)

The rank of an element of `V_s` and its invariance under isomorphisms of lower intervals;
the base shapes of Theorem C and the partner lists of the shapes in `X'`.
-/

namespace OMA.S_oeis_a369713

section rankC

variable {α β : Type*}

/-- The rank of `z ∈ V_s`: `|s|` minus the number of blocks. -/
def rk {s : Multiset α} (z : MultisetPartition s) : ℕ := s.card - z.blocks.card

theorem rk_covBy {s : Multiset α} {y z : MultisetPartition s} (h : y ⋖ z) : rk z = rk y + 1 := by
  have h1 := ((covBy_iff_card y z).mp h).2
  have h2 := card_blocks_le y
  unfold rk
  omega

theorem rk_botP (s : Multiset α) : rk (botP s) = 0 := by
  unfold rk botP singletons
  simp

theorem exists_lowerCover [DecidableEq α] {s : Multiset α} (z : MultisetPartition s)
    (hz : z ≠ botP s) : ∃ y, y ⋖ z := by
  obtain ⟨D, hD, hD2⟩ := exists_big_block z hz
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < D.card by omega)
  have hDa : ({a} : Multiset α) + D.erase a = D := by
    rw [Multiset.singleton_add, Multiset.cons_erase ha]
  have hne : D.erase a ≠ 0 := Multiset.card_pos.mp (by
    rw [Multiset.card_erase_of_mem ha, Nat.pred_eq_sub_one]; omega)
  let y : MultisetPartition s :=
    ⟨{a} ::ₘ D.erase a ::ₘ z.blocks.erase D, by
      rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, hDa, ← Multiset.sum_cons,
        Multiset.cons_erase hD, z.sum_blocks], by
      intro E hE
      simp only [Multiset.mem_cons] at hE
      rcases hE with h | h | h
      · rw [h]; exact Multiset.singleton_ne_zero a
      · rw [h]; exact hne
      · exact z.blocks_ne_zero E (Multiset.mem_of_mem_erase h)⟩
  refine ⟨y, (covBy_iff_split y z).mpr ⟨{a}, D.erase a, z.blocks.erase D,
    Multiset.singleton_ne_zero a, hne, rfl, ?_⟩⟩
  rw [hDa, Multiset.cons_erase hD]

theorem rk_ne_zero [DecidableEq α] {s : Multiset α} {z : MultisetPartition s} (h : rk z ≠ 0) :
    ∃ y, y ⋖ z := by
  apply exists_lowerCover
  intro e; rw [e, rk_botP] at h; exact h rfl

/-- An isomorphism between posets with compatible rank functions preserves the rank. -/
theorem rank_iso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P → ℕ) (g : Q → ℕ)
    (hf : ∀ a b, a ⋖ b → f b = f a + 1) (hf' : ∀ b, f b ≠ 0 → ∃ a, a ⋖ b)
    (hg : ∀ a b, a ⋖ b → g b = g a + 1) (hg' : ∀ b, g b ≠ 0 → ∃ a, a ⋖ b) (Φ : P ≃o Q) :
    ∀ p, g (Φ p) = f p := by
  suffices key : ∀ n p, f p = n → g (Φ p) = f p from fun p => key _ p rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [hp]
    by_contra hne
    obtain ⟨a, ha⟩ := hg' _ hne
    have h1 := (apply_covBy_apply_iff Φ.symm).mpr ha
    rw [Φ.symm_apply_apply] at h1
    have := hf _ _ h1
    omega
  | succ n ih =>
    intro p hp
    obtain ⟨a, ha⟩ := hf' p (by omega)
    have h1 := hf _ _ ha
    have h2 := ih a (by omega)
    have h3 := hg _ _ ((apply_covBy_apply_iff Φ).mpr ha)
    omega

theorem rk_iic_covBy {s : Multiset α} {x : MultisetPartition s} (a b : Set.Iic x) (h : a ⋖ b) :
    rk b.1 = rk a.1 + 1 := rk_covBy ((iic_covBy_iff a b).mp h)

theorem rk_iic_ne_zero [DecidableEq α] {s : Multiset α} {x : MultisetPartition s} (b : Set.Iic x)
    (h : rk b.1 ≠ 0) : ∃ a, a ⋖ b := by
  obtain ⟨y, hy⟩ := rk_ne_zero h
  exact ⟨⟨y, hy.le.trans b.2⟩, (iic_covBy_iff _ _).mpr hy⟩

/-- Ranks are preserved by an isomorphism `↓x ≅ V_B`. -/
theorem rk_iso [DecidableEq α] [DecidableEq β] {s : Multiset α} {x : MultisetPartition s}
    {B : Multiset β} (Φ : Set.Iic x ≃o MultisetPartition B) (z : Set.Iic x) :
    rk (Φ z) = rk z.1 :=
  rank_iso (fun z : Set.Iic x => rk z.1) rk rk_iic_covBy rk_iic_ne_zero
    (fun _ _ h => rk_covBy h) (fun _ h => rk_ne_zero h) Φ z

/-- Ranks are preserved by an isomorphism `↓x ≅ ↓y`. -/
theorem rk_iso_iic [DecidableEq α] [DecidableEq β] {s : Multiset α} {x : MultisetPartition s}
    {t : Multiset β} {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    rk (Φ z).1 = rk z.1 :=
  rank_iso (fun z : Set.Iic x => rk z.1) (fun z : Set.Iic y => rk z.1) rk_iic_covBy
    rk_iic_ne_zero rk_iic_covBy rk_iic_ne_zero Φ z

/-- The rank is the mass `∑ (|E| - 1)` of the non-unit blocks. -/
theorem mass_eq [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) :
    (nonunit z.blocks).sum.card = rk z + (nonunit z.blocks).card := by
  have h := congrArg Multiset.card (nonunit_add_units z)
  have hle := nonunit_sum_le z
  rw [Multiset.card_add, singletons, Multiset.card_map, Multiset.card_sub hle] at h
  have h1 : (nonunit z.blocks).card ≤ (nonunit z.blocks).sum.card :=
    card_le_card_sum (fun E hE => z.blocks_ne_zero E (Multiset.mem_of_mem_filter hE))
  have h2 := Multiset.card_le_card hle
  unfold rk
  omega

theorem rk_oneBlock {B : Multiset α} (hB : B ≠ 0) : rk (oneBlock B hB) = B.card - 1 := by
  unfold rk oneBlock; simp

theorem rk_top_of_iso [DecidableEq α] [DecidableEq β] {s : Multiset α} {x : MultisetPartition s}
    {B : Multiset β} (hB : B ≠ 0) (Φ : Set.Iic x ≃o MultisetPartition B) :
    rk x = B.card - 1 := by
  have := rk_iso Φ ⟨x, Set.mem_Iic.mpr le_rfl⟩
  rw [iso_top hB, rk_oneBlock] at this
  exact this.symm

/-! ### Packing -/

theorem pack_block_le {N W : Multiset (Multiset α)} (h : Pack N W) {E : Multiset α} (hE : E ∈ N) :
    ∃ F ∈ W, E ≤ F := by
  obtain ⟨c, hc, hrel⟩ := h
  rw [← hc] at hE
  obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp (show E ∈ Multiset.join c from hE)
  obtain ⟨F, hF, hGF⟩ := Multiset.exists_mem_of_rel_of_mem hrel hG
  exact ⟨F, hF, (Multiset.le_sum_of_mem hEG).trans hGF⟩

theorem pack_two {N1 N2 : Multiset (Multiset α)} {F1 F2 : Multiset α} (W : Multiset (Multiset α))
    (h1 : N1.sum ≤ F1) (h2 : N2.sum ≤ F2) : Pack (N1 + N2) (F1 ::ₘ F2 ::ₘ W) := by
  refine ⟨N1 ::ₘ N2 ::ₘ W.map (fun _ => 0), by simp, ?_⟩
  refine Multiset.Rel.cons h1 (Multiset.Rel.cons h2 ?_)
  rw [Multiset.rel_map_left]
  exact Multiset.rel_refl_of_refl_on (fun _ _ => by simp)

theorem pack_one {N1 : Multiset (Multiset α)} {F1 : Multiset α} (W : Multiset (Multiset α))
    (h1 : N1.sum ≤ F1) : Pack N1 (F1 ::ₘ W) := by
  refine ⟨N1 ::ₘ W.map (fun _ => 0), by simp, ?_⟩
  refine Multiset.Rel.cons h1 ?_
  rw [Multiset.rel_map_left]
  exact Multiset.rel_refl_of_refl_on (fun _ _ => by simp)

/-- The element of `V_s` with the given non-unit blocks. -/
theorem exists_elem [DecidableEq α] (s : Multiset α) (N : Multiset (Multiset α))
    (hN : ∀ E ∈ N, 2 ≤ E.card) (hs : N.sum ≤ s) :
    ∃ z : MultisetPartition s, nonunit z.blocks = N :=
  ⟨ofNonunit s N hN hs, nonunit_ofNonunit _ _ _ _⟩

end rankC

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section toolsC

variable {α β : Type*}

theorem nonunit_two {s : Multiset α} (z : MultisetPartition s) :
    ∀ E ∈ nonunit z.blocks, 2 ≤ E.card := fun _ hE => (Multiset.mem_filter.mp hE).2

theorem two_mul_card_le {N : Multiset (Multiset α)} (h : ∀ E ∈ N, 2 ≤ E.card) :
    2 * N.card ≤ N.sum.card := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons E N ih =>
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
    have := h E (Multiset.mem_cons_self _ _)
    have := ih (fun F hF => h F (Multiset.mem_cons_of_mem hF))
    omega

/-- One block of a multiset of non-unit blocks with given mass is bounded. -/
theorem card_le_of_mem_mass [DecidableEq α] {N : Multiset (Multiset α)} (h : ∀ E ∈ N, 2 ≤ E.card) {E : Multiset α}
    (hE : E ∈ N) : E.card + 2 * (N.card - 1) ≤ N.sum.card := by
  have hN := Multiset.cons_erase hE
  have h2 := two_mul_card_le (N := N.erase E) (fun F hF => h F (Multiset.mem_of_mem_erase hF))
  have hc := Multiset.card_erase_of_mem hE
  have hs : N.sum.card = E.card + (N.erase E).sum.card := by
    conv_lhs => rw [← hN]
    rw [Multiset.sum_cons, Multiset.card_add]
  rw [hc, Nat.pred_eq_sub_one] at h2
  omega

theorem rank_one_form [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) (h : rk z = 1) :
    ∃ P, P.card = 2 ∧ nonunit z.blocks = {P} := by
  have hm := mass_eq z
  have h2 := two_mul_card_le (nonunit_two z)
  rw [h] at hm
  have hk : (nonunit z.blocks).card = 1 := by
    rcases Nat.lt_or_ge (nonunit z.blocks).card 1 with hl | hl
    · have h0 : nonunit z.blocks = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [h0] at hm; simp at hm
    · omega
  obtain ⟨P, hP⟩ := Multiset.card_eq_one.mp hk
  refine ⟨P, ?_, hP⟩
  rw [hP] at hm; simp at hm; omega

/-- The non-unit blocks of an element below `x` lie in blocks of `x`. -/
theorem block_le_of_le [DecidableEq α] {s : Multiset α} {z x : MultisetPartition s} (h : z ≤ x)
    {E : Multiset α} (hE : E ∈ nonunit z.blocks) : ∃ F ∈ nonunit x.blocks, E ≤ F :=
  pack_block_le ((le_iff_pack z x).mp h) hE

/-- Elements below `x` with prescribed non-unit blocks. -/
theorem exists_elem_le [DecidableEq α] {s : Multiset α} (x : MultisetPartition s)
    (N : Multiset (Multiset α)) (hN : ∀ E ∈ N, 2 ≤ E.card) (hp : Pack N (nonunit x.blocks)) :
    ∃ z : MultisetPartition s, nonunit z.blocks = N ∧ z ≤ x := by
  have hs : N.sum ≤ s := hp.sum_le.trans (nonunit_sum_le x)
  refine ⟨ofNonunit s N hN hs, nonunit_ofNonunit _ _ _ _, ?_⟩
  rw [le_iff_pack, nonunit_ofNonunit]
  exact hp

theorem rk_of_nonunit [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) {N : Multiset (Multiset α)}
    (h : nonunit z.blocks = N) : rk z = N.sum.card - N.card := by
  have := mass_eq z
  rw [h] at this
  omega

/-- Rank-one elements of `V_B`: one non-unit block, a pair dividing `B`. -/
theorem rank_one_le [DecidableEq α] {B : Multiset α} (z : MultisetPartition B) (h : rk z = 1) :
    ∃ P, P.card = 2 ∧ P ≤ B ∧ nonunit z.blocks = {P} := by
  obtain ⟨P, hP, hz⟩ := rank_one_form z h
  refine ⟨P, hP, ?_, hz⟩
  have := nonunit_sum_le z
  rw [hz, Multiset.sum_singleton] at this
  exact this

theorem rank_one_replicate [DecidableEq α] (u : α) (n : ℕ)
    (z : MultisetPartition (Multiset.replicate n u)) (h : rk z = 1) :
    nonunit z.blocks = {Multiset.replicate 2 u} := by
  obtain ⟨P, hP, hle, hz⟩ := rank_one_le z h
  rw [hz, eq_replicate_of_le_replicate hle, hP]

/-- Pigeonhole along an order isomorphism. -/
theorem pigeon_iso {P Q : Type*} (Φ : P ≃ Q) (A : P → Prop) (A' : Q → Prop)
    (hA : ∀ p, A p → A' (Φ p)) (N M : ℕ) (f : ℕ → P) (hf : ∀ c < N, A (f c))
    (hinj : ∀ c < N, ∀ d < N, f c = f d → c = d) (Rel : Q → ℕ → Prop)
    (hR : ∀ q, A' q → ∃ j, 1 ≤ j ∧ j ≤ M ∧ Rel q j)
    (huniq : ∀ q q' j, Rel q j → Rel q' j → q = q') : N ≤ M := by
  have hex : ∀ c, ∃ j, c < N → 1 ≤ j ∧ j ≤ M ∧ Rel (Φ (f c)) j := by
    intro c
    by_cases hc : c < N
    · obtain ⟨j, h1, h2, h3⟩ := hR _ (hA _ (hf c hc))
      exact ⟨j, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose κ hκ using hex
  have hinj' : Set.InjOn κ (Finset.range N : Set ℕ) := by
    intro a ha b hb e
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    apply hinj a ha b hb
    apply Φ.injective
    exact huniq _ _ (κ a) (hκ a ha).2.2 (e ▸ (hκ b hb).2.2)
  have := Finset.card_le_card_of_injOn κ (t := Finset.Icc 1 M) (by
    intro a ha
    simp only [Finset.coe_range, Set.mem_Iio] at ha
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨(hκ a ha).1, (hκ a ha).2.1⟩) hinj'
  simpa using this

/-- A pair below a pair is equal to it. -/
theorem eq_of_le_pair {P F : Multiset α} (h : P ≤ F) (hP : P.card = 2) (hF : F.card = 2) : P = F :=
  Multiset.eq_of_le_of_card_le h (by omega)

/-- The pairs below `{t₁, t₂, t₃}`. -/
theorem pair_le_three [DecidableEq α] {P : Multiset α} {t1 t2 t3 : α} (h : P ≤ {t1, t2, t3})
    (hP : P.card = 2) : P = {t2, t3} ∨ P = {t1, t3} ∨ P = {t1, t2} := by
  have := Multiset.mem_powersetCard.mpr ⟨h, hP⟩
  simp [Multiset.insert_eq_cons, Multiset.powersetCard_cons, Multiset.powersetCard_one] at this
  rcases this with h | h | h <;> simp_all [Multiset.insert_eq_cons, Multiset.cons_swap]

end toolsC

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section partnersC

variable {α β : Type*}

/-! ### Encoded elements of `V_B` (colours `Fin k`) -/

theorem sum_map_map (f : α → β) (M : Multiset (Multiset α)) :
    (M.map (Multiset.map f)).sum = M.sum.map f := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons E M ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, Multiset.map_add]

/-- The validity of an encoded element. -/
def EncOK {k : ℕ} (B₀ : Multiset (Fin k)) (M : Multiset (Multiset (Fin k))) : Prop :=
  (∀ E ∈ M, 2 ≤ E.card) ∧ M.sum ≤ B₀

instance {k : ℕ} (B₀ : Multiset (Fin k)) (M : Multiset (Multiset (Fin k))) :
    Decidable (EncOK B₀ M) := by unfold EncOK; infer_instance

/-- The element of `V_{f(B₀)}` with non-unit blocks `f(M)`. -/
noncomputable def encElem [DecidableEq β] {k : ℕ} (f : Fin k → β) (B₀ : Multiset (Fin k))
    (M : Multiset (Multiset (Fin k))) : MultisetPartition (B₀.map f) := by
  classical
  exact if h : EncOK B₀ M then
    ofNonunit _ (M.map (Multiset.map f))
      (fun E hE => by
        obtain ⟨E₀, hE₀, rfl⟩ := Multiset.mem_map.mp hE
        rw [Multiset.card_map]; exact h.1 E₀ hE₀)
      (by rw [sum_map_map]; exact Multiset.map_le_map h.2)
  else botP _

theorem nonunit_encElem [DecidableEq β] {k : ℕ} (f : Fin k → β) (B₀ : Multiset (Fin k))
    (M : Multiset (Multiset (Fin k))) (h : EncOK B₀ M) :
    nonunit (encElem f B₀ M).blocks = M.map (Multiset.map f) := by
  unfold encElem
  rw [dif_pos h]
  exact nonunit_ofNonunit _ _ _ _

theorem rk_encElem [DecidableEq β] {k : ℕ} (f : Fin k → β) (B₀ : Multiset (Fin k))
    (M : Multiset (Multiset (Fin k))) (h : EncOK B₀ M) :
    rk (encElem f B₀ M) = M.sum.card - M.card := by
  rw [rk_of_nonunit _ (nonunit_encElem f B₀ M h), sum_map_map, Multiset.card_map,
    Multiset.card_map]

theorem encElem_inj [DecidableEq β] {k : ℕ} {f : Fin k → β} (hf : Function.Injective f)
    {B₀ : Multiset (Fin k)} {M M' : Multiset (Multiset (Fin k))} (h : EncOK B₀ M)
    (h' : EncOK B₀ M') (e : encElem f B₀ M = encElem f B₀ M') : M = M' := by
  have := congrArg (fun z => nonunit z.blocks) e
  simp only [nonunit_encElem f B₀ M h, nonunit_encElem f B₀ M' h'] at this
  exact Multiset.map_injective (Multiset.map_injective hf) this

/-! ### Lower intervals of a non-simple element -/

theorem iso_nonunit_inj [DecidableEq α] [DecidableEq β] {s : Multiset α} {x : MultisetPartition s}
    {B : Multiset β} (Φ : Set.Iic x ≃o MultisetPartition B) (a b : Set.Iic x)
    (h : nonunit (Φ a).blocks = nonunit (Φ b).blocks) :
    nonunit a.1.blocks = nonunit b.1.blocks := by
  rw [Φ.injective (eq_of_nonunit_eq h)]

/-- Rank-one elements below `x`. -/
theorem rank_one_iic [DecidableEq α] {s : Multiset α} {x : MultisetPartition s} (z : Set.Iic x)
    (h : rk z.1 = 1) : ∃ P, P.card = 2 ∧ nonunit z.1.blocks = {P} ∧
      ∃ F ∈ nonunit x.blocks, P ≤ F := by
  obtain ⟨P, hP, hz⟩ := rank_one_form z.1 h
  obtain ⟨F, hF, hPF⟩ := block_le_of_le z.2 (show P ∈ nonunit z.1.blocks by rw [hz]; simp)
  exact ⟨P, hP, hz, F, hF, hPF⟩

/-- An element below `x` with one prescribed non-unit pair. -/
theorem exists_pair_le [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {P F : Multiset α}
    (hP : P.card = 2) (hF : F ∈ nonunit x.blocks) (hPF : P ≤ F) :
    ∃ z : Set.Iic x, nonunit z.1.blocks = {P} ∧ rk z.1 = 1 := by
  obtain ⟨z, hz, hle⟩ := exists_elem_le x {P} (by simp; omega) (pack_single_of_le hF hPF)
  refine ⟨⟨z, hle⟩, hz, ?_⟩
  rw [rk_of_nonunit z hz]; simp; omega

/-- In `↓x ≅ V(u^n)` all pairs below blocks of `x` are equal (one atom). -/
theorem pair_eq_of_replicate [DecidableEq α] [DecidableEq β] {s : Multiset α}
    {x : MultisetPartition s} (u : β) (n : ℕ)
    (Φ : Set.Iic x ≃o MultisetPartition (Multiset.replicate n u)) {P P' F F' : Multiset α}
    (hP : P.card = 2) (hP' : P'.card = 2) (hF : F ∈ nonunit x.blocks) (hF' : F' ∈ nonunit x.blocks)
    (hPF : P ≤ F) (hPF' : P' ≤ F') : P = P' := by
  obtain ⟨z, hz, hr⟩ := exists_pair_le x hP hF hPF
  obtain ⟨z', hz', hr'⟩ := exists_pair_le x hP' hF' hPF'
  have e1 := rank_one_replicate u n (Φ z) (by rw [rk_iso]; exact hr)
  have e2 := rank_one_replicate u n (Φ z') (by rw [rk_iso]; exact hr')
  have := iso_nonunit_inj Φ z z' (e1.trans e2.symm)
  rw [hz, hz'] at this
  exact Multiset.singleton_inj.mp this

theorem mass_of_iso [DecidableEq α] [DecidableEq β] {s : Multiset α} {x : MultisetPartition s}
    {B : Multiset β} (hB : B ≠ 0) (Φ : Set.Iic x ≃o MultisetPartition B) :
    (nonunit x.blocks).sum.card = B.card - 1 + (nonunit x.blocks).card := by
  rw [mass_eq x, rk_top_of_iso hB Φ]

theorem pair_inj_left {a b c : α} (h : ({a, b} : Multiset α) = {a, c}) : b = c := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_inj_right] at h
  exact Multiset.singleton_inj.mp h

theorem pair_inj_right {a b c : α} (h : ({a, c} : Multiset α) = {b, c}) : a = b := by
  rw [Multiset.pair_comm a c, Multiset.pair_comm b c] at h
  exact pair_inj_left h

/-! ### Partners of `(3)`, `(2,1)` and `(4)` -/

/-- Two blocks of total size `4`. -/
theorem two_pairs [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) (hx : IsMulti x)
    (hm : (nonunit x.blocks).sum.card = 2 + (nonunit x.blocks).card) :
    ∃ E1 E2, E1.card = 2 ∧ E2.card = 2 ∧ nonunit x.blocks = {E1, E2} := by
  have h2 := two_mul_card_le (nonunit_two x)
  unfold IsMulti at hx
  obtain ⟨E1, E2, hN⟩ := Multiset.card_eq_two.mp (show (nonunit x.blocks).card = 2 by omega)
  have hc1 := nonunit_two x E1 (by rw [hN]; simp)
  have hc2 := nonunit_two x E2 (by rw [hN]; simp)
  rw [hN] at hm
  simp at hm
  exact ⟨E1, E2, by omega, by omega, hN⟩

/-- **Partners of `(3)`** (Theorem 4.1): `x̄ = {E, E}` with `E` a pair. -/
theorem partner_three [DecidableEq α] [DecidableEq β] (u : β) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition (Multiset.replicate 3 u)) :
    ∃ E : Multiset α, E.card = 2 ∧ nonunit x.blocks = {E, E} := by
  have hm := mass_of_iso (by simp) Φ
  rw [Multiset.card_replicate] at hm
  obtain ⟨E1, E2, h1, h2, hN⟩ := two_pairs x hx hm
  have := pair_eq_of_replicate u 3 Φ h1 h2 (by rw [hN]; simp) (by rw [hN]; simp) le_rfl le_rfl
  exact ⟨E1, h1, by rw [hN, ← this]⟩

/-- **Partners of `(2,1)`** (Theorem 4.1): two different pairs. -/
theorem partner_two_one [DecidableEq α] [DecidableEq β] {a b : β} (hab : a ≠ b) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition ({a, a, b} : Multiset β)) :
    ∃ E1 E2 : Multiset α, E1.card = 2 ∧ E2.card = 2 ∧ E1 ≠ E2 ∧ nonunit x.blocks = {E1, E2} := by
  have hm := mass_of_iso (by simp) Φ
  simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at hm
  obtain ⟨E1, E2, h1, h2, hN⟩ := two_pairs x hx (by omega)
  refine ⟨E1, E2, h1, h2, fun heq => ?_, hN⟩
  have hB1 : ({a, a} : Multiset β) ≤ {a, a, b} := by
    simp only [Multiset.insert_eq_cons]
    exact Multiset.cons_le_cons a (Multiset.singleton_le.mpr (by simp))
  have hB2 : ({a, b} : Multiset β) ≤ {a, a, b} := by
    simp only [Multiset.insert_eq_cons]
    exact Multiset.cons_le_cons a (Multiset.singleton_le.mpr (by simp))
  obtain ⟨α1, hα1⟩ := exists_elem ({a, a, b} : Multiset β) {{a, a}} (by simp) (by simpa using hB1)
  obtain ⟨α2, hα2⟩ := exists_elem ({a, a, b} : Multiset β) {{a, b}} (by simp) (by simpa using hB2)
  have r1 : rk α1 = 1 := by rw [rk_of_nonunit α1 hα1]; simp
  have r2 : rk α2 = 1 := by rw [rk_of_nonunit α2 hα2]; simp
  have key : ∀ α0 : MultisetPartition ({a, a, b} : Multiset β), rk α0 = 1 →
      nonunit (Φ.symm α0).1.blocks = {E1} := by
    intro α0 hr
    have hr' : rk (Φ.symm α0).1 = 1 := by rw [← rk_iso Φ, Φ.apply_symm_apply]; exact hr
    obtain ⟨P, hP, hz, F, hF, hPF⟩ := rank_one_iic (Φ.symm α0) hr'
    rw [hN] at hF
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
    rw [hz]
    rcases hF with rfl | rfl
    · rw [eq_of_le_pair hPF hP h1]
    · rw [eq_of_le_pair hPF hP h2, heq]
  have e := Φ.symm.injective (Subtype.ext
    (eq_of_nonunit_eq ((key α1 r1).trans (key α2 r2).symm)))
  rw [e, hα2] at hα1
  exact hab (pair_inj_left (Multiset.singleton_inj.mp hα1)).symm

end partnersC

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section fourC

variable {α β : Type*}

theorem rk_iso_symm [DecidableEq α] [DecidableEq β] {s : Multiset α} {x : MultisetPartition s}
    {B : Multiset β} (Φ : Set.Iic x ≃o MultisetPartition B) (p : MultisetPartition B) :
    rk (Φ.symm p).1 = rk p := by
  rw [← rk_iso Φ, Φ.apply_symm_apply]

theorem sum_card_of_pairs {Z : Multiset (Multiset α)} (h : ∀ F ∈ Z, F.card = 2) :
    Z.sum.card = 2 * Z.card := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons E Z ih =>
    rw [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons,
      h E (Multiset.mem_cons_self _ _), ih (fun F hF => h F (Multiset.mem_cons_of_mem hF))]
    ring

theorem small_blocks {Z : Multiset (Multiset α)} (h : ∀ F ∈ Z, 2 ≤ F.card) (hs : Z.sum.card ≤ 3) :
    Z = 0 ∨ ∃ F, Z = {F} := by
  have := two_mul_card_le h
  rcases Nat.lt_or_ge Z.card 1 with hl | hl
  · left; exact Multiset.card_eq_zero.mp (by omega)
  · right; exact Multiset.card_eq_one.mp (by omega)

/-- Unpacking a packing into two blocks. -/
theorem pack_two_inv {Z : Multiset (Multiset α)} {F1 F2 : Multiset α}
    (h : Pack Z ({F1, F2} : Multiset (Multiset α))) :
    ∃ Z1 Z2, Z = Z1 + Z2 ∧ Z1.sum ≤ F1 ∧ Z2.sum ≤ F2 := by
  obtain ⟨c, hc, hrel⟩ := h
  rw [Multiset.insert_eq_cons] at hrel
  obtain ⟨G1, c', hG1, hrel', rfl⟩ := Multiset.rel_cons_right.mp hrel
  obtain ⟨G2, c'', hG2, hrel'', rfl⟩ := Multiset.rel_cons_right.mp
    (show Multiset.Rel _ c' (F2 ::ₘ 0) from hrel')
  rw [Multiset.rel_zero_right] at hrel''
  subst hrel''
  exact ⟨G1, G2, by rw [← hc]; simp, hG1, hG2⟩

/-- Mass `5` with two blocks: a pair and a triple. -/
theorem pair_triple [DecidableEq α] {s : Multiset α} (x : MultisetPartition s)
    (hk : (nonunit x.blocks).card = 2) (hm : (nonunit x.blocks).sum.card = 5) :
    ∃ D T, D.card = 2 ∧ T.card = 3 ∧ nonunit x.blocks = {D, T} := by
  obtain ⟨E1, E2, hN⟩ := Multiset.card_eq_two.mp hk
  have hc1 := nonunit_two x E1 (by rw [hN]; simp)
  have hc2 := nonunit_two x E2 (by rw [hN]; simp)
  rw [hN] at hm; simp at hm
  rcases (show E1.card = 2 ∨ E1.card = 3 by omega) with h | h
  · exact ⟨E1, E2, h, by omega, hN⟩
  · exact ⟨E2, E1, by omega, h, by rw [hN, Multiset.pair_comm]⟩

/-- Below an element all of whose blocks equal the pair `E`, a rank-two element is `{E, E}`. -/
theorem rank_two_of_all_eq [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
    {E : Multiset α} (hE : E.card = 2) (hx : ∀ F ∈ nonunit x.blocks, F = E) (z : Set.Iic x)
    (hz : rk z.1 = 2) : nonunit z.1.blocks = {E, E} := by
  have hall : ∀ F ∈ nonunit z.1.blocks, F = E := by
    intro F hF
    obtain ⟨G, hG, hFG⟩ := block_le_of_le z.2 hF
    rw [hx G hG] at hFG
    exact eq_of_le_pair hFG (le_antisymm (by have := Multiset.card_le_card hFG; omega)
      (nonunit_two _ F hF)) hE
  have hs := sum_card_of_pairs (fun F hF => by rw [hall F hF]; exact hE)
  have hm := mass_eq z.1
  rw [hz] at hm
  have hc : (nonunit z.1.blocks).card = 2 := by omega
  rw [Multiset.eq_replicate.mpr ⟨hc, hall⟩]
  simp [Multiset.replicate_succ]

theorem pairs_le_three (t1 t2 t3 : α) :
    ({t2, t3} : Multiset α) ≤ {t1, t2, t3} ∧ ({t1, t3} : Multiset α) ≤ {t1, t2, t3} ∧
      ({t1, t2} : Multiset α) ≤ {t1, t2, t3} := by
  refine ⟨Multiset.le_cons_self _ _, ?_, ?_⟩
  · show t1 ::ₘ ({t3} : Multiset α) ≤ t1 ::ₘ t2 ::ₘ {t3}
    exact Multiset.cons_le_cons _ (Multiset.le_cons_self _ _)
  · show t1 ::ₘ ({t2} : Multiset α) ≤ t1 ::ₘ t2 ::ₘ {t3}
    exact Multiset.cons_le_cons _ (Multiset.singleton_le.mpr (by simp))

/-- **Partner of `(4)`** (Theorem 4.1): `x̄ = {w², w³}`. -/
theorem partner_four [DecidableEq α] [DecidableEq β] (u : β) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition (Multiset.replicate 4 u)) :
    ∃ g : α, nonunit x.blocks = {Multiset.replicate 2 g, Multiset.replicate 3 g} := by
  have hm := mass_of_iso (by simp) Φ
  rw [Multiset.card_replicate] at hm
  have h2 := two_mul_card_le (nonunit_two x)
  unfold IsMulti at hx
  rcases (show (nonunit x.blocks).card = 2 ∨ (nonunit x.blocks).card = 3 by omega) with hk | hk
  · obtain ⟨D, T, hD, hT, hN⟩ := pair_triple x hk (by omega)
    have hDm : D ∈ nonunit x.blocks := by rw [hN]; simp
    have hTm : T ∈ nonunit x.blocks := by rw [hN]; simp
    obtain ⟨t1, t2, t3, hT3⟩ := Multiset.card_eq_three.mp hT
    have hp : ∀ P : Multiset α, P.card = 2 → P ≤ T → P = D := fun P hP hPT =>
      pair_eq_of_replicate u 4 Φ hP hD hTm hDm hPT le_rfl
    obtain ⟨l1, l2, l3⟩ := pairs_le_three t1 t2 t3
    rw [← hT3] at l1 l2 l3
    have e1 := hp {t2, t3} (by simp) l1
    have e2 := hp {t1, t3} (by simp) l2
    have e3 := hp {t1, t2} (by simp) l3
    have f1 : t2 = t1 := pair_inj_right (e1.trans e2.symm)
    have f2 : t3 = t2 := pair_inj_left (e2.trans e3.symm)
    rw [f2, f1] at hT3
    rw [f1] at e3
    refine ⟨t1, ?_⟩
    rw [hN, ← e3, hT3]
    simp [Multiset.replicate_succ, Multiset.insert_eq_cons]
  · exfalso
    obtain ⟨E1, E2, E3, hN⟩ := Multiset.card_eq_three.mp hk
    have hb : ∀ F ∈ nonunit x.blocks, F.card = 2 := fun F hF => by
      have := card_le_of_mem_mass (nonunit_two x) hF
      have := nonunit_two x F hF
      omega
    have hE1m : E1 ∈ nonunit x.blocks := by rw [hN]; simp
    have hall : ∀ F ∈ nonunit x.blocks, F = E1 := fun F hF =>
      pair_eq_of_replicate u 4 Φ (hb F hF) (hb E1 hE1m) hF hE1m le_rfl le_rfl
    have hB1 : ({Multiset.replicate 3 u} : Multiset (Multiset β)).sum ≤ Multiset.replicate 4 u := by
      simp [Multiset.replicate_le_replicate]
    have hB2 : ({Multiset.replicate 2 u, Multiset.replicate 2 u} : Multiset (Multiset β)).sum ≤
        Multiset.replicate 4 u := by
      simp [← Multiset.replicate_add]
    obtain ⟨β1, hβ1⟩ := exists_elem (Multiset.replicate 4 u) _ (by simp) hB1
    obtain ⟨β2, hβ2⟩ := exists_elem (Multiset.replicate 4 u) _ (by simp) hB2
    have r1 : rk β1 = 2 := by rw [rk_of_nonunit β1 hβ1]; simp
    have r2 : rk β2 = 2 := by rw [rk_of_nonunit β2 hβ2]; simp
    have z1 := rank_two_of_all_eq (hb E1 hE1m) hall (Φ.symm β1) (by rw [rk_iso_symm]; exact r1)
    have z2 := rank_two_of_all_eq (hb E1 hE1m) hall (Φ.symm β2) (by rw [rk_iso_symm]; exact r2)
    have e := Φ.symm.injective (Subtype.ext (eq_of_nonunit_eq (z1.trans z2.symm)))
    rw [e, hβ2] at hβ1
    have := congrArg Multiset.card hβ1
    simp at this

end fourC

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section count211

variable {α β : Type*}

theorem getD_eq_getElem' {γ : Type*} {l : List γ} {d : γ} {n : ℕ} (h : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- **Counting along `↓x ≅ V_B`**: distinct encoded elements of `V_B` of rank `r` against a list
containing the non-unit blocks of every rank-`r` element below `x`. -/
theorem enc_count [DecidableEq α] [DecidableEq β] {k : ℕ} {f : Fin k → β}
    (hf : Function.Injective f) {B₀ : Multiset (Fin k)} {s : Multiset α} {x : MultisetPartition s}
    (Φ : Set.Iic x ≃o MultisetPartition (B₀.map f)) (r : ℕ)
    (Ms : List (Multiset (Multiset (Fin k))))
    (hok : ∀ M ∈ Ms, EncOK B₀ M ∧ M.sum.card - M.card = r) (hnd : Ms.Nodup)
    (L : List (Multiset (Multiset α)))
    (hL : ∀ z : Set.Iic x, rk z.1 = r → nonunit z.1.blocks ∈ L) : Ms.length ≤ L.length := by
  have hmem : ∀ c < Ms.length, Ms.getD c 0 ∈ Ms := fun c hc => by
    rw [getD_eq_getElem' hc]; exact List.getElem_mem hc
  refine pigeon_iso Φ.symm.toEquiv (fun p => rk p = r) (fun q => rk q.1 = r)
    (fun p hp => (rk_iso_symm Φ p).trans hp)
    Ms.length L.length (fun c => encElem f B₀ (Ms.getD c 0))
    (fun c hc => by
      have := hok _ (hmem c hc)
      rw [rk_encElem _ _ _ this.1]; exact this.2)
    (fun c hc d hd e => by
      have := encElem_inj hf (hok _ (hmem c hc)).1 (hok _ (hmem d hd)).1 e
      rw [getD_eq_getElem' hc, getD_eq_getElem' hd] at this
      exact (List.Nodup.getElem_inj_iff hnd).mp this)
    (fun q j => nonunit q.1.blocks = L.getD (j - 1) 0)
    (fun q hq => by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hL q hq)
      refine ⟨i + 1, by omega, by omega, ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [getD_eq_getElem' hi, he])
    (fun q q' j h1 h2 => Subtype.ext (eq_of_nonunit_eq (h1.trans h2.symm)))

/-- Rank-one elements below `{E₁, E₂, E₃}` (all pairs). -/
theorem rank_one_three_pairs [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
    {E1 E2 E3 : Multiset α} (hN : nonunit x.blocks = {E1, E2, E3})
    (hb : ∀ F ∈ nonunit x.blocks, F.card = 2) (z : Set.Iic x) (hz : rk z.1 = 1) :
    nonunit z.1.blocks ∈ [{E1}, {E2}, {E3}] := by
  obtain ⟨P, hP, hzP, F, hF, hPF⟩ := rank_one_iic z hz
  have := eq_of_le_pair hPF hP (hb F hF)
  rw [hN] at hF
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
  rw [hzP, this]
  rcases hF with rfl | rfl | rfl <;> simp

/-- Rank-two elements below `{D, T}` (a pair and a triple). -/
theorem rank_two_DT [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
    {D : Multiset α} {t1 t2 t3 : α} (hD : D.card = 2)
    (hN : nonunit x.blocks = {D, {t1, t2, t3}}) (z : Set.Iic x) (hz : rk z.1 = 2) :
    nonunit z.1.blocks ∈ [{{t1, t2, t3}}, {D, {t2, t3}}, {D, {t1, t3}}, {D, {t1, t2}}] := by
  have hp := (le_iff_pack z.1 x).mp z.2
  rw [hN] at hp
  obtain ⟨Z1, Z2, hZ, h1, h2⟩ := pack_two_inv hp
  have hall := nonunit_two z.1
  rw [hZ] at hall
  have hall1 : ∀ F ∈ Z1, 2 ≤ F.card := fun F hF => hall F (Multiset.mem_add.mpr (Or.inl hF))
  have hall2 : ∀ F ∈ Z2, 2 ≤ F.card := fun F hF => hall F (Multiset.mem_add.mpr (Or.inr hF))
  have c1 := Multiset.card_le_card h1
  have c2 := Multiset.card_le_card h2
  have hT : ({t1, t2, t3} : Multiset α).card = 3 := by simp
  have hr := rk_of_nonunit z.1 hZ
  rw [hz] at hr
  rcases small_blocks hall1 (by omega) with rfl | ⟨F1, rfl⟩ <;>
    rcases small_blocks hall2 (by omega) with rfl | ⟨F2, rfl⟩
  · simp at hr
  · simp at hr h2 hall2
    rw [hZ, zero_add, Multiset.eq_of_le_of_card_le h2 (by simp only [Multiset.card_cons, Multiset.card_singleton]; omega)]
    simp
  · simp at hr h1 hall1 c1; omega
  · simp at hr h1 h2 hall1 hall2
    have eD := eq_of_le_pair h1 (by omega) hD
    have hF2 : F2.card = 2 := by omega
    rw [hZ, eD]
    rcases pair_le_three h2 hF2 with rfl | rfl | rfl <;> simp [Multiset.singleton_add]

theorem inj3 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- **Theorem C, shape `(2,1,1)`.** -/
theorem noMulti_211 [DecidableEq α] [DecidableEq β] {a b c : β} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : NoMulti α (({0, 0, 1, 2} : Multiset (Fin 3)).map ![a, b, c]) := by
  intro s x hx Φ
  have hf := inj3 hab hac hbc
  have hm := mass_of_iso (by simp) Φ
  simp only [Multiset.card_map] at hm
  have h2 := two_mul_card_le (nonunit_two x)
  unfold IsMulti at hx
  have hc4 : ({0, 0, 1, 2} : Multiset (Fin 3)).card = 4 := rfl
  rw [hc4] at hm
  rcases (show (nonunit x.blocks).card = 2 ∨ (nonunit x.blocks).card = 3 by omega) with hk | hk
  · obtain ⟨D, T, hD, hT, hN⟩ := pair_triple x hk (by omega)
    obtain ⟨t1, t2, t3, rfl⟩ := Multiset.card_eq_three.mp hT
    have := enc_count hf Φ 2
      [{{0, 0, 1}}, {{0, 0, 2}}, {{0, 1, 2}}, {{0, 0}, {1, 2}}, {{0, 1}, {0, 2}}]
      (by decide) (by decide) _ (rank_two_DT hD hN)
    simp at this
  · obtain ⟨E1, E2, E3, hN⟩ := Multiset.card_eq_three.mp hk
    have hb : ∀ F ∈ nonunit x.blocks, F.card = 2 := fun F hF => by
      have := card_le_of_mem_mass (nonunit_two x) hF
      have := nonunit_two x F hF
      omega
    have := enc_count hf Φ 1 [{{0, 0}}, {{0, 1}}, {{0, 2}}, {{1, 2}}]
      (by decide) (by decide) _ (rank_one_three_pairs hN hb)
    simp at this

end count211

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section count22

variable {α β : Type*}

/-- A packing into pairs is a sub-multiset. -/
theorem pack_pairs_le {Z W : Multiset (Multiset α)} (hZ : ∀ E ∈ Z, 2 ≤ E.card)
    (hW : ∀ F ∈ W, F.card = 2) (h : Pack Z W) : Z ≤ W := by
  obtain ⟨c, hc, hrel⟩ := h
  have key : ∀ (c : Multiset (Multiset (Multiset α))) (W : Multiset (Multiset α)),
      Multiset.Rel (fun G E => G.sum ≤ E) c W → (∀ G ∈ c, ∀ E ∈ G, 2 ≤ E.card) →
      (∀ F ∈ W, F.card = 2) → c.sum ≤ W := by
    intro c W h
    induction h with
    | zero => intros; simp
    | @cons G F c W hGF _ ih =>
      intro hc hW
      rw [Multiset.sum_cons]
      have hG : ∀ E ∈ G, 2 ≤ E.card := hc G (Multiset.mem_cons_self _ _)
      have hF := hW F (Multiset.mem_cons_self _ _)
      have ih' := ih (fun G' hG' => hc G' (Multiset.mem_cons_of_mem hG'))
        (fun F' hF' => hW F' (Multiset.mem_cons_of_mem hF'))
      have hcard := Multiset.card_le_card hGF
      rcases small_blocks hG (by omega) with rfl | ⟨E, rfl⟩
      · simpa using ih'.trans (Multiset.le_cons_self _ _)
      · simp only [Multiset.sum_singleton] at hGF
        have hE := hG E (by simp)
        rw [eq_of_le_pair hGF (by have := Multiset.card_le_card hGF; omega) hF,
          Multiset.singleton_add]
        exact Multiset.cons_le_cons _ ih'
  rw [← hc]
  exact key c W hrel (fun G hG E hE => hZ E (by rw [← hc]; exact Multiset.mem_join.mpr ⟨G, hG, hE⟩))
    hW

/-- Rank-two elements below three pairs. -/
theorem rank_two_three_pairs [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
    {E1 E2 E3 : Multiset α} (hN : nonunit x.blocks = {E1, E2, E3})
    (hb : ∀ F ∈ nonunit x.blocks, F.card = 2) (z : Set.Iic x) (hz : rk z.1 = 2) :
    nonunit z.1.blocks ∈ [{E2, E3}, {E1, E3}, {E1, E2}] := by
  have hle := pack_pairs_le (nonunit_two z.1) hb ((le_iff_pack z.1 x).mp z.2)
  have hall : ∀ F ∈ nonunit z.1.blocks, F.card = 2 := fun F hF => hb F (Multiset.mem_of_le hle hF)
  have hs := sum_card_of_pairs hall
  have hm := mass_eq z.1
  rw [hz] at hm
  rw [hN] at hle
  rcases pair_le_three hle (by omega) with h | h | h <;> rw [h] <;> simp

/-- **Counting along `↓x ≅ V_B`, the other way.** -/
theorem iic_count [DecidableEq α] [DecidableEq β] {s : Multiset α} {x : MultisetPartition s}
    {B : Multiset β} (Φ : Set.Iic x ≃o MultisetPartition B) (r : ℕ)
    (Ns : List (Multiset (Multiset α)))
    (hex : ∀ N ∈ Ns, ∃ z : Set.Iic x, nonunit z.1.blocks = N ∧ rk z.1 = r) (hnd : Ns.Nodup)
    (L : List (Multiset (Multiset β)))
    (hL : ∀ p : MultisetPartition B, rk p = r → nonunit p.blocks ∈ L) : Ns.length ≤ L.length := by
  classical
  have hmem : ∀ c < Ns.length, Ns.getD c 0 ∈ Ns := fun c hc => by
    rw [getD_eq_getElem' hc]; exact List.getElem_mem hc
  choose g hg using hex
  let F : ℕ → Set.Iic x := fun c =>
    if h : c < Ns.length then g _ (hmem c h) else ⟨x, Set.mem_Iic.mpr le_rfl⟩
  have hF : ∀ c (h : c < Ns.length), F c = g _ (hmem c h) := fun c h => by simp [F, h]
  refine pigeon_iso Φ.toEquiv (fun q => rk q.1 = r) (fun p => rk p = r)
    (fun q hq => (rk_iso Φ q).trans hq) Ns.length L.length F
    (fun c hc => by rw [hF c hc]; exact (hg _ _).2)
    (fun c hc d hd e => by
      rw [hF c hc, hF d hd] at e
      have h1 := (hg _ (hmem c hc)).1
      have h2 := (hg _ (hmem d hd)).1
      rw [e, h2, getD_eq_getElem' hc, getD_eq_getElem' hd] at h1
      exact ((List.Nodup.getElem_inj_iff hnd).mp h1).symm)
    (fun p j => nonunit p.blocks = L.getD (j - 1) 0)
    (fun p hp => by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hL p hp)
      refine ⟨i + 1, by omega, by omega, ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [getD_eq_getElem' hi, he])
    (fun q q' j h1 h2 => eq_of_nonunit_eq (h1.trans h2.symm))

theorem mem_pair_iff {a b c : β} : c ∈ ({a, b} : Multiset β) ↔ c = a ∨ c = b := by simp

theorem aabb_eq {a b : β} : (({0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b]) = {a, a, b, b} := by
  simp

/-- The pairs dividing `a²b²`. -/
theorem pair_le_aabb [DecidableEq β] {a b : β} {P : Multiset β} (h : P ≤ {a, a, b, b})
    (hP : P.card = 2) : P = {a, a} ∨ P = {a, b} ∨ P = {b, b} := by
  obtain ⟨p1, p2, rfl⟩ := Multiset.card_eq_two.mp hP
  have h1 : p1 = a ∨ p1 = b := by
    have := Multiset.mem_of_le h (by simp : p1 ∈ ({p1, p2} : Multiset β)); simpa using this
  have h2 : p2 = a ∨ p2 = b := by
    have := Multiset.mem_of_le h (by simp : p2 ∈ ({p1, p2} : Multiset β)); simpa using this
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    first | (right; left; exact Multiset.pair_comm _ _) | simp

/-- The triples dividing `a²b²` have two distinct pairs. -/
theorem triple_le_aabb [DecidableEq β] {a b : β} {F : Multiset β} (h : F ≤ {a, a, b, b})
    (hF : F.card = 3) : F = {a, a, b} ∨ F = {a, b, b} := by
  have hc : (({a, a, b, b} : Multiset β) - F).card = 1 := by
    rw [Multiset.card_sub h]; simp; omega
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp hc
  have hT : ({a, a, b, b} : Multiset β) = F + {c} := by rw [← hc, add_tsub_cancel_of_le h]
  have hcm : c = a ∨ c = b := by
    have : c ∈ ({a, a, b, b} : Multiset β) := by rw [hT]; simp
    simpa using this
  have hF' : F = ({a, a, b, b} : Multiset β).erase c := by
    rw [hT, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
  rcases hcm with rfl | rfl
  · right; rw [hF']; simp
  · left; rw [hF']
    by_cases hab : c = a
    · subst hab; simp
    · simp only [Multiset.insert_eq_cons]
      rw [Multiset.erase_cons_tail _ (Ne.symm hab), Multiset.erase_cons_tail _ (Ne.symm hab),
        Multiset.erase_cons_head]

end count22

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section noMulti22

variable {α β : Type*}

theorem three_in_two {q1 q2 q3 X Y : α} (h1 : q1 = X ∨ q1 = Y) (h2 : q2 = X ∨ q2 = Y)
    (h3 : q3 = X ∨ q3 = Y) (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) : False := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    simp_all

theorem pairs3_ne {t1 t2 t3 : α} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    ({t2, t3} : Multiset α) ≠ {t1, t3} ∧ ({t2, t3} : Multiset α) ≠ {t1, t2} ∧
      ({t1, t3} : Multiset α) ≠ {t1, t2} := by
  refine ⟨fun e => h12 (pair_inj_right e).symm, fun e => ?_, fun e => h23 (pair_inj_left e).symm⟩
  rw [Multiset.pair_comm t1 t2] at e
  exact h13 (pair_inj_left e).symm

/-- A rank-two element of `V(a²b²)` has at most two different pairs below it. -/
theorem pairs_below_rank_two_aabb [DecidableEq β] {a b : β} {B : Multiset β}
    (hB : B = {a, a, b, b}) (Y : MultisetPartition B) (hY : rk Y = 2) :
    ∃ X1 X2 : Multiset β, ∀ Q : Multiset β, Q.card = 2 →
      (∃ G ∈ nonunit Y.blocks, Q ≤ G) → Q = X1 ∨ Q = X2 := by
  have hm := mass_eq Y
  rw [hY] at hm
  have h2 := two_mul_card_le (nonunit_two Y)
  subst hB
  have hs := nonunit_sum_le Y
  rcases (show (nonunit Y.blocks).card = 1 ∨ (nonunit Y.blocks).card = 2 by
    rcases Nat.lt_or_ge (nonunit Y.blocks).card 1 with hl | hl
    · have h0 : nonunit Y.blocks = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [h0] at hm; simp at hm
    · omega) with hk | hk
  · obtain ⟨F, hF⟩ := Multiset.card_eq_one.mp hk
    rw [hF] at hm hs; simp at hm hs
    rcases triple_le_aabb hs (by omega) with rfl | rfl
    · refine ⟨{a, b}, {a, a}, fun Q hQ ⟨G, hG, hQG⟩ => ?_⟩
      rw [hF, Multiset.mem_singleton] at hG; subst hG
      rcases pair_le_three hQG hQ with h | h | h <;> simp [h]
    · refine ⟨{b, b}, {a, b}, fun Q hQ ⟨G, hG, hQG⟩ => ?_⟩
      rw [hF, Multiset.mem_singleton] at hG; subst hG
      rcases pair_le_three hQG hQ with h | h | h <;> simp [h]
  · obtain ⟨F1, F2, hF⟩ := Multiset.card_eq_two.mp hk
    have c1 := nonunit_two Y F1 (by rw [hF]; simp)
    have c2 := nonunit_two Y F2 (by rw [hF]; simp)
    rw [hF] at hm; simp at hm
    refine ⟨F1, F2, fun Q hQ ⟨G, hG, hQG⟩ => ?_⟩
    rw [hF] at hG
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hG
    rcases hG with rfl | rfl
    · left; exact eq_of_le_pair hQG hQ (by omega)
    · right; exact eq_of_le_pair hQG hQ (by omega)

/-- **Theorem C, shape `(2,2)`.** -/
theorem noMulti_22 [DecidableEq α] [DecidableEq β] {a b : β} (hab : a ≠ b) :
    NoMulti α (({0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b]) := by
  intro s x hx Φ
  have hf : Function.Injective ![a, b] := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hm := mass_of_iso (by simp) Φ
  simp only [Multiset.card_map] at hm
  have h2 := two_mul_card_le (nonunit_two x)
  unfold IsMulti at hx
  have hc4 : ({0, 0, 1, 1} : Multiset (Fin 2)).card = 4 := rfl
  rw [hc4] at hm
  have Ms2 : ∀ L : List (Multiset (Multiset α)),
      (∀ z : Set.Iic x, rk z.1 = 2 → nonunit z.1.blocks ∈ L) → 4 ≤ L.length := fun L hL =>
    enc_count hf Φ 2 [{{0, 0, 1}}, {{0, 1, 1}}, {{0, 0}, {1, 1}}, {{0, 1}, {0, 1}}]
      (by decide) (by decide) L hL
  rcases (show (nonunit x.blocks).card = 2 ∨ (nonunit x.blocks).card = 3 by omega) with hk | hk
  · obtain ⟨D, T, hD, hT, hN⟩ := pair_triple x hk (by omega)
    obtain ⟨t1, t2, t3, rfl⟩ := Multiset.card_eq_three.mp hT
    have hDT := rank_two_DT hD hN
    -- a repeated colour in `T`: at most three rank-two elements
    by_cases h12 : t1 = t2
    · subst h12
      have := Ms2 [{{t1, t1, t3}}, {D, {t1, t3}}, {D, {t1, t1}}] (fun z hz => by
        have := hDT z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto)
      simp at this
    by_cases h13 : t1 = t3
    · subst h13
      have := Ms2 [{{t1, t2, t1}}, {D, {t2, t1}}, {D, {t1, t1}}] (fun z hz => by
        have := hDT z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rw [Multiset.pair_comm t1 t2] at this; tauto)
      simp at this
    by_cases h23 : t2 = t3
    · subst h23
      have := Ms2 [{{t1, t2, t2}}, {D, {t2, t2}}, {D, {t1, t2}}] (fun z hz => by
        have := hDT z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto)
      simp at this
    obtain ⟨n1, n2, n3⟩ := pairs3_ne h12 h13 h23
    obtain ⟨l1, l2, l3⟩ := pairs_le_three t1 t2 t3
    have hTm : ({t1, t2, t3} : Multiset α) ∈ nonunit x.blocks := by rw [hN]; simp
    have hDm : D ∈ nonunit x.blocks := by rw [hN]; simp
    have hB : (({0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b]) = {a, a, b, b} := aabb_eq
    -- the rank-one elements of `V(a²b²)`
    have hL1 : ∀ p : MultisetPartition (({0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b]),
        rk p = 1 → nonunit p.blocks ∈ [{{a, a}}, {{a, b}}, {{b, b}}] := by
      intro p hp
      obtain ⟨P, hP, hPB, hpP⟩ := rank_one_le p hp
      rw [hB] at hPB
      rw [hpP]
      rcases pair_le_aabb hPB hP with rfl | rfl | rfl <;> simp
    have hz1 : ∀ P, P.card = 2 → P ≤ ({t1, t2, t3} : Multiset α) →
        ∃ z : Set.Iic x, nonunit z.1.blocks = {P} ∧ rk z.1 = 1 := fun P hP hPT =>
      exists_pair_le x hP hTm hPT
    by_cases hD1 : D = {t2, t3}
    rotate_left
    by_cases hD2 : D = {t1, t3}
    rotate_left
    by_cases hD3 : D = {t1, t2}
    rotate_left
    · -- four atoms
      have := iic_count Φ 1 [{D}, {{t2, t3}}, {{t1, t3}}, {{t1, t2}}]
        (by
          intro N hNm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hNm
          rcases hNm with rfl | rfl | rfl | rfl
          · exact exists_pair_le x hD hDm le_rfl
          · exact hz1 _ (by simp) l1
          · exact hz1 _ (by simp) l2
          · exact hz1 _ (by simp) l3)
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            Multiset.singleton_inj, List.nodup_nil, and_true]
          exact ⟨⟨hD1, hD2, hD3⟩, ⟨n1, n2⟩, n3, not_false⟩)
        _ hL1
      simp at this
    all_goals
      -- `D` divides `T`: the element `⟨T⟩` has three atoms below it
      obtain ⟨zT, hzT, hleT⟩ := exists_elem_le x {{t1, t2, t3}} (by simp)
        (pack_single_of_le hTm le_rfl)
      have hrT : rk zT = 2 := by rw [rk_of_nonunit zT hzT]; simp
      obtain ⟨X1, X2, hX⟩ := pairs_below_rank_two_aabb hB (Φ ⟨zT, hleT⟩)
        (by rw [rk_iso]; exact hrT)
      have hq : ∀ P : Multiset α, P.card = 2 → P ≤ ({t1, t2, t3} : Multiset α) →
          ∃ z : Set.Iic x, nonunit z.1.blocks = {P} ∧
            ∃ Q, nonunit (Φ z).blocks = {Q} ∧ (Q = X1 ∨ Q = X2) := by
        intro P hP hPT
        obtain ⟨z', hz', hle'⟩ := exists_elem_le zT {P} (by simp; omega)
          (by rw [hzT]; exact pack_single_of_le (Multiset.mem_singleton_self _) hPT)
        refine ⟨⟨z', hle'.trans hleT⟩, hz', ?_⟩
        have hr : rk (Φ ⟨z', hle'.trans hleT⟩) = 1 := by
          rw [rk_iso, rk_of_nonunit z' hz']; simp; omega
        obtain ⟨Q, hQ, -, hzQ⟩ := rank_one_le _ hr
        have hmono : Φ ⟨z', hle'.trans hleT⟩ ≤ Φ ⟨zT, hleT⟩ := Φ.monotone hle'
        obtain ⟨G, hG, hQG⟩ := block_le_of_le hmono (show Q ∈ nonunit _ by rw [hzQ]; simp)
        exact ⟨Q, hzQ, hX Q hQ ⟨G, hG, hQG⟩⟩
      obtain ⟨z1, e1, Q1, f1, g1⟩ := hq _ (by simp) l1
      obtain ⟨z2, e2, Q2, f2, g2⟩ := hq _ (by simp) l2
      obtain ⟨z3, e3, Q3, f3, g3⟩ := hq _ (by simp) l3
      have hne : ∀ (z z' : Set.Iic x) (P P' : Multiset α) (Q Q' : Multiset β), nonunit z.1.blocks = {P} →
          nonunit z'.1.blocks = {P'} → nonunit (Φ z).blocks = {Q} → nonunit (Φ z').blocks = {Q'} →
          P ≠ P' → Q ≠ Q' := by
        intro z z' P P' Q Q' h1 h2 h3 h4 hPP e
        apply hPP
        have := iso_nonunit_inj Φ z z' (by rw [h3, h4, e])
        rw [h1, h2] at this
        exact Multiset.singleton_inj.mp this
      exact three_in_two g1 g2 g3 (hne _ _ _ _ _ _ e1 e2 f1 f2 n1) (hne _ _ _ _ _ _ e1 e3 f1 f3 n2)
        (hne _ _ _ _ _ _ e2 e3 f2 f3 n3)
  · obtain ⟨E1, E2, E3, hN⟩ := Multiset.card_eq_three.mp hk
    have hb : ∀ F ∈ nonunit x.blocks, F.card = 2 := fun F hF => by
      have := card_le_of_mem_mass (nonunit_two x) hF
      have := nonunit_two x F hF
      omega
    have := Ms2 _ (rank_two_three_pairs hN hb)
    simp at this

end noMulti22

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section coatoms

variable {α β : Type*}

/-- A sub-multiset of an image is an image. -/
theorem exists_le_map {k : Type*} (f : k → β) [DecidableEq β] :
    ∀ (G₀ : Multiset k) (P : Multiset β), P ≤ G₀.map f → ∃ P₀ ≤ G₀, P = P₀.map f := by
  intro G₀
  induction G₀ using Multiset.induction_on with
  | empty => intro P h; exact ⟨0, le_rfl, by simpa using h⟩
  | cons a G ih =>
    intro P h
    rw [Multiset.map_cons] at h
    by_cases ha : f a ∈ P
    · obtain ⟨P₀, h1, h2⟩ := ih (P.erase (f a)) (by
        have := Multiset.erase_le_erase (f a) h
        rwa [Multiset.erase_cons_head] at this)
      refine ⟨a ::ₘ P₀, Multiset.cons_le_cons a h1, ?_⟩
      rw [Multiset.map_cons, ← h2, Multiset.cons_erase ha]
    · obtain ⟨P₀, h1, h2⟩ := ih P (by
        exact (Multiset.le_cons_of_notMem ha).mp h)
      exact ⟨P₀, h1.trans (Multiset.le_cons_self _ _), h2⟩

theorem split_map {k : Type*} [DecidableEq k] [DecidableEq β] {f : k → β} {G₀ : Multiset k}
    {P Q : Multiset β} (h : P + Q = G₀.map f) :
    ∃ P₀ ≤ G₀, P = P₀.map f ∧ Q = (G₀ - P₀).map f := by
  obtain ⟨P₀, h1, rfl⟩ := exists_le_map f G₀ P (h ▸ Multiset.le_add_right _ _)
  refine ⟨P₀, h1, rfl, ?_⟩
  have e : G₀ = P₀ + (G₀ - P₀) := (add_tsub_cancel_of_le h1).symm
  rw [e, Multiset.map_add] at h
  have := add_left_cancel h
  rw [this]

/-- Elements one rank below `x` are lower covers. -/
theorem covBy_of_rk [DecidableEq α] {s : Multiset α} {x z : MultisetPartition s} (h : z ≤ x)
    (hx : 1 ≤ rk x) (hz : rk z = rk x - 1) : z ⋖ x := by
  rw [covBy_iff_card]
  refine ⟨h, ?_⟩
  have h1 := card_le_of_le h
  have h2 := card_blocks_le z
  have h3 := card_blocks_le x
  unfold rk at hx hz
  omega

/-- **Lower covers of `⟨D, G⟩`.** -/
theorem coatom_two [DecidableEq α] {s : Multiset α} {x z : MultisetPartition s} {D G : Multiset α}
    {R : Multiset (Multiset α)} (hx : x.blocks = D ::ₘ G ::ₘ R) (hD : D.card = 2)
    (hG : 3 ≤ G.card) (hR : ∀ C ∈ R, C.card = 1) (hz : z ⋖ x) :
    nonunit z.blocks = {G} ∨ ∃ P Q, P ≠ 0 ∧ Q ≠ 0 ∧ P + Q = G ∧
      nonunit z.blocks = D ::ₘ nonunit {P, Q} := by
  obtain ⟨P, Q, R', hP, hQ, hzb, hxb⟩ := (covBy_iff_split z x).mp hz
  have hP1 : 1 ≤ P.card := Multiset.card_pos.mpr hP
  have hQ1 : 1 ≤ Q.card := Multiset.card_pos.mpr hQ
  have hmem : P + Q ∈ x.blocks := by rw [hxb]; exact Multiset.mem_cons_self _ _
  have hR' : R' = x.blocks.erase (P + Q) := by rw [hxb, Multiset.erase_cons_head]
  have hnuR : nonunit R = 0 := by
    unfold nonunit
    rw [Multiset.filter_eq_nil]
    intro C hC; have := hR C hC; omega
  rw [hx] at hmem hR'
  simp only [Multiset.mem_cons] at hmem
  rcases hmem with e | e | e
  · left
    have hP' : P.card = 1 := by have := congrArg Multiset.card e; simp at this; omega
    have hQ' : Q.card = 1 := by have := congrArg Multiset.card e; simp at this; omega
    rw [hR', e, Multiset.erase_cons_head] at hzb
    rw [hzb, nonunit_cons, nonunit_cons, nonunit_cons, if_neg (by omega), if_neg (by omega),
      if_pos (by omega), hnuR]
    rfl
  · right
    have hne : D ≠ G := fun h => by rw [h] at hD; omega
    refine ⟨P, Q, hP, hQ, e, ?_⟩
    rw [hR', e, Multiset.erase_cons_tail _ hne, Multiset.erase_cons_head] at hzb
    rw [hzb, nonunit_cons, nonunit_cons, nonunit_cons, if_pos (by omega : 2 ≤ D.card), hnuR]
    simp only [nonunit, Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    split_ifs <;> simp only [← Multiset.singleton_add, add_zero, zero_add, nonunit] <;> abel
  · have := hR _ e
    simp at this; omega

/-- **Counting lower covers of `⟨D, G₀.map g⟩`.** -/
theorem coatoms_mem [DecidableEq α] {k : ℕ} {g : Fin k → α} {s : Multiset α}
    {x : MultisetPartition s} {D : Multiset α} {G₀ : Multiset (Fin k)}
    {R : Multiset (Multiset α)} (hx : x.blocks = D ::ₘ G₀.map g ::ₘ R) (hD : D.card = 2)
    (hG : 3 ≤ G₀.card) (hR : ∀ C ∈ R, C.card = 1) (Half : List (Multiset (Fin k)))
    (hHalf : ∀ P₀ ∈ G₀.powerset, P₀ ≠ 0 → P₀ ≠ G₀ → P₀ ∈ Half ∨ G₀ - P₀ ∈ Half)
    (z : Set.Iic x) (h1 : 1 ≤ rk x) (hz : rk z.1 = rk x - 1) :
    nonunit z.1.blocks ∈ ({G₀.map g} : Multiset (Multiset α)) ::
      Half.map (fun P₀ => D ::ₘ nonunit {P₀.map g, (G₀ - P₀).map g}) := by
  rcases coatom_two hx hD (by simpa using hG) hR (covBy_of_rk z.2 h1 hz) with h | ⟨P, Q, hP, hQ, e, h⟩
  · rw [h]; exact List.mem_cons_self
  · obtain ⟨P₀, hle, rfl, rfl⟩ := split_map e
    have hP0 : P₀ ≠ 0 := fun h0 => hP (by rw [h0]; rfl)
    have hQ0 : P₀ ≠ G₀ := fun h0 => hQ (by rw [h0, tsub_self]; rfl)
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ?_)
    rcases hHalf P₀ (Multiset.mem_powerset.mpr hle) hP0 hQ0 with hm | hm
    · exact ⟨P₀, hm, h.symm⟩
    · refine ⟨G₀ - P₀, hm, ?_⟩
      rw [h, tsub_tsub_cancel_of_le hle, Multiset.pair_comm]

/-- Decomposition of a multiset by its colours. -/
theorem eq_sum_dedup [DecidableEq β] (G : Multiset β) :
    G = (G.dedup.map fun a => Multiset.replicate (G.count a) a).sum := by
  have := Multiset.toFinset_sum_count_nsmul_eq G
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val] at this
  simp only [Multiset.nsmul_singleton] at this
  exact this.symm

theorem shape_three [DecidableEq β] {G : Multiset β} (h : (shape G).card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ shape G = {G.count a, G.count b, G.count c} ∧
      G = Multiset.replicate (G.count a) a + Multiset.replicate (G.count b) b +
        Multiset.replicate (G.count c) c := by
  unfold shape at h ⊢
  rw [Multiset.card_map] at h
  obtain ⟨a, b, c, hd⟩ := Multiset.card_eq_three.mp h
  have hnd := Multiset.nodup_dedup G
  rw [hd] at hnd
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
    Multiset.mem_singleton, not_or] at hnd
  refine ⟨a, b, c, hnd.1.1, hnd.1.2, hnd.2.1, by rw [hd]; simp, ?_⟩
  conv_lhs => rw [eq_sum_dedup G, hd]
  simp [add_assoc]

theorem shape_two [DecidableEq β] {G : Multiset β} (h : (shape G).card = 2) :
    ∃ a b, a ≠ b ∧ shape G = {G.count a, G.count b} ∧
      G = Multiset.replicate (G.count a) a + Multiset.replicate (G.count b) b := by
  unfold shape at h ⊢
  rw [Multiset.card_map] at h
  obtain ⟨a, b, hd⟩ := Multiset.card_eq_two.mp h
  have hnd := Multiset.nodup_dedup G
  rw [hd] at hnd
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hnd
  refine ⟨a, b, hnd.1, by rw [hd]; simp, ?_⟩
  conv_lhs => rw [eq_sum_dedup G, hd]
  simp

theorem shape_map_inj [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (B : Multiset α) : shape (B.map f) = shape B := by
  unfold shape
  rw [dedup_map_of_injOn f B (fun _ _ _ _ h => hf h), Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a _
  simp [Multiset.count_map_eq_count' f B hf]

end coatoms

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section typeA

variable {α β : Type*}

/-- **Type (A) at one colour, excluded by counting coatoms.** If `V(B/q)` has no multi partner,
`x̄ = {D, G}` with `G` of the shape of `B/q` (Lemma 4.2); the coatoms of `↓x` are `⟨G⟩` and the
splittings of `G`, fewer than the coatoms of `V_B`. -/
theorem noMulti_typeA [DecidableEq α] [DecidableEq β] {k k' : ℕ} {f : Fin k → β}
    (hf : Function.Injective f) (B₀ : Multiset (Fin k)) (q₀ : Fin k) (hq : q₀ ∈ B₀)
    (h4 : 4 ≤ B₀.card) (hnm : NoMulti α ((B₀.erase q₀).map f)) (G₀ : Multiset (Fin k'))
    (hG3 : 3 ≤ G₀.card)
    (hG : ∀ G : Multiset α, shape G = shape (B₀.erase q₀) → ∃ g : Fin k' → α, G = G₀.map g)
    (Half : List (Multiset (Fin k')))
    (hHalf : ∀ P₀ ∈ G₀.powerset, P₀ ≠ 0 → P₀ ≠ G₀ → P₀ ∈ Half ∨ G₀ - P₀ ∈ Half)
    (Ms : List (Multiset (Multiset (Fin k))))
    (hok : ∀ M ∈ Ms, EncOK B₀ M ∧ M.sum.card - M.card = B₀.card - 2) (hnd : Ms.Nodup)
    (hlen : Half.length + 1 < Ms.length) : NoMulti α (B₀.map f) := by
  intro s x hx Φ
  have hq' : f q₀ ∈ B₀.map f := Multiset.mem_map_of_mem f hq
  have herase : (B₀.map f).erase (f q₀) = (B₀.erase q₀).map f :=
    (Multiset.map_erase f hf q₀ B₀).symm
  have hc1 := Multiset.card_erase_add_one hq
  obtain ⟨D, G, R, hD, -, hR, hxb, -, -, -, ⟨e⟩⟩ :=
    coatom_image hq' (by rw [Multiset.card_map]; omega) x hx Φ.symm (by rw [herase]; exact hnm)
  have hsh := shape_eq_of_iso ((B₀.map f).erase (f q₀)) G
    (by rw [herase, Multiset.card_map]; omega) e
  rw [herase, shape_map_inj hf] at hsh
  obtain ⟨g, rfl⟩ := hG G hsh.symm
  have hrk := rk_top_of_iso (by
    intro h0; have := congrArg Multiset.card h0
    rw [Multiset.card_map, Multiset.card_zero] at this; omega) Φ
  rw [Multiset.card_map] at hrk
  have := enc_count hf Φ (B₀.card - 2) Ms hok hnd _ (fun z hz =>
    coatoms_mem hxb hD hG3 hR Half hHalf z (by omega) (by omega))
  simp only [List.length_cons, List.length_map] at this
  omega

theorem rep_eq_211 {a b c : α} :
    Multiset.replicate 2 a + Multiset.replicate 1 b + Multiset.replicate 1 c =
      ({0, 0, 1, 2} : Multiset (Fin 3)).map ![a, b, c] := by
  simp [Multiset.replicate_succ]

/-- Shape `(2,1,1)` written out. -/
theorem explicit_211 [DecidableEq α] {G : Multiset α}
    (h : shape G = shape ({0, 0, 1, 2} : Multiset (Fin 3))) :
    ∃ g : Fin 3 → α, G = ({0, 0, 1, 2} : Multiset (Fin 3)).map g := by
  have h0 : shape ({0, 0, 1, 2} : Multiset (Fin 3)) = {2, 1, 1} := by decide
  rw [h0] at h
  obtain ⟨a, b, c, -, -, -, hs, hG⟩ := shape_three (by rw [h]; rfl)
  rw [h] at hs
  have m1 : G.count a ∈ ({2, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  have m2 : G.count b ∈ ({2, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  have m3 : G.count c ∈ ({2, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at m1 m2 m3
  rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> rcases m3 with h3 | h3 <;>
    rw [h1, h2, h3] at hs hG <;> first
      | exact absurd hs (by decide)
      | (refine ⟨![a, b, c], ?_⟩; rw [hG, ← rep_eq_211]; done)
      | (refine ⟨![b, a, c], ?_⟩; rw [hG, ← rep_eq_211]; abel; done)
      | (refine ⟨![c, a, b], ?_⟩; rw [hG, ← rep_eq_211]; abel; done)

/-- **Theorem C, shape `(3,1,1)`.** -/
theorem noMulti_311 [DecidableEq α] [DecidableEq β] {a b c : β} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : NoMulti α (({0, 0, 0, 1, 2} : Multiset (Fin 3)).map ![a, b, c]) := by
  refine noMulti_typeA (inj3 hab hac hbc) _ 0 (by decide) (by decide) ?_ ({0, 0, 1, 2} : Multiset (Fin 3))
    (by decide) (fun G hG => explicit_211 (by rw [hG]; decide)) [{2}, {1}, {1, 2}, {0}, {0, 2}]
    (by decide)
    [{{0, 0, 0, 1}}, {{0, 0, 0, 2}}, {{0, 0, 0}, {1, 2}}, {{0, 0, 1, 2}}, {{0, 0, 1}, {0, 2}},
      {{0, 0, 2}, {0, 1}}, {{0, 0}, {0, 1, 2}}] (by decide) (by decide) (by decide)
  have : (({0, 0, 0, 1, 2} : Multiset (Fin 3)).erase 0) = {0, 0, 1, 2} := by decide
  rw [this]
  exact noMulti_211 hab hac hbc

end typeA

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section s411

variable {α β : Type*}

theorem rep_eq_311 {a b c : α} :
    Multiset.replicate 3 a + Multiset.replicate 1 b + Multiset.replicate 1 c =
      ({0, 0, 0, 1, 2} : Multiset (Fin 3)).map ![a, b, c] := by
  simp [Multiset.replicate_succ]

/-- Shape `(3,1,1)` written out. -/
theorem explicit_311 [DecidableEq α] {G : Multiset α}
    (h : shape G = shape ({0, 0, 0, 1, 2} : Multiset (Fin 3))) :
    ∃ g : Fin 3 → α, G = ({0, 0, 0, 1, 2} : Multiset (Fin 3)).map g := by
  have h0 : shape ({0, 0, 0, 1, 2} : Multiset (Fin 3)) = {3, 1, 1} := by decide
  rw [h0] at h
  obtain ⟨a, b, c, -, -, -, hs, hG⟩ := shape_three (by rw [h]; rfl)
  rw [h] at hs
  have m1 : G.count a ∈ ({3, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  have m2 : G.count b ∈ ({3, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  have m3 : G.count c ∈ ({3, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at m1 m2 m3
  rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> rcases m3 with h3 | h3 <;>
    rw [h1, h2, h3] at hs hG <;> first
      | exact absurd hs (by decide)
      | (refine ⟨![a, b, c], ?_⟩; rw [hG, ← rep_eq_311]; done)
      | (refine ⟨![b, a, c], ?_⟩; rw [hG, ← rep_eq_311]; abel; done)
      | (refine ⟨![c, a, b], ?_⟩; rw [hG, ← rep_eq_311]; abel; done)

/-- **Theorem C, shape `(4,1,1)`.** -/
theorem noMulti_411 [DecidableEq α] [DecidableEq β] {a b c : β} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : NoMulti α (({0, 0, 0, 0, 1, 2} : Multiset (Fin 3)).map ![a, b, c]) := by
  refine noMulti_typeA (inj3 hab hac hbc) _ 0 (by decide) (by decide) ?_
    ({0, 0, 0, 1, 2} : Multiset (Fin 3)) (by decide)
    (fun G hG => explicit_311 (by rw [hG]; decide))
    [{2}, {1}, {1, 2}, {0}, {0, 2}, {0, 1}, {0, 1, 2}] (by decide)
    [{{0, 0, 0, 0, 1}}, {{0, 0, 0, 0, 2}}, {{0, 0, 0, 0}, {1, 2}}, {{0, 0, 0, 1, 2}},
      {{0, 0, 0, 1}, {0, 2}}, {{0, 0, 0, 2}, {0, 1}}, {{0, 0, 0}, {0, 1, 2}},
      {{0, 0}, {0, 0, 1, 2}}, {{0, 0, 1}, {0, 0, 2}}] (by decide) (by decide) (by decide)
  have : (({0, 0, 0, 0, 1, 2} : Multiset (Fin 3)).erase 0) = {0, 0, 0, 1, 2} := by decide
  rw [this]
  exact noMulti_311 hab hac hbc

end s411

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section five

variable {α β : Type*}

theorem pack_cons {N N1 W : Multiset (Multiset α)} {F : Multiset α} (h : Pack N W)
    (h1 : N1.sum ≤ F) : Pack (N1 + N) (F ::ₘ W) := by
  obtain ⟨c, hc, hr⟩ := h
  exact ⟨N1 ::ₘ c, by rw [Multiset.sum_cons, hc], Multiset.Rel.cons h1 hr⟩

/-- One merge step, read on the non-unit blocks. -/
theorem merge_cases [DecidableEq α] {s : Multiset α} {y x : MultisetPartition s} (h : y ⋖ x) :
    ∃ nR : Multiset (Multiset α),
      (∃ P Q, 2 ≤ P.card ∧ 2 ≤ Q.card ∧ nonunit y.blocks = P ::ₘ Q ::ₘ nR ∧
        nonunit x.blocks = (P + Q) ::ₘ nR) ∨
      (∃ P c, 2 ≤ P.card ∧ nonunit y.blocks = P ::ₘ nR ∧ nonunit x.blocks = (c ::ₘ P) ::ₘ nR) ∨
      (∃ c d, nonunit y.blocks = nR ∧ nonunit x.blocks = ({c, d} : Multiset α) ::ₘ nR) := by
  obtain ⟨P, Q, R, hP, hQ, hyb, hxb⟩ := (covBy_iff_split y x).mp h
  have hP1 : 1 ≤ P.card := Multiset.card_pos.mpr hP
  have hQ1 : 1 ≤ Q.card := Multiset.card_pos.mpr hQ
  refine ⟨nonunit R, ?_⟩
  have hPQ : 2 ≤ (P + Q).card := by rw [Multiset.card_add]; omega
  rw [hyb, nonunit_cons, nonunit_cons, hxb, nonunit_cons, if_pos hPQ]
  by_cases hP2 : 2 ≤ P.card <;> by_cases hQ2 : 2 ≤ Q.card
  · rw [if_pos hP2, if_pos hQ2]; exact Or.inl ⟨P, Q, hP2, hQ2, rfl, rfl⟩
  · rw [if_pos hP2, if_neg hQ2]
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (by omega : Q.card = 1)
    exact Or.inr (Or.inl ⟨P, c, hP2, rfl, by rw [add_comm, Multiset.singleton_add]⟩)
  · rw [if_neg hP2, if_pos hQ2]
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (by omega : P.card = 1)
    exact Or.inr (Or.inl ⟨Q, c, hQ2, rfl, by rw [Multiset.singleton_add]⟩)
  · rw [if_neg hP2, if_neg hQ2]
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (by omega : P.card = 1)
    obtain ⟨d, rfl⟩ := Multiset.card_eq_one.mp (by omega : Q.card = 1)
    exact Or.inr (Or.inr ⟨c, d, rfl, by rw [Multiset.singleton_add]; rfl⟩)

theorem pack_one' {N1 : Multiset (Multiset α)} {F1 : Multiset α} (h : N1.sum ≤ F1) :
    Pack N1 {F1} := pack_one 0 h

theorem pack_pair' {A B F1 F2 : Multiset α} (h1 : A ≤ F1) (h2 : B ≤ F2) :
    Pack {A, B} {F1, F2} := by
  have := pack_two (N1 := {A}) (N2 := {B}) (F1 := F1) (F2 := F2) 0
    (by rw [Multiset.sum_singleton]; exact h1) (by rw [Multiset.sum_singleton]; exact h2)
  rw [Multiset.singleton_add] at this
  exact this

theorem pack_triple' {A B C F1 F2 F3 : Multiset α} (h1 : A ≤ F1) (h2 : B ≤ F2) (h3 : C ≤ F3) :
    Pack {A, B, C} {F1, F2, F3} := by
  have := pack_cons (N1 := {A}) (F := F1) (pack_pair' h2 h3) (by rw [Multiset.sum_singleton]; exact h1)
  rw [Multiset.singleton_add] at this
  exact this

theorem sum_pair_rep {u : α} {m n : ℕ} :
    ({Multiset.replicate m u, Multiset.replicate n u} : Multiset (Multiset α)).sum =
      Multiset.replicate (m + n) u := by
  rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Multiset.replicate_add]

theorem rep_le {u : α} {m n : ℕ} (h : m ≤ n) : Multiset.replicate m u ≤ Multiset.replicate n u :=
  (Multiset.replicate_le_replicate u).mpr h

theorem pair_cg_le {c g : α} : ({c, g} : Multiset α) ≤ c ::ₘ Multiset.replicate 2 g :=
  Multiset.cons_le_cons c (Multiset.singleton_le.mpr (by simp))

theorem gg_le {g : α} {n : ℕ} (h : 2 ≤ n) : ({g, g} : Multiset α) ≤ Multiset.replicate n g :=
  (Multiset.replicate_le_replicate g).mpr h

theorem eq_of_pair_gg {c g : α} (h : ({c, g} : Multiset α) = {g, g}) : c = g := by
  rw [Multiset.pair_comm] at h; exact pair_inj_left h

theorem eq_of_pair_gg' {c d g : α} (h : ({c, d} : Multiset α) = {g, g}) : c = g ∧ d = g := by
  have hc : c ∈ ({g, g} : Multiset α) := by rw [← h]; simp
  have hc' : c = g := by simpa using hc
  subst hc'
  exact ⟨rfl, (pair_inj_left h)⟩

theorem cons_replicate {g : α} {n : ℕ} : g ::ₘ Multiset.replicate n g = Multiset.replicate (n + 1) g :=
  (Multiset.replicate_succ g n).symm

/-- The rank-three elements of `V(u⁵)`. -/
theorem rank_three_V5 [DecidableEq β] (u : β) (p : MultisetPartition (Multiset.replicate 5 u))
    (hp : rk p = 3) : nonunit p.blocks = {Multiset.replicate 4 u} ∨
      nonunit p.blocks = {Multiset.replicate 2 u, Multiset.replicate 3 u} := by
  have hB0 : Multiset.replicate 5 u ≠ 0 := by simp
  have hcov : p ⋖ oneBlock _ hB0 := covBy_of_rk (le_oneBlock hB0 p)
    (by rw [rk_oneBlock]; simp) (by rw [rk_oneBlock, hp]; simp)
  obtain ⟨k, hk1, hk2, hpb⟩ := coatom_replicate u hB0 p hcov
  rw [hpb]
  have hk : k ≤ 2 := by omega
  interval_cases k
  · left; simp [nonunit_cons, nonunit]
  · right; simp [nonunit_cons, nonunit]

/-- **Theorem C, shape `(5)`.** -/
theorem noMulti_5 [DecidableEq α] [DecidableEq β] (u : β) :
    NoMulti α (Multiset.replicate 5 u) := by
  intro s x hx Φ
  have hB0 : Multiset.replicate 5 u ≠ 0 := by simp
  have hrx : rk x = 4 := by have := rk_top_of_iso hB0 Φ; simpa using this
  have hV : ∀ N : Multiset (Multiset β), (∀ E ∈ N, 2 ≤ E.card) →
      Pack N {Multiset.replicate 5 u} →
      ∃ p : MultisetPartition (Multiset.replicate 5 u), nonunit p.blocks = N := by
    intro N hN hp
    obtain ⟨p, hp1, -⟩ := exists_elem_le (oneBlock _ hB0) N hN
      (by rw [nonunit_oneBlock hB0 (by simp)]; exact hp)
    exact ⟨p, hp1⟩
  obtain ⟨p4, hp4⟩ := hV {Multiset.replicate 4 u} (by simp)
    (pack_single_of_le (Multiset.mem_singleton_self _) (rep_le (by omega)))
  obtain ⟨p23, hp23⟩ := hV {Multiset.replicate 2 u, Multiset.replicate 3 u} (by simp)
    (pack_one' (by rw [sum_pair_rep]))
  have hne : p4 ≠ p23 := fun h => by
    have := congrArg Multiset.card (hp4.symm.trans ((congrArg (fun z => nonunit z.blocks) h).trans hp23))
    simp at this
  -- rank-three elements of `↓x` are sent to `p4` or `p23`
  have hpre : ∀ z : Set.Iic x, rk z.1 = 3 → Φ z = p4 ∨ Φ z = p23 := by
    intro z hz
    have := rank_three_V5 u (Φ z) (by rw [rk_iso]; exact hz)
    rcases this with h | h
    · left; exact eq_of_nonunit_eq (h.trans hp4.symm)
    · right; exact eq_of_nonunit_eq (h.trans hp23.symm)
  have hrk3 : ∀ z : Set.Iic x, ∀ N : Multiset (Multiset α), nonunit z.1.blocks = N →
      N.sum.card - N.card = 3 → rk z.1 = 3 := fun z N h1 h2 => by rw [rk_of_nonunit z.1 h1, h2]
  -- the image `y` of `⟨u⁴⟩`
  have hry : rk (Φ.symm p4).1 = 3 := by
    rw [rk_iso_symm, rk_of_nonunit p4 hp4]; simp
  have hcov : (Φ.symm p4).1 ⋖ x := covBy_of_rk (Φ.symm p4).2 (by omega) (by omega)
  obtain ⟨e4⟩ := iic_simple_iso p4 (by simp) hp4
  let ψ : Set.Iic (Φ.symm p4).1 ≃o MultisetPartition (Multiset.replicate 4 u) :=
    (iicIic (Φ.symm p4)).symm.trans ((iicRestrict Φ.symm p4).symm.trans e4)
  -- the three candidates
  suffices key : ∃ g : α, nonunit x.blocks = {Multiset.replicate 3 g, Multiset.replicate 3 g} ∨
      nonunit x.blocks = {Multiset.replicate 2 g, Multiset.replicate 4 g} ∨
      nonunit x.blocks = {Multiset.replicate 2 g, Multiset.replicate 2 g, Multiset.replicate 3 g} by
    obtain ⟨g, h | h | h⟩ := key
    · -- `{g³, g³}`: one element of rank three
      have hone : ∀ z : Set.Iic x, rk z.1 = 3 →
          nonunit z.1.blocks = {Multiset.replicate 2 g, Multiset.replicate 3 g} := by
        intro z hz
        have hp := (le_iff_pack z.1 x).mp z.2
        rw [h] at hp
        obtain ⟨Z1, Z2, hZ, h1, h2⟩ := pack_two_inv hp
        have hall := nonunit_two z.1
        have hm := mass_eq z.1
        rw [hz, hZ] at hm
        have a1 : ∀ F ∈ Z1, 2 ≤ F.card := fun F hF => hall F (by rw [hZ]; exact Multiset.mem_add.mpr (Or.inl hF))
        have a2 : ∀ F ∈ Z2, 2 ≤ F.card := fun F hF => hall F (by rw [hZ]; exact Multiset.mem_add.mpr (Or.inr hF))
        have c1 := Multiset.card_le_card h1
        have c2 := Multiset.card_le_card h2
        simp only [Multiset.card_replicate] at c1 c2
        rcases small_blocks a1 (by omega) with rfl | ⟨F1, rfl⟩ <;>
          rcases small_blocks a2 (by omega) with rfl | ⟨F2, rfl⟩
        · simp at hm
        · simp at hm c2; omega
        · simp at hm c1; omega
        · simp only [Multiset.sum_singleton] at h1 h2 c1 c2
          simp at hm
          rw [hZ, eq_replicate_of_le_replicate h1, eq_replicate_of_le_replicate h2,
            Multiset.singleton_add]
          rcases (show F1.card = 2 ∧ F2.card = 3 ∨ F1.card = 3 ∧ F2.card = 2 by omega) with
            ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
          · rfl
          · exact Multiset.pair_comm _ _
      have a := hone (Φ.symm p4) hry
      have b := hone (Φ.symm p23) (by rw [rk_iso_symm, rk_of_nonunit p23 hp23]; simp)
      exact hne (Φ.symm.injective (Subtype.ext (eq_of_nonunit_eq (a.trans b.symm))))
    · -- `{g², g⁴}`: three elements of rank three
      have hN : ∀ N : Multiset (Multiset α), (∀ E ∈ N, 2 ≤ E.card) → Pack N (nonunit x.blocks) →
          N.sum.card - N.card = 3 → ∃ z : Set.Iic x, nonunit z.1.blocks = N ∧ rk z.1 = 3 := by
        intro N hN hp hr
        obtain ⟨z, h1, h2⟩ := exists_elem_le x N hN hp
        exact ⟨⟨z, h2⟩, h1, by rw [rk_of_nonunit z h1, hr]⟩
      rw [h] at hN
      obtain ⟨z1, n1, r1⟩ := hN {Multiset.replicate 4 g} (by simp)
        (pack_single_of_le (by simp) le_rfl) (by simp)
      obtain ⟨z2, n2, r2⟩ := hN {Multiset.replicate 2 g, Multiset.replicate 3 g} (by simp)
        (pack_pair' le_rfl (rep_le (by omega))) (by simp)
      obtain ⟨z3, n3, r3⟩ := hN {Multiset.replicate 2 g, Multiset.replicate 2 g, Multiset.replicate 2 g}
        (by simp)
        (by
          have := pack_cons (N1 := {Multiset.replicate 2 g}) (F := Multiset.replicate 2 g)
            (pack_one' (N1 := {Multiset.replicate 2 g, Multiset.replicate 2 g})
              (F1 := Multiset.replicate 4 g) (by rw [sum_pair_rep]))
            (by rw [Multiset.sum_singleton])
          rwa [Multiset.singleton_add] at this) (by simp)
      have d : ∀ z z' : Set.Iic x, nonunit z.1.blocks ≠ nonunit z'.1.blocks → Φ z ≠ Φ z' :=
        fun z z' h e => h (by rw [Φ.injective e])
      have d12 := d z1 z2 (by rw [n1, n2]; intro e; have := congrArg Multiset.card e; simp at this)
      have d13 := d z1 z3 (by rw [n1, n3]; intro e; have := congrArg Multiset.card e; simp at this)
      have d23 := d z2 z3 (by rw [n2, n3]; intro e; have := congrArg Multiset.card e; simp at this)
      rcases hpre z1 r1 with e1 | e1 <;> rcases hpre z2 r2 with e2 | e2 <;>
        rcases hpre z3 r3 with e3 | e3 <;>
        (first | exact d12 (e1.trans e2.symm) | exact d13 (e1.trans e3.symm) | exact d23 (e2.trans e3.symm))
    · -- `{g², g², g³}`: the element `{g², g², g²}` has one element of rank two below it
      have hp : Pack {Multiset.replicate 2 g, Multiset.replicate 2 g, Multiset.replicate 2 g}
          (nonunit x.blocks) := by
        rw [h]
        exact pack_triple' le_rfl le_rfl (rep_le (by omega))
      obtain ⟨c, hc, hcx⟩ := exists_elem_le x _ (by simp) hp
      set c' : Set.Iic x := ⟨c, hcx⟩
      have hrc : rk (Φ c') = 3 := by rw [rk_iso, rk_of_nonunit c hc]; simp
      have hq : ∃ q1 q2 : MultisetPartition (Multiset.replicate 5 u), q1 ≤ Φ c' ∧ q2 ≤ Φ c' ∧
          q1 ≠ q2 ∧ rk q1 = 2 ∧ rk q2 = 2 := by
        have mk : ∀ N : Multiset (Multiset β), (∀ E ∈ N, 2 ≤ E.card) → Pack N (nonunit (Φ c').blocks) →
            ∃ q, nonunit q.blocks = N ∧ q ≤ Φ c' := fun N hN hp => exists_elem_le _ N hN hp
        have hP : Pack {Multiset.replicate 3 u} (nonunit (Φ c').blocks) ∧
            Pack {Multiset.replicate 2 u, Multiset.replicate 2 u} (nonunit (Φ c').blocks) := by
          rcases rank_three_V5 u (Φ c') hrc with e | e <;> rw [e]
          · exact ⟨pack_single_of_le (Multiset.mem_singleton_self _) (rep_le (by omega)),
              pack_one' (by rw [sum_pair_rep])⟩
          · exact ⟨pack_single_of_le (by simp) le_rfl, pack_pair' le_rfl (rep_le (by omega))⟩
        obtain ⟨q1, m1, l1⟩ := mk _ (by simp) hP.1
        obtain ⟨q2, m2, l2⟩ := mk _ (by simp) hP.2
        refine ⟨q1, q2, l1, l2, fun e => ?_, by rw [rk_of_nonunit q1 m1]; simp,
          by rw [rk_of_nonunit q2 m2]; simp⟩
        rw [e, m2] at m1
        have := congrArg Multiset.card m1; simp at this
      obtain ⟨q1, q2, l1, l2, hq12, r1, r2⟩ := hq
      have below : ∀ q, q ≤ Φ c' → rk q = 2 →
          nonunit (Φ.symm q).1.blocks = {Multiset.replicate 2 g, Multiset.replicate 2 g} := by
        intro q hl hr
        have hle : (Φ.symm q).1 ≤ c := by
          have := Φ.symm.monotone hl
          rw [OrderIso.symm_apply_apply] at this
          exact this
        refine rank_two_of_all_eq (x := c) (by simp) (fun F hF => by rw [hc] at hF; simpa using hF)
          ⟨(Φ.symm q).1, hle⟩ ?_
        have := rk_iso Φ (Φ.symm q)
        rw [OrderIso.apply_symm_apply] at this
        show rk (Φ.symm q).1 = 2
        omega
      apply hq12
      apply Φ.symm.injective
      exact Subtype.ext (eq_of_nonunit_eq ((below q1 l1 r1).trans (below q2 l2 r2).symm))
  -- the image `y` is a partner of `(4)` or simple; merge one step
  have hpe : ∀ {P P' F F' : Multiset α}, P.card = 2 → P'.card = 2 → F ∈ nonunit x.blocks →
      F' ∈ nonunit x.blocks → P ≤ F → P' ≤ F' → P = P' :=
    fun hP hP' hF hF' hPF hPF' => pair_eq_of_replicate u 5 Φ hP hP' hF hF' hPF hPF'
  have hxm : 2 ≤ (nonunit x.blocks).card := hx
  obtain ⟨nR, ⟨P, Q, hP, hQ, hyn, hxn⟩ | ⟨P, c, hP, hyn, hxn⟩ | ⟨c, d, hyn, hxn⟩⟩ :=
    merge_cases hcov
  · -- both merged blocks non-unit: `y` is multi with partner form, `nR = 0`
    have hym : IsMulti (Φ.symm p4).1 := by unfold IsMulti; rw [hyn]; simp
    obtain ⟨g, hg⟩ := partner_four u (Φ.symm p4).1 hym ψ
    rw [hyn] at hg
    have := congrArg Multiset.card hg
    rw [Multiset.card_cons, Multiset.card_cons, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton] at this
    rw [hxn, Multiset.card_eq_zero.mp (by omega : nR.card = 0)] at hxm
    simp at hxm
  · by_cases hym : IsMulti (Φ.symm p4).1
    · obtain ⟨g, hg⟩ := partner_four u (Φ.symm p4).1 hym ψ
      rw [hyn] at hg
      refine ⟨g, ?_⟩
      have hmem : P ∈ ({Multiset.replicate 2 g, Multiset.replicate 3 g} : Multiset (Multiset α)) := by
        rw [← hg]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · have hR : nR = {Multiset.replicate 3 g} := by
          have := hg; rw [Multiset.insert_eq_cons, Multiset.cons_inj_right] at this; exact this
        rw [hR] at hxn
        have := hpe (P := {c, g}) (P' := {g, g}) (F := c ::ₘ Multiset.replicate 2 g)
          (F' := Multiset.replicate 3 g) (by simp) (by simp)
          (by rw [hxn]; exact Multiset.mem_cons_self _ _) (by rw [hxn]; simp) pair_cg_le
          (gg_le (by omega))
        rw [eq_of_pair_gg this] at hxn
        left; rw [hxn, cons_replicate]; rfl
      · have hR : nR = {Multiset.replicate 2 g} := by
          have := hg
          rw [Multiset.pair_comm, Multiset.insert_eq_cons, Multiset.cons_inj_right] at this
          exact this
        rw [hR] at hxn
        have := hpe (P := {c, g}) (P' := {g, g}) (F := c ::ₘ Multiset.replicate 3 g)
          (F' := Multiset.replicate 2 g) (by simp) (by simp)
          (by rw [hxn]; exact Multiset.mem_cons_self _ _) (by rw [hxn]; simp)
          (Multiset.cons_le_cons c (Multiset.singleton_le.mpr (by simp))) (gg_le (by omega))
        rw [eq_of_pair_gg this] at hxn
        right; left; rw [hxn, cons_replicate]; exact Multiset.pair_comm _ _
    · -- `y` simple: then `nR = 0` and `x` is simple
      have hc1 : (nonunit (Φ.symm p4).1.blocks).card ≤ 1 := by unfold IsMulti at hym; omega
      rw [hyn, Multiset.card_cons] at hc1
      rw [hxn, Multiset.card_eq_zero.mp (by omega : nR.card = 0)] at hxm
      simp at hxm
  · -- two units merged
    have hc0 : nR ≠ 0 := by
      intro h0; rw [h0] at hyn
      have := rk_of_nonunit (Φ.symm p4).1 hyn
      rw [Multiset.sum_zero, Multiset.card_zero] at this; omega
    by_cases hym : IsMulti (Φ.symm p4).1
    · obtain ⟨g, hg⟩ := partner_four u (Φ.symm p4).1 hym ψ
      rw [hyn] at hg
      rw [hg] at hxn
      have := hpe (P := {c, d}) (P' := {g, g}) (F := {c, d}) (F' := Multiset.replicate 2 g)
        (by simp) (by simp) (by rw [hxn]; exact Multiset.mem_cons_self _ _) (by rw [hxn]; simp)
        le_rfl (gg_le (le_refl 2))
      obtain ⟨hc, hd⟩ := eq_of_pair_gg' this
      rw [hc, hd] at hxn
      exact ⟨g, Or.inr (Or.inr (by rw [hxn]; rfl))⟩
    · have hc1 : nR.card = 1 := by
        unfold IsMulti at hym; rw [hyn] at hym
        have := Multiset.card_pos.mpr hc0; omega
      obtain ⟨G, rfl⟩ := Multiset.card_eq_one.mp hc1
      -- `↓y ≅ V(u⁴)` and `y = ⟨G⟩`, so `G = g⁴`
      have hG2 : 2 ≤ G.card := nonunit_two (Φ.symm p4).1 G (by rw [hyn]; simp)
      obtain ⟨eG⟩ := iic_simple_iso (Φ.symm p4).1 hG2 hyn
      have hsh := shape_eq_of_iso (Multiset.replicate 4 u) G (by simp) (ψ.symm.trans eG)
      obtain ⟨g, rfl⟩ := eq_replicate_of_shape u (by omega) hsh
      have := hpe (P := {c, d}) (P' := {g, g}) (F := {c, d}) (F' := Multiset.replicate 4 g)
        (by simp) (by simp) (by rw [hxn]; exact Multiset.mem_cons_self _ _) (by rw [hxn]; simp)
        le_rfl (gg_le (by omega))
      obtain ⟨hc, hd⟩ := eq_of_pair_gg' this
      rw [hc, hd] at hxn
      exact ⟨g, Or.inr (Or.inl (by rw [hxn]; rfl))⟩

end five

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section s51

variable {α β : Type*}

theorem inj2 {a b : β} (hab : a ≠ b) : Function.Injective ![a, b] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- **Theorem C, shape `(5,1)`.** -/
theorem noMulti_51 [DecidableEq α] [DecidableEq β] {a b : β} (hab : a ≠ b) :
    NoMulti α (({0, 0, 0, 0, 0, 1} : Multiset (Fin 2)).map ![a, b]) := by
  refine noMulti_typeA (inj2 hab) _ 1 (by decide) (by decide) ?_
    ({0, 0, 0, 0, 0} : Multiset (Fin 1)) (by decide) (fun G hG => ?_)
    [{0}, {0, 0}] (by decide)
    [{{0, 0, 0, 0, 0}}, {{0, 0, 0, 0, 1}}, {{0, 0, 0, 0}, {0, 1}}, {{0, 0}, {0, 0, 0, 1}},
      {{0, 0, 0}, {0, 0, 1}}] (by decide) (by decide) (by decide)
  · have : (({0, 0, 0, 0, 0, 1} : Multiset (Fin 2)).erase 1).map ![a, b] =
        Multiset.replicate 5 a := by
      have e : (({0, 0, 0, 0, 0, 1} : Multiset (Fin 2)).erase 1) = Multiset.replicate 5 0 := by
        decide
      rw [e, Multiset.map_replicate]; rfl
    rw [this]
    exact noMulti_5 a
  · have e : (({0, 0, 0, 0, 0, 1} : Multiset (Fin 2)).erase 1) = Multiset.replicate 5 0 := by
      decide
    rw [e] at hG
    obtain ⟨g, rfl⟩ := eq_replicate_of_shape (0 : Fin 2) (by omega) hG.symm
    exact ⟨fun _ => g, by rw [Multiset.map_const']; rfl⟩

end s51

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section tools13

variable {α β : Type*}

/-- A decidable sufficient condition for packing (one or two bins). -/
def PackD {k : ℕ} (N W : Multiset (Multiset (Fin k))) : Prop :=
  W.filter (fun F => N.sum ≤ F) ≠ 0 ∨
    N.powerset.filter (fun N1 => W.filter (fun F1 => N1.sum ≤ F1 ∧
      (W.erase F1).filter (fun F2 => (N - N1).sum ≤ F2) ≠ 0) ≠ 0) ≠ 0

instance {k : ℕ} (N W : Multiset (Multiset (Fin k))) : Decidable (PackD N W) := by
  unfold PackD; infer_instance

theorem pack_of_packD {k : ℕ} {N W : Multiset (Multiset (Fin k))} (h : PackD N W) : Pack N W := by
  rcases h with h | h
  · obtain ⟨F, hF⟩ := Multiset.exists_mem_of_ne_zero h
    rw [Multiset.mem_filter] at hF
    rw [← Multiset.cons_erase hF.1]; exact pack_one _ hF.2
  · obtain ⟨N1, hN1⟩ := Multiset.exists_mem_of_ne_zero h
    rw [Multiset.mem_filter] at hN1
    obtain ⟨F1, hF1⟩ := Multiset.exists_mem_of_ne_zero hN1.2
    rw [Multiset.mem_filter] at hF1
    obtain ⟨F2, hF2⟩ := Multiset.exists_mem_of_ne_zero hF1.2.2
    rw [Multiset.mem_filter] at hF2
    have hle := Multiset.mem_powerset.mp hN1.1
    have := pack_two ((W.erase F1).erase F2) hF1.2.1 hF2.2
    rw [add_tsub_cancel_of_le hle, Multiset.cons_erase hF2.1, Multiset.cons_erase hF1.1] at this
    exact this

theorem pack_mapF {k : ℕ} (f : Fin k → β) {N W : Multiset (Multiset (Fin k))} (h : Pack N W) :
    Pack (N.map (Multiset.map f)) (W.map (Multiset.map f)) := by
  obtain ⟨c, hc, hr⟩ := h
  refine ⟨c.map (Multiset.map (Multiset.map f)), by rw [sum_map_map, hc], ?_⟩
  rw [Multiset.rel_map]
  refine hr.mono (fun G _ E _ hGE => ?_)
  rw [sum_map_map]
  exact Multiset.map_le_map hGE

theorem enc_le [DecidableEq β] {k : ℕ} (f : Fin k → β) {B₀ : Multiset (Fin k)}
    {M M' : Multiset (Multiset (Fin k))} (hM : EncOK B₀ M) (hM' : EncOK B₀ M') (h : PackD M M') :
    encElem f B₀ M ≤ encElem f B₀ M' := by
  rw [le_iff_pack, nonunit_encElem _ _ _ hM, nonunit_encElem _ _ _ hM']
  exact pack_mapF f (pack_of_packD h)

/-- `m` distinct elements of rank two below `z`. -/
def HasBelow {P : Type*} [Preorder P] (r : P → ℕ) (m : ℕ) (z : P) : Prop :=
  ∃ ws : Fin m → P, Function.Injective ws ∧ ∀ i, ws i ≤ z ∧ r (ws i) = 2

/-- A certificate: `m` encoded elements of rank two below the encoding `M`. -/
def CertOK {k : ℕ} (B₀ : Multiset (Fin k)) (m : ℕ) (M : Multiset (Multiset (Fin k)))
    (Ls : List (Multiset (Multiset (Fin k)))) : Prop :=
  Ls.length = m ∧ Ls.Nodup ∧ ∀ N ∈ Ls, EncOK B₀ N ∧ N.sum.card - N.card = 2 ∧ PackD N M

instance {k : ℕ} (B₀ : Multiset (Fin k)) (m : ℕ) (M : Multiset (Multiset (Fin k)))
    (Ls : List (Multiset (Multiset (Fin k)))) : Decidable (CertOK B₀ m M Ls) := by
  unfold CertOK; infer_instance

theorem hasBelow_of_cert [DecidableEq β] {k : ℕ} {f : Fin k → β} (hf : Function.Injective f)
    {B₀ : Multiset (Fin k)} {m : ℕ} {M : Multiset (Multiset (Fin k))}
    {Ls : List (Multiset (Multiset (Fin k)))} (hM : EncOK B₀ M) (h : CertOK B₀ m M Ls) :
    HasBelow rk m (encElem f B₀ M) := by
  obtain ⟨hl, hnd, hall⟩ := h
  have hmem : ∀ i : Fin m, Ls[i.1]'(by omega) ∈ Ls := fun i => List.getElem_mem _
  refine ⟨fun i => encElem f B₀ (Ls[i.1]'(by omega)), fun i j e => ?_, fun i => ⟨?_, ?_⟩⟩
  · have := encElem_inj hf (hall _ (hmem i)).1 (hall _ (hmem j)).1 e
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp this)
  · exact enc_le f (hall _ (hmem i)).1 hM (hall _ (hmem i)).2.2
  · rw [rk_encElem _ _ _ (hall _ (hmem i)).1]; exact (hall _ (hmem i)).2.1

theorem hasBelow_symm [DecidableEq α] [DecidableEq β] {s : Multiset α} {x : MultisetPartition s}
    {B : Multiset β} (Φ : Set.Iic x ≃o MultisetPartition B) {m : ℕ} {p : MultisetPartition B}
    (h : HasBelow rk m p) : HasBelow (fun z : Set.Iic x => rk z.1) m (Φ.symm p) := by
  obtain ⟨ws, hinj, hw⟩ := h
  exact ⟨fun i => Φ.symm (ws i), fun i j e => hinj (Φ.symm.injective e),
    fun i => ⟨Φ.symm.monotone (hw i).1, (rk_iso_symm Φ (ws i)).trans (hw i).2⟩⟩

/-- **Counting elements of rank `r` with `m` elements of rank two below.** -/
theorem enc_count_below [DecidableEq α] [DecidableEq β] {k : ℕ} {f : Fin k → β}
    (hf : Function.Injective f) {B₀ : Multiset (Fin k)} {s : Multiset α} {x : MultisetPartition s}
    (Φ : Set.Iic x ≃o MultisetPartition (B₀.map f)) (r m : ℕ)
    (Ms : List (Multiset (Multiset (Fin k)) × List (Multiset (Multiset (Fin k)))))
    (hok : ∀ q ∈ Ms, EncOK B₀ q.1 ∧ q.1.sum.card - q.1.card = r ∧ CertOK B₀ m q.1 q.2)
    (hnd : (Ms.map Prod.fst).Nodup) (L : List (Multiset (Multiset α)))
    (hL : ∀ z : Set.Iic x, rk z.1 = r → HasBelow (fun z : Set.Iic x => rk z.1) m z →
      nonunit z.1.blocks ∈ L) : Ms.length ≤ L.length := by
  have hmem : ∀ c < Ms.length, Ms.getD c (0, []) ∈ Ms := fun c hc => by
    rw [getD_eq_getElem' hc]; exact List.getElem_mem hc
  refine pigeon_iso Φ.symm.toEquiv (fun p => rk p = r ∧ HasBelow rk m p)
    (fun q => rk q.1 = r ∧ HasBelow (fun z : Set.Iic x => rk z.1) m q)
    (fun p hp => ⟨(rk_iso_symm Φ p).trans hp.1, hasBelow_symm Φ hp.2⟩)
    Ms.length L.length (fun c => encElem f B₀ (Ms.getD c (0, [])).1)
    (fun c hc => by
      have := hok _ (hmem c hc)
      exact ⟨by rw [rk_encElem _ _ _ this.1]; exact this.2.1, hasBelow_of_cert hf this.1 this.2.2⟩)
    (fun c hc d hd e => by
      have := encElem_inj hf (hok _ (hmem c hc)).1 (hok _ (hmem d hd)).1 e
      rw [getD_eq_getElem' hc, getD_eq_getElem' hd] at this
      have h2 : (Ms.map Prod.fst)[c]'(by simpa using hc) = (Ms.map Prod.fst)[d]'(by simpa using hd) := by
        simpa using this
      exact (List.Nodup.getElem_inj_iff hnd).mp h2)
    (fun q j => nonunit q.1.blocks = L.getD (j - 1) 0)
    (fun q hq => by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hL q hq.1 hq.2)
      refine ⟨i + 1, by omega, by omega, ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [getD_eq_getElem' hi, he])
    (fun q q' j h1 h2 => Subtype.ext (eq_of_nonunit_eq (h1.trans h2.symm)))

theorem fin3_two {X : Type*} {φ : Fin 3 → X} (hφ : Function.Injective φ) {V1 V2 : X}
    (h : ∀ i, φ i = V1 ∨ φ i = V2) : False := by
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
    first
      | exact absurd (hφ (h0.trans h1.symm)) (by decide)
      | exact absurd (hφ (h0.trans h2.symm)) (by decide)
      | exact absurd (hφ (h1.trans h2.symm)) (by decide)

/-- Below `{E, E, E}` (a pair three times) there is one element of rank two. -/
theorem not_hasBelow_EEE [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
    (z : Set.Iic x) {E : Multiset α} (hE : E.card = 2) (hz : nonunit z.1.blocks = {E, E, E}) :
    ¬ HasBelow (fun z : Set.Iic x => rk z.1) 2 z := by
  rintro ⟨ws, hinj, hw⟩
  have key : ∀ i, nonunit (ws i).1.blocks = {E, E} := fun i =>
    rank_two_of_all_eq (x := z.1) hE (fun F hF => by rw [hz] at hF; simpa using hF)
      ⟨(ws i).1, (hw i).1⟩ (hw i).2
  exact absurd (hinj (Subtype.ext (eq_of_nonunit_eq ((key 0).trans (key 1).symm)))) (by decide)

/-- Below `{E, E, F}` (pairs) there are two elements of rank two. -/
theorem not_hasBelow_EEF [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
    (z : Set.Iic x) {E F : Multiset α} (hE : E.card = 2) (hF : F.card = 2)
    (hz : nonunit z.1.blocks = {E, E, F}) : ¬ HasBelow (fun z : Set.Iic x => rk z.1) 3 z := by
  rintro ⟨ws, hinj, hw⟩
  have hb : ∀ G ∈ nonunit z.1.blocks, G.card = 2 := fun G hG => by
    rw [hz] at hG
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hG
    rcases hG with rfl | rfl | rfl <;> assumption
  have key : ∀ i, nonunit (ws i).1.blocks = {E, F} ∨ nonunit (ws i).1.blocks = {E, E} := fun i => by
    have := rank_two_three_pairs (x := z.1) hz hb ⟨(ws i).1, (hw i).1⟩ (hw i).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  refine fin3_two (φ := fun i => nonunit (ws i).1.blocks) (fun i j e => ?_) key
  exact hinj (Subtype.ext (eq_of_nonunit_eq e))

end tools13

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section s32

variable {α β : Type*}

theorem rep_eq_22 {a b : α} :
    Multiset.replicate 2 a + Multiset.replicate 2 b = ({0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b] :=
  rfl

theorem rep_eq_32 {a b : α} :
    Multiset.replicate 3 a + Multiset.replicate 2 b =
      ({0, 0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b] := rfl

/-- Shape `(2,2)` written out. -/
theorem explicit_22 [DecidableEq α] {G : Multiset α}
    (h : shape G = shape ({0, 0, 1, 1} : Multiset (Fin 2))) :
    ∃ g : Fin 2 → α, g 0 ≠ g 1 ∧ G = ({0, 0, 1, 1} : Multiset (Fin 2)).map g := by
  have h0 : shape ({0, 0, 1, 1} : Multiset (Fin 2)) = {2, 2} := by decide
  rw [h0] at h
  obtain ⟨a, b, hab, hs, hG⟩ := shape_two (by rw [h]; rfl)
  rw [h] at hs
  have m1 : G.count a ∈ ({2, 2} : Multiset ℕ) := by rw [hs]; simp
  have m2 : G.count b ∈ ({2, 2} : Multiset ℕ) := by rw [hs]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at m1 m2
  rw [m1, m2] at hG
  exact ⟨![a, b], hab, by rw [hG, rep_eq_22]⟩

/-- Shape `(3,2)` written out. -/
theorem explicit_32 [DecidableEq α] {G : Multiset α}
    (h : shape G = shape ({0, 0, 0, 1, 1} : Multiset (Fin 2))) :
    ∃ g : Fin 2 → α, G = ({0, 0, 0, 1, 1} : Multiset (Fin 2)).map g := by
  have h0 : shape ({0, 0, 0, 1, 1} : Multiset (Fin 2)) = {3, 2} := by decide
  rw [h0] at h
  obtain ⟨a, b, -, hs, hG⟩ := shape_two (by rw [h]; rfl)
  rw [h] at hs
  have m1 : G.count a ∈ ({3, 2} : Multiset ℕ) := by rw [hs]; simp
  have m2 : G.count b ∈ ({3, 2} : Multiset ℕ) := by rw [hs]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m1 m2
  rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> rw [h1, h2] at hs hG <;> first
    | exact absurd hs (by decide)
    | exact ⟨![a, b], by rw [hG, rep_eq_32]⟩
    | exact ⟨![b, a], by rw [hG, ← rep_eq_32, add_comm]⟩

theorem nonunit_DG [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
    {D G : Multiset α} {R : Multiset (Multiset α)} (hx : x.blocks = D ::ₘ G ::ₘ R)
    (hD : 2 ≤ D.card) (hG : 2 ≤ G.card) (hR : ∀ C ∈ R, C.card = 1) :
    nonunit x.blocks = {D, G} := by
  have hnuR : nonunit R = 0 := by
    unfold nonunit
    rw [Multiset.filter_eq_nil]
    intro C hC; have := hR C hC; omega
  rw [hx, nonunit_cons, nonunit_cons, if_pos hD, if_pos hG, hnuR]
  rfl

/-- Rank-one elements of `V_{f(B₀)}`. -/
theorem V_rank_one [DecidableEq β] {k : ℕ} (f : Fin k → β) (B₀ : Multiset (Fin k))
    (L₀ : List (Multiset (Fin k))) (hL₀ : ∀ P₀ ∈ B₀.powerset, P₀.card = 2 → P₀ ∈ L₀)
    (p : MultisetPartition (B₀.map f)) (hp : rk p = 1) :
    nonunit p.blocks ∈ L₀.map (fun P₀ => ({P₀.map f} : Multiset (Multiset β))) := by
  obtain ⟨P, hP, hPB, hpP⟩ := rank_one_le p hp
  obtain ⟨P₀, hle, rfl⟩ := exists_le_map f B₀ P hPB
  rw [hpP]
  exact List.mem_map.mpr ⟨P₀, hL₀ P₀ (Multiset.mem_powerset.mpr hle) (by simpa using hP), rfl⟩

theorem perm_abb {a b : α} : ({a, b, b} : Multiset α) = {b, b, a} := by
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.cons_swap a b]
  congr 1
  exact Multiset.pair_comm a b

theorem perm_aba {a b : α} : ({a, b, a} : Multiset α) = {a, a, b} := by
  simp only [Multiset.insert_eq_cons]
  congr 1
  exact Multiset.pair_comm b a

/-- The coatoms of `↓⟨D, g(0²1²)⟩`. -/
theorem coatoms_22 [DecidableEq α] {g : Fin 2 → α} {s : Multiset α}
    {x : MultisetPartition s} {D : Multiset α} {R : Multiset (Multiset α)}
    (hx : x.blocks = D ::ₘ ({0, 0, 1, 1} : Multiset (Fin 2)).map g ::ₘ R) (hD : D.card = 2)
    (hR : ∀ C ∈ R, C.card = 1) (z : Set.Iic x) (h1 : 1 ≤ rk x) (hz : rk z.1 = rk x - 1) :
    nonunit z.1.blocks = {({0, 0, 1, 1} : Multiset (Fin 2)).map g} ∨
      nonunit z.1.blocks = {D, ({0, 0, 1} : Multiset (Fin 2)).map g} ∨
      nonunit z.1.blocks = {D, ({1, 1} : Multiset (Fin 2)).map g, ({0, 0} : Multiset (Fin 2)).map g} ∨
      nonunit z.1.blocks = {D, ({0, 1, 1} : Multiset (Fin 2)).map g} ∨
      nonunit z.1.blocks = {D, ({0, 1} : Multiset (Fin 2)).map g, ({0, 1} : Multiset (Fin 2)).map g} := by
  have := coatoms_mem hx hD (by decide) hR [{1}, {1, 1}, {0}, {0, 1}] (by decide) z h1 hz
  have e1 : ({0, 0, 1, 1} : Multiset (Fin 2)) - {1} = {0, 0, 1} := by decide
  have e2 : ({0, 0, 1, 1} : Multiset (Fin 2)) - {1, 1} = {0, 0} := by decide
  have e3 : ({0, 0, 1, 1} : Multiset (Fin 2)) - {0} = {0, 1, 1} := by decide
  have e4 : ({0, 0, 1, 1} : Multiset (Fin 2)) - {0, 1} = {0, 1} := by decide
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    e1, e2, e3, e4] at this
  rcases this with h | h | h | h | h
  · exact Or.inl h
  · right; left; rw [h]; simp [nonunit]
  · right; right; left; rw [h]; simp [nonunit]
  · right; right; right; left; rw [h]; simp [nonunit]
  · right; right; right; right; rw [h]; simp [nonunit]

end s32

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section s32b

variable {α β : Type*}

/-- The two remaining candidates `⟨g², g²h²⟩` and `⟨gh, g²h²⟩` for `V(a³b²)`. -/
theorem core32 [DecidableEq α] [DecidableEq β] {a b : β} (hab : a ≠ b) {s : Multiset α}
    {x : MultisetPartition s}
    (Φ : Set.Iic x ≃o MultisetPartition (({0, 0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b]))
    {g : Fin 2 → α} {D : Multiset α} {R : Multiset (Multiset α)}
    (hxb : x.blocks = D ::ₘ ({0, 0, 1, 1} : Multiset (Fin 2)).map g ::ₘ R) (hD : D.card = 2)
    (hR : ∀ C ∈ R, C.card = 1)
    (hcase : D = ({0, 0} : Multiset (Fin 2)).map g ∨ D = ({0, 1} : Multiset (Fin 2)).map g) :
    False := by
  have hrk := rk_top_of_iso (by simp) Φ
  simp only [Multiset.card_map] at hrk
  have hrk' : rk x = 4 := by rw [hrk]; rfl
  rcases hcase with rfl | rfl
  · have := enc_count_below (inj2 hab) Φ 3 3
      [({{0, 0, 0, 1}}, [{{0, 0, 0}}, {{0, 0, 1}}, {{0, 0}, {0, 1}}]),
       ({{0, 0, 1, 1}}, [{{0, 0, 1}}, {{0, 1, 1}}, {{0, 0}, {1, 1}}]),
       ({{0, 0, 1}, {0, 1}}, [{{0, 0, 1}}, {{0, 1}, {0, 1}}, {{0, 0}, {0, 1}}]),
       ({{0, 0}, {0, 1, 1}}, [{{0, 1, 1}}, {{0, 0}, {1, 1}}, {{0, 0}, {0, 1}}])]
      (by decide) (by decide)
      [{({0, 0, 1, 1} : Multiset (Fin 2)).map g},
       {({0, 0} : Multiset (Fin 2)).map g, ({0, 0, 1} : Multiset (Fin 2)).map g},
       {({0, 0} : Multiset (Fin 2)).map g, ({0, 1, 1} : Multiset (Fin 2)).map g}]
      (fun z hz hB => by
        rcases coatoms_22 hxb hD hR z (by omega) (by omega) with h | h | h | h | h
        · rw [h]; simp
        · rw [h]; simp
        · exact absurd hB (not_hasBelow_EEF z (by simp) (by simp) (h.trans perm_aba))
        · rw [h]; simp
        · exact absurd hB (not_hasBelow_EEF z (by simp) (by simp) (h.trans perm_abb)))
    simp at this
  · have := enc_count_below (inj2 hab) Φ 3 2
      [({{0, 0, 0, 1}}, [{{0, 0, 0}}, {{0, 0, 1}}]),
       ({{0, 0, 0}, {1, 1}}, [{{0, 0, 0}}, {{0, 0}, {1, 1}}]),
       ({{0, 0, 1, 1}}, [{{0, 0, 1}}, {{0, 1, 1}}]),
       ({{0, 0, 1}, {0, 1}}, [{{0, 0, 1}}, {{0, 1}, {0, 1}}]),
       ({{0, 0}, {0, 1, 1}}, [{{0, 1, 1}}, {{0, 0}, {1, 1}}])]
      (by decide) (by decide)
      [{({0, 0, 1, 1} : Multiset (Fin 2)).map g},
       {({0, 1} : Multiset (Fin 2)).map g, ({0, 0, 1} : Multiset (Fin 2)).map g},
       {({0, 1} : Multiset (Fin 2)).map g, ({1, 1} : Multiset (Fin 2)).map g,
         ({0, 0} : Multiset (Fin 2)).map g},
       {({0, 1} : Multiset (Fin 2)).map g, ({0, 1, 1} : Multiset (Fin 2)).map g}]
      (fun z hz hB => by
        rcases coatoms_22 hxb hD hR z (by omega) (by omega) with h | h | h | h | h
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
        · exact absurd hB (not_hasBelow_EEE z (by simp) h))
    simp at this

/-- **Theorem C, shape `(3,2)`.** -/
theorem noMulti_32 [DecidableEq α] [DecidableEq β] {a b : β} (hab : a ≠ b) :
    NoMulti α (({0, 0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b]) := by
  intro s x hx Φ
  have hf := inj2 hab
  have hq : (0 : Fin 2) ∈ ({0, 0, 0, 1, 1} : Multiset (Fin 2)) := by decide
  have hq' : ![a, b] 0 ∈ ({0, 0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b] :=
    Multiset.mem_map_of_mem _ hq
  have herase : (({0, 0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b]).erase (![a, b] 0) =
      ({0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b] := by
    rw [← Multiset.map_erase _ hf]; rfl
  obtain ⟨D, G, R, hD, -, hR, hxb, -, -, -, ⟨e⟩⟩ :=
    coatom_image hq' (by simp) x hx Φ.symm (by rw [herase]; exact noMulti_22 hab)
  have hsh := shape_eq_of_iso _ G (by rw [herase]; simp) e
  rw [herase, shape_map_inj hf] at hsh
  obtain ⟨g, hg, rfl⟩ := explicit_22 hsh.symm
  have hginj : Function.Injective g := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  by_cases hc : D = ({0, 0} : Multiset (Fin 2)).map g ∨ D = ({0, 1} : Multiset (Fin 2)).map g
  · exact core32 hab Φ hxb hD hR hc
  by_cases hc' : D = ({1, 1} : Multiset (Fin 2)).map g
  · -- exchange the two colours of `G`
    have hG' : ({0, 0, 1, 1} : Multiset (Fin 2)).map g =
        ({0, 0, 1, 1} : Multiset (Fin 2)).map ![g 1, g 0] := by
      have hgg : g = ![g 0, g 1] := by funext i; fin_cases i <;> rfl
      conv_lhs => rw [hgg]
      rw [← rep_eq_22, ← rep_eq_22, add_comm]
    rw [hG'] at hxb
    exact core32 hab Φ hxb hD hR (Or.inl (by rw [hc']; rfl))
  · -- four atoms
    push Not at hc
    have hnx := nonunit_DG hxb (by omega) (by simp) hR
    have hpair : ∀ P₀ : Multiset (Fin 2), P₀ ≤ {0, 0, 1, 1} → P₀.card = 2 →
        ∃ z : Set.Iic x, nonunit z.1.blocks = {P₀.map g} ∧ rk z.1 = 1 := fun P₀ hle hc2 =>
      exists_pair_le x (by simpa using hc2) (by rw [hnx]; simp) (Multiset.map_le_map hle)
    have hmi : ∀ P Q : Multiset (Fin 2), P ≠ Q →
        ({P.map g} : Multiset (Multiset α)) ≠ {Q.map g} := fun P Q h e =>
      h (Multiset.map_injective hginj (Multiset.singleton_inj.mp e))
    have := iic_count Φ 1 [{D}, {({0, 0} : Multiset (Fin 2)).map g},
        {({0, 1} : Multiset (Fin 2)).map g}, {({1, 1} : Multiset (Fin 2)).map g}]
      (by
        intro N hN
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
        rcases hN with rfl | rfl | rfl | rfl
        · exact exists_pair_le x hD (by rw [hnx]; simp) le_rfl
        · exact hpair _ (by decide) rfl
        · exact hpair _ (by decide) rfl
        · exact hpair _ (by decide) rfl)
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        refine ⟨⟨fun e => hc.1 (Multiset.singleton_inj.mp e), fun e => hc.2 (Multiset.singleton_inj.mp e),
          fun e => hc' (Multiset.singleton_inj.mp e)⟩, ⟨hmi _ _ (by decide), hmi _ _ (by decide)⟩,
          hmi _ _ (by decide), not_false⟩)
      _ (V_rank_one ![a, b] _ [{0, 0}, {0, 1}, {1, 1}] (by decide))
    simp at this

end s32b

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section s42

variable {α β : Type*}

/-- **Theorem C, shape `(4,2)`.** -/
theorem noMulti_42 [DecidableEq α] [DecidableEq β] {a b : β} (hab : a ≠ b) :
    NoMulti α (({0, 0, 0, 0, 1, 1} : Multiset (Fin 2)).map ![a, b]) := by
  refine noMulti_typeA (inj2 hab) _ 0 (by decide) (by decide) ?_
    ({0, 0, 0, 1, 1} : Multiset (Fin 2)) (by decide)
    (fun G hG => explicit_32 (by rw [hG]; decide))
    [{1}, {1, 1}, {0}, {0, 1}, {0, 1, 1}] (by decide)
    [{{0, 0, 0, 0, 1}}, {{0, 0, 0, 0}, {1, 1}}, {{0, 0, 0, 1, 1}}, {{0, 0, 0, 1}, {0, 1}},
      {{0, 0, 0}, {0, 1, 1}}, {{0, 0}, {0, 0, 1, 1}}, {{0, 0, 1}, {0, 0, 1}}]
    (by decide) (by decide) (by decide)
  have : (({0, 0, 0, 0, 1, 1} : Multiset (Fin 2)).erase 0) = {0, 0, 0, 1, 1} := by decide
  rw [this]
  exact noMulti_32 hab

end s42

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section mainC

variable {α β : Type*}

/-- A two-colour shape written out. -/
theorem explicit_two_gen [DecidableEq α] {G : Multiset α} {m n : ℕ} (h : shape G = {m, n}) :
    ∃ g : Fin 2 → α, Function.Injective g ∧
      G = Multiset.replicate m (g 0) + Multiset.replicate n (g 1) := by
  obtain ⟨a, b, hab, hs, hG⟩ := shape_two (by rw [h]; rfl)
  rw [h] at hs
  have m1 : G.count a ∈ ({m, n} : Multiset ℕ) := by rw [hs]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m1
  rcases m1 with h1 | h1
  · rw [h1, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_inj_right,
      Multiset.singleton_inj] at hs
    exact ⟨![a, b], inj2 hab, by rw [hG, h1, ← hs]; rfl⟩
  · rw [h1, Multiset.pair_comm m n, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.cons_inj_right, Multiset.singleton_inj] at hs
    exact ⟨![b, a], inj2 (Ne.symm hab), by rw [hG, h1, ← hs, add_comm]; rfl⟩

/-- A shape `(k,1,1)` written out. -/
theorem explicit_k11 [DecidableEq α] {G : Multiset α} {k : ℕ} (hk : 2 ≤ k) (h : shape G = {k, 1, 1}) :
    ∃ g : Fin 3 → α, Function.Injective g ∧
      G = Multiset.replicate k (g 0) + Multiset.replicate 1 (g 1) + Multiset.replicate 1 (g 2) := by
  obtain ⟨a, b, c, hab, hac, hbc, hs, hG⟩ := shape_three (by rw [h]; rfl)
  rw [h] at hs
  have m1 : G.count a ∈ ({k, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  have m2 : G.count b ∈ ({k, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  have m3 : G.count c ∈ ({k, 1, 1} : Multiset ℕ) := by rw [hs]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at m1 m2 m3
  rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> rcases m3 with h3 | h3 <;>
    rw [h1, h2, h3] at hs hG <;> first
      | (have := congrArg Multiset.sum hs; simp at this; omega)
      | exact ⟨![a, b, c], inj3 hab hac hbc, by rw [hG]; rfl⟩
      | (refine ⟨![b, a, c], inj3 (Ne.symm hab) hbc hac, ?_⟩; rw [hG]
         show _ = Multiset.replicate k b + Multiset.replicate 1 a + Multiset.replicate 1 c; abel; done)
      | (refine ⟨![c, a, b], inj3 (Ne.symm hac) (Ne.symm hbc) hab, ?_⟩; rw [hG]
         show _ = Multiset.replicate k c + Multiset.replicate 1 a + Multiset.replicate 1 b; abel; done)

/-- **The base of Theorem C**: no multi partner for the eight shapes of `HardS`. -/
theorem hardS_noMulti [DecidableEq α] [DecidableEq β] (B : Multiset β) (hB : shape B ∈ HardS) :
    NoMulti α B := by
  simp only [HardS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hB
  rcases hB with h | h | h | h | h | h | h | h
  · obtain ⟨g, hg, rfl⟩ := explicit_two_gen h
    exact noMulti_22 (hg.ne (by decide))
  · obtain ⟨g, hg, rfl⟩ := explicit_k11 (le_refl 2) h
    exact noMulti_211 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  · obtain ⟨g, hg, rfl⟩ := explicit_two_gen h
    exact noMulti_32 (hg.ne (by decide))
  · obtain ⟨g, hg, rfl⟩ := explicit_k11 (by omega) h
    exact noMulti_311 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  · have hc := card_eq_sum_shape B
    rw [h, Multiset.sum_singleton] at hc
    obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < B.card by omega)
    obtain ⟨g, rfl⟩ := eq_replicate_of_shape u (m := 5) (G := B) (by norm_num)
      (by rw [shape_replicate' u (by norm_num), h])
    exact noMulti_5 g
  · obtain ⟨g, hg, rfl⟩ := explicit_two_gen h
    exact noMulti_51 (hg.ne (by decide))
  · obtain ⟨g, hg, rfl⟩ := explicit_two_gen h
    exact noMulti_42 (hg.ne (by decide))
  · obtain ⟨g, hg, rfl⟩ := explicit_k11 (by omega) h
    exact noMulti_411 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))

/-- **Theorem C** (paper 5, Theorem 4.1), with no hypothesis: if `shape B ∉ X'`, then `V_B` is
not the lower interval of an element with at least two non-unit blocks. -/
theorem theoremC [DecidableEq α] [DecidableEq β] :
    ∀ B : Multiset α, shape B ∉ XS → NoMulti β B :=
  theoremC_of_base (fun B hB => hardS_noMulti B hB)

end mainC

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section p31

variable {α β : Type*}

/-- All rank-one elements below `x` when every block of `x` is a power of `e`. -/
theorem rank_one_all_pow [DecidableEq α] {s : Multiset α} {x : MultisetPartition s} {e : α}
    (hx : ∀ F ∈ nonunit x.blocks, F = Multiset.replicate F.card e) (z : Set.Iic x)
    (hz : rk z.1 = 1) : nonunit z.1.blocks = {Multiset.replicate 2 e} := by
  obtain ⟨P, hP, hzP, F, hF, hPF⟩ := rank_one_iic z hz
  rw [hx F hF] at hPF
  rw [hzP, eq_replicate_of_le_replicate hPF, hP]

/-- Merging into `x` from a lower cover `y` whose non-unit blocks are `{E, E}`. -/
theorem merge_EE [DecidableEq α] {s : Multiset α} {y x : MultisetPartition s} (h : y ⋖ x)
    (hx : IsMulti x) {E : Multiset α} (hy : nonunit y.blocks = {E, E}) :
    (∃ c, nonunit x.blocks = {c ::ₘ E, E}) ∨ ∃ c d, nonunit x.blocks = {{c, d}, E, E} := by
  obtain ⟨nR, ⟨P, Q, hP, hQ, hyn, hxn⟩ | ⟨P, c, hP, hyn, hxn⟩ | ⟨c, d, hyn, hxn⟩⟩ := merge_cases h
  · rw [hy] at hyn
    have := congrArg Multiset.card hyn
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
    have h0 : nR = 0 := Multiset.card_eq_zero.mp (by omega)
    have hm : 2 ≤ (nonunit x.blocks).card := hx
    rw [hxn, h0] at hm; simp at hm
  · rw [hy] at hyn
    have hPE : P = E := by
      have : P ∈ ({E, E} : Multiset (Multiset α)) := by rw [hyn]; simp
      simpa using this
    subst hPE
    rw [Multiset.insert_eq_cons, Multiset.cons_inj_right] at hyn
    left; exact ⟨c, by rw [hxn, ← hyn]; rfl⟩
  · rw [hy] at hyn
    right; exact ⟨c, d, by rw [hxn, ← hyn]; rfl⟩

/-- Merging into `x` from a simple lower cover `⟨G⟩`. -/
theorem merge_G [DecidableEq α] {s : Multiset α} {y x : MultisetPartition s} (h : y ⋖ x)
    (hx : IsMulti x) {G : Multiset α} (hy : nonunit y.blocks = {G}) :
    ∃ c d, nonunit x.blocks = {{c, d}, G} := by
  obtain ⟨nR, ⟨P, Q, hP, hQ, hyn, hxn⟩ | ⟨P, c, hP, hyn, hxn⟩ | ⟨c, d, hyn, hxn⟩⟩ := merge_cases h
  · rw [hy] at hyn
    have := congrArg Multiset.card hyn
    simp at this
  · rw [hy] at hyn
    have := congrArg Multiset.card hyn
    simp only [Multiset.card_cons, Multiset.card_singleton] at this
    have h0 : nR = 0 := Multiset.card_eq_zero.mp (by omega)
    have hm : 2 ≤ (nonunit x.blocks).card := hx
    rw [hxn, h0] at hm; simp at hm
  · rw [hy] at hyn
    exact ⟨c, d, by rw [hxn, ← hyn]; rfl⟩

/-- **Partners of `(3,1)`** (paper 5, Theorem 4.1): every partner of `V(uv³)` is `⟨q², pq²⟩` or
`⟨pq, pq²⟩` with `p ≠ q`. -/
theorem partner_31 [DecidableEq α] [DecidableEq β] {u v : β} (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition (({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) :
    ∃ p q : α, p ≠ q ∧ (nonunit x.blocks = {{q, q}, {p, q, q}} ∨
      nonunit x.blocks = {{p, q}, {p, q, q}}) := by
  have hf := inj2 huv
  have hB0 : ({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v] ≠ 0 := by simp
  have hrx : rk x = 3 := by rw [rk_top_of_iso hB0 Φ]; rfl
  have V1 : ∀ L : List (Multiset (Multiset α)),
      (∀ z : Set.Iic x, rk z.1 = 1 → nonunit z.1.blocks ∈ L) → 2 ≤ L.length := fun L hL =>
    enc_count hf Φ 1 [{{0, 1}}, {{1, 1}}] (by decide) (by decide) L hL
  have V2 : ∀ L : List (Multiset (Multiset α)),
      (∀ z : Set.Iic x, rk z.1 = 2 → nonunit z.1.blocks ∈ L) → 3 ≤ L.length := fun L hL =>
    enc_count hf Φ 2 [{{1, 1, 1}}, {{0, 1, 1}}, {{0, 1}, {1, 1}}] (by decide) (by decide) L hL
  have V1' : ∀ Ns : List (Multiset (Multiset α)),
      (∀ N ∈ Ns, ∃ z : Set.Iic x, nonunit z.1.blocks = N ∧ rk z.1 = 1) → Ns.Nodup →
        Ns.length ≤ 2 := fun Ns hex hnd =>
    iic_count Φ 1 Ns hex hnd _ (V_rank_one ![u, v] _ [{0, 1}, {1, 1}] (by decide))
  -- the coatom `⟨v³⟩` and its image `y`
  have hle3 : Multiset.replicate 3 v ≤ ({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v] :=
    show ({1, 1, 1} : Multiset (Fin 2)).map ![u, v] ≤ _ from Multiset.map_le_map (by decide)
  obtain ⟨cu, hcu, -⟩ := exists_elem_le (oneBlock _ hB0) {Multiset.replicate 3 v} (by simp)
    (by rw [nonunit_oneBlock hB0 (by simp)]; exact pack_single_of_le (Multiset.mem_singleton_self _) hle3)
  have hry : rk (Φ.symm cu).1 = 2 := by rw [rk_iso_symm, rk_of_nonunit cu hcu]; simp
  have hcov : (Φ.symm cu).1 ⋖ x := covBy_of_rk (Φ.symm cu).2 (by omega) (by omega)
  obtain ⟨e3⟩ := iic_simple_iso cu (by simp) hcu
  let ψ : Set.Iic (Φ.symm cu).1 ≃o MultisetPartition (Multiset.replicate 3 v) :=
    (iicIic (Φ.symm cu)).symm.trans ((iicRestrict Φ.symm cu).symm.trans e3)
  have hy0 : nonunit (Φ.symm cu).1.blocks ≠ 0 := fun h0 => by
    have := rk_of_nonunit _ h0; rw [Multiset.sum_zero, Multiset.card_zero] at this; omega
  by_cases hym : IsMulti (Φ.symm cu).1
  · obtain ⟨E, hE, hyE⟩ := partner_three v _ hym ψ
    rcases merge_EE hcov hx hyE with ⟨c, hxn⟩ | ⟨c, d, hxn⟩
    · obtain ⟨e1, e2, rfl⟩ := Multiset.card_eq_two.mp hE
      by_cases hce : c = e1 ∨ c = e2
      · by_cases h12 : e1 = e2
        · -- `x̄ = {e³, e²}`: one atom
          subst h12
          have hc : c = e1 := by rcases hce with h | h <;> exact h
          subst hc
          have := V1 [{Multiset.replicate 2 c}] (fun z hz => by
            refine List.mem_singleton.mpr (rank_one_all_pow (fun F hF => ?_) z hz)
            rw [hxn] at hF
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
            rcases hF with rfl | rfl <;> rfl)
          simp at this
        · rcases hce with rfl | rfl
          · refine ⟨e2, c, Ne.symm h12, Or.inr ?_⟩
            rw [hxn, Multiset.pair_comm]
            congr 1
            · exact Multiset.pair_comm _ _
            · congr 1; exact perm_abb.symm
          · refine ⟨e1, c, h12, Or.inr ?_⟩
            rw [hxn, Multiset.pair_comm]
            congr 1
            congr 1
            simp only [Multiset.insert_eq_cons]
            exact Multiset.cons_swap _ _ _
      · push Not at hce
        by_cases h12 : e1 = e2
        · subst h12
          exact ⟨c, e1, hce.1, Or.inl (by rw [hxn]; exact Multiset.pair_comm _ _)⟩
        · -- three atoms
          have := V1' [{{e1, e2}}, {{c, e1}}, {{c, e2}}]
            (by
              intro N hN
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
              rcases hN with rfl | rfl | rfl
              · exact exists_pair_le x (by simp) (by rw [hxn]; simp) le_rfl
              · exact exists_pair_le x (by simp) (F := c ::ₘ {e1, e2}) (by rw [hxn]; simp)
                  (Multiset.cons_le_cons c (Multiset.singleton_le.mpr (by simp)))
              · exact exists_pair_le x (by simp) (F := c ::ₘ {e1, e2}) (by rw [hxn]; simp)
                  (Multiset.cons_le_cons c (Multiset.singleton_le.mpr (by simp))))
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true, Multiset.singleton_inj]
              refine ⟨⟨fun e => hce.2 ?_, fun e => hce.1 ?_⟩, fun e => h12 (pair_inj_left e), not_false⟩
              · rw [Multiset.pair_comm c e1] at e; exact (pair_inj_left e).symm
              · exact (pair_inj_right e).symm)
          simp at this
    · -- `x̄ = {cd, E, E}`: two elements of rank two
      have hb : ∀ F ∈ nonunit x.blocks, F.card = 2 := fun F hF => by
        rw [hxn] at hF
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
        rcases hF with rfl | rfl | rfl <;> simp [hE]
      have := V2 [{E, E}, {{c, d}, E}] (fun z hz => by
        have := rank_two_three_pairs hxn hb z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h <;> simp [h])
      simp at this
  · -- `y` simple: `y = ⟨g³⟩`
    have hc1 : (nonunit (Φ.symm cu).1.blocks).card = 1 := by
      unfold IsMulti at hym; have := Multiset.card_pos.mpr hy0; omega
    obtain ⟨G, hG⟩ := Multiset.card_eq_one.mp hc1
    have hG2 : 2 ≤ G.card := nonunit_two _ G (by rw [hG]; simp)
    obtain ⟨eG⟩ := iic_simple_iso _ hG2 hG
    have hsh := shape_eq_of_iso (Multiset.replicate 3 v) G (by simp) (ψ.symm.trans eG)
    obtain ⟨g, rfl⟩ := eq_replicate_of_shape v (by omega) hsh
    obtain ⟨c, d, hxn⟩ := merge_G hcov hx hG
    have hxn' : nonunit x.blocks = {{c, d}, {g, g, g}} := hxn
    have := V2 [{{g, g, g}}, {{c, d}, {g, g}}] (fun z hz => by
      have := rank_two_DT (by simp) hxn' z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with h | h | h | h <;> simp [h])
    simp at this

end p31

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section p41

variable {α β : Type*}

theorem nonunit_PQE [DecidableEq α] {P Q E : Multiset α} {R : Multiset (Multiset α)}
    (hE : 2 ≤ E.card) (hR : ∀ C ∈ R, C.card = 1) :
    nonunit (P ::ₘ Q ::ₘ E ::ₘ R) = E ::ₘ nonunit {P, Q} := by
  have hnuR : nonunit R = 0 := by
    unfold nonunit
    rw [Multiset.filter_eq_nil]
    intro C hC; have := hR C hC; omega
  rw [nonunit_cons, nonunit_cons, nonunit_cons, if_pos hE, hnuR]
  simp only [nonunit, Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
  split_ifs <;> simp only [← Multiset.singleton_add, add_zero, zero_add] <;> abel

/-- **Lower covers of an element with two non-unit blocks** (both written in one colouring). -/
theorem coatoms_mem2 [DecidableEq α] {k : ℕ} {g : Fin k → α} {s : Multiset α}
    {x : MultisetPartition s} {G1 G2 : Multiset (Fin k)} {R : Multiset (Multiset α)}
    (hx : x.blocks = G1.map g ::ₘ G2.map g ::ₘ R) (h1 : 2 ≤ G1.card) (h2 : 2 ≤ G2.card)
    (hR : ∀ C ∈ R, C.card = 1) (Half1 Half2 : List (Multiset (Fin k)))
    (hH1 : ∀ P₀ ∈ G1.powerset, P₀ ≠ 0 → P₀ ≠ G1 → P₀ ∈ Half1 ∨ G1 - P₀ ∈ Half1)
    (hH2 : ∀ P₀ ∈ G2.powerset, P₀ ≠ 0 → P₀ ≠ G2 → P₀ ∈ Half2 ∨ G2 - P₀ ∈ Half2)
    (z : Set.Iic x) (hx1 : 1 ≤ rk x) (hz : rk z.1 = rk x - 1) :
    nonunit z.1.blocks ∈
      Half1.map (fun P₀ => G2.map g ::ₘ nonunit {P₀.map g, (G1 - P₀).map g}) ++
      Half2.map (fun P₀ => G1.map g ::ₘ nonunit {P₀.map g, (G2 - P₀).map g}) := by
  obtain ⟨P, Q, R', hP, hQ, hzb, hxb⟩ := (covBy_iff_split z.1 x).mp (covBy_of_rk z.2 hx1 hz)
  have hP1 : 1 ≤ P.card := Multiset.card_pos.mpr hP
  have hQ1 : 1 ≤ Q.card := Multiset.card_pos.mpr hQ
  have hmem : P + Q ∈ x.blocks := by rw [hxb]; exact Multiset.mem_cons_self _ _
  have hR' : R' = x.blocks.erase (P + Q) := by rw [hxb, Multiset.erase_cons_head]
  rw [hx] at hmem hR'
  simp only [Multiset.mem_cons] at hmem
  have half : ∀ (G₀ : Multiset (Fin k)) (Half : List (Multiset (Fin k)))
      (hH : ∀ P₀ ∈ G₀.powerset, P₀ ≠ 0 → P₀ ≠ G₀ → P₀ ∈ Half ∨ G₀ - P₀ ∈ Half)
      (E : Multiset α), P + Q = G₀.map g →
      E ::ₘ nonunit {P, Q} ∈ Half.map (fun P₀ => E ::ₘ nonunit {P₀.map g, (G₀ - P₀).map g}) := by
    intro G₀ Half hH E e
    obtain ⟨P₀, hle, rfl, rfl⟩ := split_map e
    have hP0 : P₀ ≠ 0 := fun h0 => hP (by rw [h0]; rfl)
    have hQ0 : P₀ ≠ G₀ := fun h0 => hQ (by rw [h0, tsub_self]; rfl)
    rcases hH P₀ (Multiset.mem_powerset.mpr hle) hP0 hQ0 with hm | hm
    · exact List.mem_map.mpr ⟨P₀, hm, rfl⟩
    · refine List.mem_map.mpr ⟨G₀ - P₀, hm, ?_⟩
      rw [tsub_tsub_cancel_of_le hle, Multiset.pair_comm]
  rcases hmem with e | e | e
  · rw [hR', e, Multiset.erase_cons_head] at hzb
    rw [hzb, nonunit_PQE (by simpa using h2) hR]
    exact List.mem_append_left _ (half G1 Half1 hH1 _ e)
  · rw [hR', e, Multiset.cons_swap (G1.map g) (G2.map g), Multiset.erase_cons_head] at hzb
    rw [hzb, nonunit_PQE (by simpa using h1) hR]
    exact List.mem_append_right _ (half G2 Half2 hH2 _ e)
  · have := hR _ e
    rw [Multiset.card_add] at this; omega

theorem nonunit_PQEF [DecidableEq α] {P Q E F : Multiset α} {R : Multiset (Multiset α)}
    (hE : 2 ≤ E.card) (hF : 2 ≤ F.card) (hR : ∀ C ∈ R, C.card = 1) :
    nonunit (P ::ₘ Q ::ₘ E ::ₘ F ::ₘ R) = E ::ₘ F ::ₘ nonunit {P, Q} := by
  have hnuR : nonunit R = 0 := by
    unfold nonunit
    rw [Multiset.filter_eq_nil]
    intro C hC; have := hR C hC; omega
  rw [nonunit_cons, nonunit_cons, nonunit_cons, nonunit_cons, if_pos hE, if_pos hF, hnuR]
  simp only [nonunit, Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
  split_ifs <;> simp only [← Multiset.singleton_add, add_zero, zero_add] <;> abel

/-- **Lower covers of an element with three non-unit blocks.** -/
theorem coatoms_mem3 [DecidableEq α] {k : ℕ} {g : Fin k → α} {s : Multiset α}
    {x : MultisetPartition s} {G1 G2 G3 : Multiset (Fin k)} {R : Multiset (Multiset α)}
    (hx : x.blocks = G1.map g ::ₘ G2.map g ::ₘ G3.map g ::ₘ R) (h1 : 2 ≤ G1.card)
    (h2 : 2 ≤ G2.card) (h3 : 2 ≤ G3.card)
    (hR : ∀ C ∈ R, C.card = 1) (Half1 Half2 Half3 : List (Multiset (Fin k)))
    (hH1 : ∀ P₀ ∈ G1.powerset, P₀ ≠ 0 → P₀ ≠ G1 → P₀ ∈ Half1 ∨ G1 - P₀ ∈ Half1)
    (hH2 : ∀ P₀ ∈ G2.powerset, P₀ ≠ 0 → P₀ ≠ G2 → P₀ ∈ Half2 ∨ G2 - P₀ ∈ Half2)
    (hH3 : ∀ P₀ ∈ G3.powerset, P₀ ≠ 0 → P₀ ≠ G3 → P₀ ∈ Half3 ∨ G3 - P₀ ∈ Half3)
    (z : Set.Iic x) (hx1 : 1 ≤ rk x) (hz : rk z.1 = rk x - 1) :
    nonunit z.1.blocks ∈
      Half1.map (fun P₀ => G2.map g ::ₘ G3.map g ::ₘ nonunit {P₀.map g, (G1 - P₀).map g}) ++
      Half2.map (fun P₀ => G1.map g ::ₘ G3.map g ::ₘ nonunit {P₀.map g, (G2 - P₀).map g}) ++
      Half3.map (fun P₀ => G1.map g ::ₘ G2.map g ::ₘ nonunit {P₀.map g, (G3 - P₀).map g}) := by
  obtain ⟨P, Q, R', hP, hQ, hzb, hxb⟩ := (covBy_iff_split z.1 x).mp (covBy_of_rk z.2 hx1 hz)
  have hP1 : 1 ≤ P.card := Multiset.card_pos.mpr hP
  have hQ1 : 1 ≤ Q.card := Multiset.card_pos.mpr hQ
  have hmem : P + Q ∈ x.blocks := by rw [hxb]; exact Multiset.mem_cons_self _ _
  have hR' : R' = x.blocks.erase (P + Q) := by rw [hxb, Multiset.erase_cons_head]
  rw [hx] at hmem hR'
  simp only [Multiset.mem_cons] at hmem
  have half : ∀ (G₀ : Multiset (Fin k)) (Half : List (Multiset (Fin k)))
      (hH : ∀ P₀ ∈ G₀.powerset, P₀ ≠ 0 → P₀ ≠ G₀ → P₀ ∈ Half ∨ G₀ - P₀ ∈ Half)
      (E F : Multiset α), P + Q = G₀.map g →
      E ::ₘ F ::ₘ nonunit {P, Q} ∈
        Half.map (fun P₀ => E ::ₘ F ::ₘ nonunit {P₀.map g, (G₀ - P₀).map g}) := by
    intro G₀ Half hH E F e
    obtain ⟨P₀, hle, rfl, rfl⟩ := split_map e
    have hP0 : P₀ ≠ 0 := fun h0 => hP (by rw [h0]; rfl)
    have hQ0 : P₀ ≠ G₀ := fun h0 => hQ (by rw [h0, tsub_self]; rfl)
    rcases hH P₀ (Multiset.mem_powerset.mpr hle) hP0 hQ0 with hm | hm
    · exact List.mem_map.mpr ⟨P₀, hm, rfl⟩
    · refine List.mem_map.mpr ⟨G₀ - P₀, hm, ?_⟩
      rw [tsub_tsub_cancel_of_le hle, Multiset.pair_comm]
  rcases hmem with e | e | e | e
  · rw [hR', e, Multiset.erase_cons_head] at hzb
    rw [hzb, nonunit_PQEF (by simpa using h2) (by simpa using h3) hR]
    exact List.mem_append_left _ (List.mem_append_left _ (half G1 Half1 hH1 _ _ e))
  · rw [hR', e, Multiset.cons_swap (G1.map g) (G2.map g), Multiset.erase_cons_head] at hzb
    rw [hzb, nonunit_PQEF (by simpa using h1) (by simpa using h3) hR]
    exact List.mem_append_left _ (List.mem_append_right _ (half G2 Half2 hH2 _ _ e))
  · rw [hR', e, Multiset.cons_swap (G2.map g) (G3.map g), Multiset.cons_swap (G1.map g) (G3.map g),
      Multiset.erase_cons_head] at hzb
    rw [hzb, nonunit_PQEF (by simpa using h1) (by simpa using h2) hR]
    exact List.mem_append_right _ (half G3 Half3 hH3 _ _ e)
  · have := hR _ e
    rw [Multiset.card_add] at this; omega

theorem blocks_of_nonunit [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
    {N : Multiset (Multiset α)} (h : nonunit x.blocks = N) :
    x.blocks = N + singletons (s - (nonunit x.blocks).sum) := by
  conv_lhs => rw [nonunit_add_units x]
  rw [h]

/-- `⟨D, g⁴⟩` (`D` a pair) has three coatoms. -/
theorem coatoms_D4 [DecidableEq α] {s : Multiset α} {x : MultisetPartition s} {D : Multiset α}
    {g : α} {R : Multiset (Multiset α)} (hx : x.blocks = D ::ₘ Multiset.replicate 4 g ::ₘ R)
    (hD : D.card = 2) (hR : ∀ C ∈ R, C.card = 1) (z : Set.Iic x) (h1 : 1 ≤ rk x)
    (hz : rk z.1 = rk x - 1) :
    nonunit z.1.blocks ∈ ({({0, 0, 0, 0} : Multiset (Fin 1)).map (fun _ => g)} :
      Multiset (Multiset α)) :: [{0}, {0, 0}].map (fun P₀ : Multiset (Fin 1) =>
        D ::ₘ nonunit {P₀.map (fun _ => g), (({0, 0, 0, 0} : Multiset (Fin 1)) - P₀).map (fun _ => g)}) :=
  coatoms_mem (G₀ := ({0, 0, 0, 0} : Multiset (Fin 1))) (g := fun _ => g) hx hD (by decide) hR
    [{0}, {0, 0}] (by decide) z h1 hz

/-- **Partners of `(4,1)`** (paper 5, Theorem 4.1): `⟨q², pq³⟩`. -/
theorem partner_41 [DecidableEq α] [DecidableEq β] {u v : β} (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) :
    ∃ p q : α, p ≠ q ∧ nonunit x.blocks = {{q, q}, {p, q, q, q}} := by
  have hf := inj2 huv
  have hB0 : ({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v] ≠ 0 := by simp
  have hrx : rk x = 4 := by rw [rk_top_of_iso hB0 Φ]; rfl
  have V3 : ∀ L : List (Multiset (Multiset α)),
      (∀ z : Set.Iic x, rk z.1 = 3 → nonunit z.1.blocks ∈ L) → 4 ≤ L.length := fun L hL =>
    enc_count hf Φ 3 [{{1, 1, 1, 1}}, {{0, 1, 1, 1}}, {{1, 1}, {0, 1, 1}}, {{0, 1}, {1, 1, 1}}]
      (by decide) (by decide) L hL
  have hxm : 2 ≤ (nonunit x.blocks).card := hx
  have hR1 : ∀ C ∈ singletons (s - (nonunit x.blocks).sum), C.card = 1 := by
    intro C hC; obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hC; simp
  have hxb := nonunit_add_units x
  -- the form `⟨D, g⁴⟩` is excluded
  have noD4 : ∀ (D : Multiset α) (g : α), D.card = 2 →
      nonunit x.blocks = {D, Multiset.replicate 4 g} → False := by
    intro D g hD h
    have hb := blocks_of_nonunit h
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add] at hb
    have := V3 _ (fun z hz => coatoms_D4 hb hD hR1 z (by omega) (by omega))
    simp at this
  -- the coatom `⟨v⁴⟩` and its image
  have hle4 : Multiset.replicate 4 v ≤ ({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v] :=
    show ({1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v] ≤ _ from Multiset.map_le_map (by decide)
  obtain ⟨cu, hcu, -⟩ := exists_elem_le (oneBlock _ hB0) {Multiset.replicate 4 v} (by simp)
    (by rw [nonunit_oneBlock hB0 (by simp)]; exact pack_single_of_le (Multiset.mem_singleton_self _) hle4)
  have hry : rk (Φ.symm cu).1 = 3 := by rw [rk_iso_symm, rk_of_nonunit cu hcu]; simp
  have hcov : (Φ.symm cu).1 ⋖ x := covBy_of_rk (Φ.symm cu).2 (by omega) (by omega)
  obtain ⟨e4⟩ := iic_simple_iso cu (by simp) hcu
  let ψ : Set.Iic (Φ.symm cu).1 ≃o MultisetPartition (Multiset.replicate 4 v) :=
    (iicIic (Φ.symm cu)).symm.trans ((iicRestrict Φ.symm cu).symm.trans e4)
  have hy0 : nonunit (Φ.symm cu).1.blocks ≠ 0 := fun h0 => by
    have := rk_of_nonunit _ h0; rw [Multiset.sum_zero, Multiset.card_zero] at this; omega
  by_cases hym : IsMulti (Φ.symm cu).1
  · obtain ⟨g, hg⟩ := partner_four v _ hym ψ
    obtain ⟨nR, ⟨P, Q, hP, hQ, hyn, hxn⟩ | ⟨P, c, hP, hyn, hxn⟩ | ⟨c, d, hyn, hxn⟩⟩ :=
      merge_cases hcov
    · rw [hg] at hyn
      have := congrArg Multiset.card hyn
      simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
      rw [hxn, Multiset.card_eq_zero.mp (by omega : nR.card = 0)] at hxm
      simp at hxm
    · rw [hg] at hyn
      have hmem : P ∈ ({Multiset.replicate 2 g, Multiset.replicate 3 g} : Multiset (Multiset α)) := by
        rw [hyn]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · -- `x̄ = {c g², g³}`: three coatoms
        rw [Multiset.insert_eq_cons, Multiset.cons_inj_right] at hyn
        rw [← hyn] at hxn
        have e1 : c ::ₘ Multiset.replicate 2 g = ({0, 1, 1} : Multiset (Fin 2)).map ![c, g] := rfl
        have e2 : Multiset.replicate 3 g = ({1, 1, 1} : Multiset (Fin 2)).map ![c, g] := rfl
        rw [e1, e2] at hxn
        have hb := blocks_of_nonunit hxn
        simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add] at hb
        have := V3 _ (fun z hz => coatoms_mem2 (G1 := {0, 1, 1}) (G2 := {1, 1, 1}) hb (by decide)
          (by decide) hR1 [{0}, {1}] [{1}] (by decide) (by decide) z (by omega) (by omega))
        simp at this
      · -- `x̄ = {c g³, g²}`
        rw [Multiset.pair_comm, Multiset.insert_eq_cons, Multiset.cons_inj_right] at hyn
        rw [← hyn] at hxn
        by_cases hcg : c = g
        · subst hcg
          exact (noD4 (Multiset.replicate 2 c) c (by simp)
            (by rw [hxn, cons_replicate]; exact Multiset.pair_comm _ _)).elim
        · exact ⟨c, g, hcg, by rw [hxn]; exact Multiset.pair_comm _ _⟩
    · -- three non-unit blocks `{cd, g², g³}`: three coatoms
      rw [hg] at hyn
      rw [← hyn] at hxn
      have e0 : ({c, d} : Multiset α) = ({0, 1} : Multiset (Fin 3)).map ![c, d, g] := rfl
      have e1 : Multiset.replicate 2 g = ({2, 2} : Multiset (Fin 3)).map ![c, d, g] := rfl
      have e2 : Multiset.replicate 3 g = ({2, 2, 2} : Multiset (Fin 3)).map ![c, d, g] := rfl
      rw [e0, e1, e2] at hxn
      have hb := blocks_of_nonunit hxn
      simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add] at hb
      have := V3 _ (fun z hz => coatoms_mem3 (G1 := {0, 1}) (G2 := {2, 2}) (G3 := {2, 2, 2}) hb
        (by decide) (by decide) (by decide) hR1 [{0}] [{2}] [{2}] (by decide) (by decide)
        (by decide) z (by omega) (by omega))
      simp at this
  · -- `y` simple: `y = ⟨g⁴⟩`
    have hc1 : (nonunit (Φ.symm cu).1.blocks).card = 1 := by
      unfold IsMulti at hym; have := Multiset.card_pos.mpr hy0; omega
    obtain ⟨G, hG⟩ := Multiset.card_eq_one.mp hc1
    have hG2 : 2 ≤ G.card := nonunit_two _ G (by rw [hG]; simp)
    obtain ⟨eG⟩ := iic_simple_iso _ hG2 hG
    have hsh := shape_eq_of_iso (Multiset.replicate 4 v) G (by simp) (ψ.symm.trans eG)
    obtain ⟨g, rfl⟩ := eq_replicate_of_shape v (by omega) hsh
    obtain ⟨c, d, hxn⟩ := merge_G hcov hx hG
    exact (noD4 {c, d} g (by simp) hxn).elim

end p41

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

#print axioms noMulti_22
#print axioms noMulti_211
#print axioms noMulti_32
#print axioms noMulti_311
#print axioms noMulti_5
#print axioms noMulti_51
#print axioms noMulti_42
#print axioms noMulti_411
#print axioms hardS_noMulti
#print axioms theoremC
#print axioms partner_two_one
#print axioms partner_three
#print axioms partner_four
#print axioms partner_31
#print axioms partner_41

end OMA.S_oeis_a369713
