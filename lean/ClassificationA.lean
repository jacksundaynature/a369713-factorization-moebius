import ClassificationC
import ClassificationNormal

/-! # Theorem A of paper 5 (Lemmas 3.3, 6.2, 6.3, 6.4 and Theorem 6.5)

The first part (finite models, signatures, Lemma 6.4 for `t₁`, `t₂`) is copied verbatim from
`ClassificationLocal.lean`, with `merge_cases` renamed `merge_cases_L` (the name is taken in
`ClassificationC`). The hypothesis `Partner41` used there is proved here (`partner41_holds`)
from the `(4,1)` partner list `partner_41` of Theorem C. -/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section finiteModel

variable {α : Type*} [DecidableEq α]

/-- All multisets `G` of non-unit monomials with `G.sum ≤ E`, with repetitions (fuel `n`). -/
def subsF : ℕ → Multiset α → Multiset (Multiset (Multiset α))
  | 0, _ => {0}
  | n + 1, E => 0 ::ₘ (E.powerset.filter (fun D => 2 ≤ D.card)).bind
      (fun D => (subsF n (E - D)).map (D ::ₘ ·))

theorem mem_subsF : ∀ (n : ℕ) (E : Multiset α) (G : Multiset (Multiset α)), G.card ≤ n →
    (∀ D ∈ G, 2 ≤ D.card) → G.sum ≤ E → G ∈ subsF n E := by
  intro n
  induction n with
  | zero =>
    intro E G hc _ _
    rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp hc)]
    exact Multiset.mem_singleton_self _
  | succ n ih =>
    intro E G hc h2 hs
    by_cases hG : G = 0
    · subst hG; exact Multiset.mem_cons_self _ _
    obtain ⟨D, hD⟩ := Multiset.exists_mem_of_ne_zero hG
    have hGe : G = D ::ₘ G.erase D := (Multiset.cons_erase hD).symm
    refine Multiset.mem_cons_of_mem (Multiset.mem_bind.mpr ⟨D, ?_, ?_⟩)
    · have hDs : D ≤ G.sum := Multiset.le_sum_of_mem hD
      exact Multiset.mem_filter.mpr ⟨Multiset.mem_powerset.mpr (hDs.trans hs), h2 D hD⟩
    · refine Multiset.mem_map.mpr ⟨G.erase D, ih _ _ ?_ ?_ ?_, hGe.symm⟩
      · rw [hGe, Multiset.card_cons] at hc; omega
      · exact fun D' hD' => h2 D' (Multiset.mem_of_mem_erase hD')
      · have : G.sum = D + (G.erase D).sum := by
          conv_lhs => rw [hGe]
          rw [Multiset.sum_cons]
        rw [this] at hs
        exact le_tsub_of_add_le_left hs

theorem subsF_sound : ∀ (n : ℕ) (E : Multiset α) (G : Multiset (Multiset α)), G ∈ subsF n E →
    (∀ D ∈ G, 2 ≤ D.card) ∧ G.sum ≤ E := by
  intro n
  induction n with
  | zero =>
    intro E G hG
    rw [Multiset.mem_singleton.mp hG]
    simp
  | succ n ih =>
    intro E G hG
    rcases Multiset.mem_cons.mp hG with rfl | hG
    · simp
    obtain ⟨D, hD, hG⟩ := Multiset.mem_bind.mp hG
    obtain ⟨G', hG', rfl⟩ := Multiset.mem_map.mp hG
    obtain ⟨hDE, hD2⟩ := Multiset.mem_filter.mp hD
    obtain ⟨h1, h2⟩ := ih _ _ hG'
    refine ⟨fun D' hD' => ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hD' with rfl | h
      · exact hD2
      · exact h1 D' h
    · rw [Multiset.sum_cons, add_comm]
      exact (add_le_add_left h2 D).trans
        (tsub_add_cancel_of_le (Multiset.mem_powerset.mp hDE)).le

/-- The non-unit model of `↓W` for `W` given as a list of blocks (with repetitions). -/
def dlF : List (Multiset α) → Multiset (Multiset (Multiset α))
  | [] => {0}
  | E :: l => (subsF E.card E).bind (fun G => (dlF l).map (G + ·))

theorem two_card_le_sum_card {G : Multiset (Multiset α)} (h : ∀ D ∈ G, 2 ≤ D.card) :
    2 * G.card ≤ G.sum.card := by
  induction G using Multiset.induction_on with
  | empty => simp
  | cons D G ih =>
    have h1 := h D (Multiset.mem_cons_self D G)
    have h2 := ih (fun E hE => h E (Multiset.mem_cons_of_mem hE))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
    omega

theorem mem_dlF : ∀ (l : List (Multiset α)) (N : Multiset (Multiset α)), (∀ D ∈ N, 2 ≤ D.card) →
    Pack N (l : Multiset (Multiset α)) → N ∈ dlF l := by
  intro l
  induction l with
  | nil =>
    intro N _ hp
    rw [pack_iff_packL] at hp
    rw [show N = 0 from hp]
    exact Multiset.mem_singleton_self _
  | cons E l ih =>
    intro N h2 hp
    rw [pack_iff_packL] at hp
    obtain ⟨G, hG, hGE, hp'⟩ := hp
    have hGN : G ≤ N := Multiset.mem_powerset.mp hG
    have hG2 : ∀ D ∈ G, 2 ≤ D.card := fun D hD => h2 D (Multiset.mem_of_le hGN hD)
    have hcard : G.card ≤ E.card := by
      have := two_card_le_sum_card hG2
      have := Multiset.card_le_card hGE
      omega
    refine Multiset.mem_bind.mpr ⟨G, mem_subsF _ _ _ hcard hG2 hGE, ?_⟩
    refine Multiset.mem_map.mpr ⟨N - G, ih _ (fun D hD => h2 D (Multiset.mem_of_le
      (Multiset.sub_le_self _ _) hD)) ((pack_iff_packL l _).mpr hp'), ?_⟩
    exact add_tsub_cancel_of_le hGN

theorem dlF_sound : ∀ (l : List (Multiset α)) (N : Multiset (Multiset α)), N ∈ dlF l →
    (∀ D ∈ N, 2 ≤ D.card) ∧ Pack N (l : Multiset (Multiset α)) := by
  intro l
  induction l with
  | nil =>
    intro N hN
    rw [Multiset.mem_singleton.mp hN]
    exact ⟨by simp, (pack_iff_packL [] 0).mpr rfl⟩
  | cons E l ih =>
    intro N hN
    obtain ⟨G, hG, hN⟩ := Multiset.mem_bind.mp hN
    obtain ⟨N', hN', rfl⟩ := Multiset.mem_map.mp hN
    obtain ⟨g1, g2⟩ := subsF_sound _ _ _ hG
    obtain ⟨n1, n2⟩ := ih _ hN'
    refine ⟨fun D hD => ?_, ?_⟩
    · rcases Multiset.mem_add.mp hD with h | h
      · exact g1 D h
      · exact n1 D h
    · rw [pack_iff_packL] at n2 ⊢
      refine ⟨G, Multiset.mem_powerset.mpr (Multiset.le_add_right _ _), g2, ?_⟩
      rwa [add_tsub_cancel_left]

/-- The finite set of non-unit models below `W` (Lemma 2.1: they are the elements of `↓W`). -/
def modelSet (l : List (Multiset α)) : Finset (Multiset (Multiset α)) := (dlF l).toFinset

theorem mem_modelSet {l : List (Multiset α)} {N : Multiset (Multiset α)} :
    N ∈ modelSet l ↔ (∀ D ∈ N, 2 ≤ D.card) ∧ Pack N (l : Multiset (Multiset α)) := by
  unfold modelSet
  rw [Multiset.mem_toFinset]
  exact ⟨dlF_sound l N, fun h => mem_dlF l N h.1 h.2⟩

/-- **The finite model of a lower interval**: `↓x` is in order-preserving bijection with the
finite set of non-unit models below `x̄` (given as a list `l`). -/
theorem model_equiv {s : Multiset α} (x : MultisetPartition s) (l : List (Multiset α))
    (hx : nonunit x.blocks = (l : Multiset (Multiset α))) :
    ∃ g : Set.Iic x ≃ {N // N ∈ modelSet l}, (∀ a b, a ≤ b ↔ Pack (g a).1 (g b).1) ∧
      ∀ a, (g a).1 = nonunit a.1.blocks := by
  have hto : ∀ a : Set.Iic x, nonunit a.1.blocks ∈ modelSet l := by
    intro a
    refine mem_modelSet.mpr ⟨fun D hD => (Multiset.mem_filter.mp hD).2, ?_⟩
    rw [← hx]
    exact (le_iff_pack a.1 x).mp a.2
  have hs : ∀ N : {N // N ∈ modelSet l}, N.1.sum ≤ s := by
    intro N
    have h := (mem_modelSet.mp N.2).2.sum_le
    rw [← hx] at h
    exact h.trans (nonunit_sum_le x)
  let inv : {N // N ∈ modelSet l} → Set.Iic x := fun N =>
    ⟨ofNonunit s N.1 (mem_modelSet.mp N.2).1 (hs N), by
      apply Set.mem_Iic.mpr
      rw [le_iff_pack, nonunit_ofNonunit, hx]
      exact (mem_modelSet.mp N.2).2⟩
  refine ⟨{ toFun := fun a => ⟨nonunit a.1.blocks, hto a⟩
            invFun := inv
            left_inv := fun a => Subtype.ext (eq_of_nonunit_eq (nonunit_ofNonunit s
              (nonunit a.1.blocks) (mem_modelSet.mp (hto a)).1 (hs ⟨_, hto a⟩)))
            right_inv := fun N => Subtype.ext (nonunit_ofNonunit s N.1 (mem_modelSet.mp N.2).1
              (hs N)) }, ?_, fun _ => rfl⟩
  intro a b
  exact le_iff_pack a.1 b.1

end finiteModel

section signatures

variable {T T' : Type*} [Fintype T] [Fintype T'] [DecidableEq T] [DecidableEq T']

/-- Level-one signature: the numbers of elements below and above. -/
def sig1 (R : T → T → Prop) [DecidableRel R] (z : T) : ℕ × ℕ :=
  ((Finset.univ.filter (fun w => R w z)).card, (Finset.univ.filter (fun w => R z w)).card)

/-- Level-two signature: the level-one signature and the multisets of level-one signatures of
the elements below and above. -/
def sig2 (R : T → T → Prop) [DecidableRel R] (z : T) :
    (ℕ × ℕ) × Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ) :=
  (sig1 R z, (Finset.univ.filter (fun w => R w z)).val.map (sig1 R),
    (Finset.univ.filter (fun w => R z w)).val.map (sig1 R))

theorem filter_below_map (R : T → T → Prop) [DecidableRel R] (R' : T' → T' → Prop)
    [DecidableRel R'] (f : T ≃ T') (hf : ∀ a b, R' (f a) (f b) ↔ R a b) (z : T) :
    Finset.univ.filter (fun w => R' w (f z)) =
      (Finset.univ.filter (fun w => R w z)).map f.toEmbedding := by
  ext w'
  obtain ⟨w, rfl⟩ := f.surjective w'
  simp [hf]

theorem filter_above_map (R : T → T → Prop) [DecidableRel R] (R' : T' → T' → Prop)
    [DecidableRel R'] (f : T ≃ T') (hf : ∀ a b, R' (f a) (f b) ↔ R a b) (z : T) :
    Finset.univ.filter (fun w => R' (f z) w) =
      (Finset.univ.filter (fun w => R z w)).map f.toEmbedding := by
  ext w'
  obtain ⟨w, rfl⟩ := f.surjective w'
  simp [hf]

theorem sig1_map (R : T → T → Prop) [DecidableRel R] (R' : T' → T' → Prop) [DecidableRel R']
    (f : T ≃ T') (hf : ∀ a b, R' (f a) (f b) ↔ R a b) (z : T) : sig1 R' (f z) = sig1 R z := by
  unfold sig1
  rw [filter_below_map R R' f hf, filter_above_map R R' f hf, Finset.card_map, Finset.card_map]

theorem sig2_map (R : T → T → Prop) [DecidableRel R] (R' : T' → T' → Prop) [DecidableRel R']
    (f : T ≃ T') (hf : ∀ a b, R' (f a) (f b) ↔ R a b) (z : T) : sig2 R' (f z) = sig2 R z := by
  unfold sig2
  rw [sig1_map R R' f hf, filter_below_map R R' f hf, filter_above_map R R' f hf,
    Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map]
  have : sig1 R' ∘ f.toEmbedding = sig1 R := funext (fun w => sig1_map R R' f hf w)
  rw [this]

end signatures

section concretize

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **Renaming colours, with the correspondence of non-unit blocks.** Only a left inverse on the
colours that occur in `x̄` is needed. -/
theorem iic_iso_map_on (f : α → β) (g : β → α) {s : Multiset α} {t : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition t)
    (hgf : ∀ D ∈ nonunit x.blocks, ∀ a ∈ D, g (f a) = a)
    (hy : nonunit y.blocks = (nonunit x.blocks).map (Multiset.map f)) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y,
      ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map (Multiset.map f) := by
  have hmg : ∀ M : Multiset α, (∀ a ∈ M, g (f a) = a) → (M.map f).map g = M := by
    intro M hM
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id M]
    exact Multiset.map_congr rfl (fun a ha => hM a ha)
  have hsupp : ∀ D, InM x D → ∀ a ∈ D, g (f a) = a := by
    rintro D ⟨h2, B, hB, hDB⟩ a ha
    have hBn : B ∈ nonunit x.blocks :=
      Multiset.mem_filter.mpr ⟨hB, h2.trans (Multiset.card_le_card hDB)⟩
    exact hgf B hBn a (Multiset.mem_of_le hDB ha)
  have hψ : ∀ D, InM x D → InM y (D.map f) := by
    rintro D ⟨h2, B, hB, hDB⟩
    have hBn : B ∈ nonunit x.blocks :=
      Multiset.mem_filter.mpr ⟨hB, h2.trans (Multiset.card_le_card hDB)⟩
    have : B.map f ∈ nonunit y.blocks := by rw [hy]; exact Multiset.mem_map_of_mem _ hBn
    exact ⟨by rw [Multiset.card_map]; exact h2, B.map f, Multiset.mem_of_mem_filter this,
      Multiset.map_le_map hDB⟩
  have hyB : ∀ E, InM y E → ∃ B ∈ nonunit x.blocks, E ≤ B.map f := by
    rintro E ⟨h2, B', hB', hEB⟩
    have : B' ∈ nonunit y.blocks :=
      Multiset.mem_filter.mpr ⟨hB', h2.trans (Multiset.card_le_card hEB)⟩
    rw [hy] at this
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp this
    exact ⟨B, hB, hEB⟩
  have hφ : ∀ E, InM y E → InM x (E.map g) := by
    intro E hE
    obtain ⟨B, hB, hEB⟩ := hyB E hE
    refine ⟨by rw [Multiset.card_map]; exact hE.1, B, Multiset.mem_of_mem_filter hB, ?_⟩
    have := Multiset.map_le_map (f := g) hEB
    rwa [hmg B (hgf B hB)] at this
  have hψφ : ∀ E, InM y E → (E.map g).map f = E := by
    intro E hE
    obtain ⟨B, hB, hEB⟩ := hyB E hE
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id E]
    apply Multiset.map_congr rfl
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hEB hb)
    simp [hgf B hB a ha]
  have ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map (Multiset.map f)).sum ≤ T.map f) := by
    intro T hT G hG
    rw [psum_map_map]
    constructor
    · exact fun h => Multiset.map_le_map h
    · intro h
      have hGs : ∀ a ∈ G.sum, g (f a) = a := by
        intro a ha
        obtain ⟨D, hD, haD⟩ := Multiset.mem_join.mp ha
        exact hsupp D (hG D hD) a haD
      have := Multiset.map_le_map (f := g) h
      rwa [hmg _ hGs, hmg _ (hsupp T hT)] at this
  obtain ⟨Θ, hΘ⟩ := theoremI x y (Multiset.map f) (Multiset.map g) hψ hφ
    (fun D hD => hmg D (hsupp D hD)) hψφ ha hy.symm
  exact ⟨Θ, hΘ⟩

/-- **Concrete model of a lower interval.** If `ȳ` is a finite list `L` of monomials in the
colours `Fin k`, renamed by `F` (with a left inverse on the colours that occur), then `↓y` is
in order-preserving bijection with the finite set `modelSet L`, compatibly with `nonunit`. -/
theorem concretize {k : ℕ} (L : List (Multiset (Fin k))) (F : Fin k → β) (g : β → Fin k)
    (hgf : ∀ D ∈ L, ∀ a ∈ D, g (F a) = a) {t : Multiset β} (y : MultisetPartition t)
    (hy : nonunit y.blocks = (L : Multiset (Multiset (Fin k))).map (Multiset.map F)) :
    ∃ e : Set.Iic y ≃ {N // N ∈ modelSet L}, (∀ a b, a ≤ b ↔ Pack (e a).1 (e b).1) ∧
      ∀ a, nonunit a.1.blocks = (e a).1.map (Multiset.map F) := by
  have hL : ∀ D ∈ (L : Multiset (Multiset (Fin k))), 2 ≤ D.card := by
    intro D hD
    have : D.map F ∈ nonunit y.blocks := by rw [hy]; exact Multiset.mem_map_of_mem _ hD
    have := (Multiset.mem_filter.mp this).2
    rwa [Multiset.card_map] at this
  let x0 := ofNonunit (L : Multiset (Multiset (Fin k))).sum (L : Multiset (Multiset (Fin k))) hL le_rfl
  have hx0 : nonunit x0.blocks = (L : Multiset (Multiset (Fin k))) := nonunit_ofNonunit _ _ _ _
  obtain ⟨Θ, hΘ⟩ := iic_iso_map_on F g x0 y (by rw [hx0]; exact fun D hD => hgf D hD)
    (by rw [hx0]; exact hy)
  obtain ⟨g0, hg0, hg0n⟩ := model_equiv x0 L hx0
  refine ⟨Θ.symm.toEquiv.trans g0, ?_, ?_⟩
  · intro a b
    rw [← Θ.symm.le_iff_le]
    exact hg0 _ _
  · intro a
    have h := hΘ (Θ.symm a)
    rw [OrderIso.apply_symm_apply] at h
    rw [h]
    exact congrArg _ (hg0n _).symm

/-- The canonical representative of the colour class of `i` under `F`. -/
def canonF {k : ℕ} (F : Fin k → β) (i : Fin k) : Fin k :=
  (Finset.univ.filter (fun j => F j = F i)).min' ⟨i, by simp⟩

theorem canonF_mem {k : ℕ} (F : Fin k → β) (i : Fin k) : F (canonF F i) = F i := by
  have := Finset.min'_mem (Finset.univ.filter (fun j => F j = F i)) ⟨i, by simp⟩
  exact (Finset.mem_filter.mp this).2

theorem canonF_le {k : ℕ} (F : Fin k → β) (i : Fin k) : canonF F i ≤ i :=
  Finset.min'_le _ _ (by simp)

theorem canonF_congr {k : ℕ} (F : Fin k → β) {i j : Fin k} (h : F j = F i) :
    canonF F j = canonF F i := by
  unfold canonF
  congr 1
  ext l
  simp [h]

theorem canonF_idem {k : ℕ} (F : Fin k → β) (i : Fin k) : canonF F (canonF F i) = canonF F i :=
  canonF_congr F (canonF_mem F i)

/-- **Concrete model with an arbitrary colouring.** The colouring `F` may identify colours; the
model is then the pattern `L` with colours merged by `canonF F`. -/
theorem concretize_pat {k : ℕ} (Lc : List (Multiset (Fin (k + 1)))) (F : Fin (k + 1) → β)
    {t : Multiset β} (y : MultisetPartition t)
    (hy : nonunit y.blocks = (Lc : Multiset (Multiset (Fin (k + 1)))).map (Multiset.map F)) :
    ∃ e : Set.Iic y ≃ {N // N ∈ modelSet (Lc.map (Multiset.map (canonF F)))},
      (∀ a b, a ≤ b ↔ Pack (e a).1 (e b).1) ∧
      ∀ a, nonunit a.1.blocks = (e a).1.map (Multiset.map F) := by
  classical
  let g : β → Fin (k + 1) := fun b => if h : ∃ i, F i = b then canonF F h.choose else 0
  have hg : ∀ i, g (F (canonF F i)) = canonF F i := by
    intro i
    have h : ∃ j, F j = F (canonF F i) := ⟨_, rfl⟩
    simp only [g, dif_pos h]
    rw [canonF_congr F h.choose_spec, canonF_idem]
  apply concretize _ F g
  · intro D hD a ha
    obtain ⟨D', -, rfl⟩ := List.mem_map.mp hD
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
    exact hg i
  · rw [hy, ← Multiset.map_coe, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro D _
    simp only [Function.comp_apply, Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => by simp [canonF_mem])

/-- Relation of the concrete model. -/
def PR {k : ℕ} (L : List (Multiset (Fin k))) (a b : {N // N ∈ modelSet L}) : Prop := Pack a.1 b.1

instance {k : ℕ} (L : List (Multiset (Fin k))) : DecidableRel (PR L) :=
  fun a b => inferInstanceAs (Decidable (Pack a.1 b.1))

omit [DecidableEq α] [DecidableEq β] in
/-- **Transfer of signatures** along an isomorphism of lower intervals, through concrete
models of both sides. -/
theorem sig2_transfer {k k' : ℕ} {L : List (Multiset (Fin k))} {L' : List (Multiset (Fin k'))}
    {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}
    (ex : Set.Iic x ≃ {N // N ∈ modelSet L}) (hex : ∀ a b, a ≤ b ↔ Pack (ex a).1 (ex b).1)
    (ey : Set.Iic y ≃ {N // N ∈ modelSet L'}) (hey : ∀ a b, a ≤ b ↔ Pack (ey a).1 (ey b).1)
    (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    sig2 (PR L') (ey (Φ z)) = sig2 (PR L) (ex z) ∧
      (modelSet L').card = (modelSet L).card := by
  let G : {N // N ∈ modelSet L} ≃ {N // N ∈ modelSet L'} :=
    ex.symm.trans (Φ.toEquiv.trans ey)
  have hG : ∀ a b, PR L' (G a) (G b) ↔ PR L a b := by
    intro a b
    show Pack (ey (Φ (ex.symm a))).1 (ey (Φ (ex.symm b))).1 ↔ Pack a.1 b.1
    rw [← hey, Φ.le_iff_le, hex]
    simp
  have h1 := sig2_map (PR L) (PR L') G hG (ex z)
  have h2 : G (ex z) = ey (Φ z) := by simp [G]
  refine ⟨h2 ▸ h1, ?_⟩
  have := Fintype.card_congr G
  simpa using this.symm

end concretize

/-! ## Lemma 6.4 for `t₁ = {u³v, u²}` -/

section lemma64

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Theorem C, `(4,1)` partner list, taken as a hypothesis (to be supplied by the `(4,1)` part of
the partner classification): a multi element whose lower interval is `V(a⁴b)` is `{a², a³b}`. -/
def Partner41 (β : Type*) [DecidableEq β] : Prop :=
  ∀ {t : Multiset β} (y : MultisetPartition t), IsMulti y →
    Nonempty (Set.Iic y ≃o MultisetPartition ({0, 0, 0, 0, 1} : Multiset (Fin 2))) →
    ∃ a b : β, a ≠ b ∧ nonunit y.blocks = {{a, a}, {a, a, a, b}}

theorem eq_of_shape41 {D : Multiset β} (h : shape D = {4, 1}) :
    ∃ a b : β, a ≠ b ∧ D = {a, a, a, a, b} := by
  have hc : D.dedup.card = 2 := by
    have := congrArg Multiset.card h
    simpa [shape] using this
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
  have hnd := Multiset.nodup_dedup D
  rw [hab] at hnd
  have hne : a ≠ b := by simpa using hnd
  have ha : a ∈ D := Multiset.mem_dedup.mp (by rw [hab]; simp)
  have hb : b ∈ D := Multiset.mem_dedup.mp (by rw [hab]; simp)
  have hsh : ({D.count a, D.count b} : Multiset ℕ) = {4, 1} := by
    rw [← h]; unfold shape; rw [hab]; simp
  have hma : D.count a ∈ ({4, 1} : Multiset ℕ) := by rw [← hsh]; simp
  have hmb : D.count b ∈ ({4, 1} : Multiset ℕ) := by rw [← hsh]; simp
  have hsum : D.count a + D.count b = 5 := by
    have := congrArg Multiset.sum hsh
    simpa using this
  have hout : ∀ c, c ≠ a → c ≠ b → D.count c = 0 := by
    intro c hca hcb
    apply Multiset.count_eq_zero.mpr
    intro hc
    have : c ∈ D.dedup := Multiset.mem_dedup.mpr hc
    rw [hab] at this
    simp [hca, hcb] at this
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hma hmb
  rcases hma with h4 | h1
  · refine ⟨a, b, hne, Multiset.ext.mpr (fun c => ?_)⟩
    by_cases hca : c = a
    · subst hca; simp [hne, h4]
    by_cases hcb : c = b
    · subst hcb; simp [Ne.symm hne]; omega
    · rw [hout c hca hcb]; simp [hca, hcb, Ne.symm hca, Ne.symm hcb]
  · refine ⟨b, a, Ne.symm hne, Multiset.ext.mpr (fun c => ?_)⟩
    by_cases hca : c = a
    · subst hca; simp [hne, h1]
    by_cases hcb : c = b
    · subst hcb; simp [Ne.symm hne]; omega
    · rw [hout c hca hcb]; simp [hca, hcb, Ne.symm hca, Ne.symm hcb]

/-- A concrete check of signatures gives simplicity of the image. -/
theorem simple_of_check {k k' : ℕ} {L : List (Multiset (Fin k))} {L' : List (Multiset (Fin k'))}
    {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}
    (ex : Set.Iic x ≃ {N // N ∈ modelSet L}) (hex : ∀ a b, a ≤ b ↔ Pack (ex a).1 (ex b).1)
    (ey : Set.Iic y ≃ {N // N ∈ modelSet L'}) (hey : ∀ a b, a ≤ b ↔ Pack (ey a).1 (ey b).1)
    (F' : Fin k' → β) (heyn : ∀ a, nonunit a.1.blocks = (ey a).1.map (Multiset.map F'))
    (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) (p : {N // N ∈ modelSet L}) (hzp : ex z = p)
    (hchk : ∀ r : {N // N ∈ modelSet L'}, sig2 (PR L') r = sig2 (PR L) p → r.1.card = 1) :
    IsSimple (Φ z).1 := by
  have h := (sig2_transfer ex hex ey hey Φ z).1
  rw [hzp] at h
  have := hchk _ h
  unfold IsSimple
  rw [heyn, Multiset.card_map, this]

/-- The lower interval of a top with no non-unit block is a single point. -/
theorem iic_subsingleton {t : Multiset β} (y : MultisetPartition t) (hy : nonunit y.blocks = 0)
    (a b : Set.Iic y) : a = b := by
  have key : ∀ c : Set.Iic y, c.1 = y := by
    intro c
    have hp : Pack (nonunit c.1.blocks) (([] : List (Multiset β)) : Multiset (Multiset β)) := by
      rw [Multiset.coe_nil, ← hy]; exact (le_iff_pack _ _).mp c.2
    have h0 : nonunit c.1.blocks = 0 := (pack_iff_packL _ _).mp hp
    exact eq_of_nonunit_eq (h0.trans hy.symm)
  exact Subtype.ext ((key a).trans (key b).symm)

abbrev Lt1 : List (Multiset (Fin 2)) := [{0, 0}, {0, 0, 0, 1}]
abbrev L41 : List (Multiset (Fin 2)) := [{0, 0, 0, 0, 1}]

/-- The colour renaming `0 ↦ a, 1 ↦ b`. -/
def col2 (a b : β) : Fin 2 → β := ![a, b]
def uncol2 (a : β) (c : β) : Fin 2 := if c = a then 0 else 1

theorem uncol2_col2 {a b : β} (hab : a ≠ b) (i : Fin 2) : uncol2 a (col2 a b i) = i := by
  fin_cases i <;> simp [uncol2, col2, Ne.symm hab]

theorem col2_injective {a b : β} (hab : a ≠ b) : Function.Injective (col2 a b) :=
  Function.LeftInverse.injective (uncol2_col2 hab)

theorem concretize2 (L : List (Multiset (Fin 2))) {a b : β} (hab : a ≠ b) {t : Multiset β}
    (y : MultisetPartition t)
    (hy : nonunit y.blocks = (L : Multiset (Multiset (Fin 2))).map (Multiset.map (col2 a b))) :
    ∃ e : Set.Iic y ≃ {N // N ∈ modelSet L}, (∀ a b, a ≤ b ↔ Pack (e a).1 (e b).1) ∧
      ∀ c, nonunit c.1.blocks = (e c).1.map (Multiset.map (col2 a b)) :=
  concretize L (col2 a b) (uncol2 a) (fun _ _ i _ => uncol2_col2 hab i) y hy

theorem map_col2_inj {a b : β} (hab : a ≠ b) {N N' : Multiset (Multiset (Fin 2))}
    (h : N.map (Multiset.map (col2 a b)) = N'.map (Multiset.map (col2 a b))) : N = N' :=
  Multiset.map_injective (Multiset.map_injective (col2_injective hab)) h

set_option maxRecDepth 100000 in
theorem check_t1_u2v : ∀ r : {N // N ∈ modelSet Lt1},
    sig2 (PR Lt1) r = sig2 (PR Lt1) ⟨{{0, 0, 1}}, by decide⟩ → r.1.card = 1 := by decide

set_option maxRecDepth 100000 in
theorem check_t1_u3v : ∀ r : {N // N ∈ modelSet Lt1},
    sig2 (PR Lt1) r = sig2 (PR Lt1) ⟨{{0, 0, 0, 1}}, by decide⟩ → r.1.card = 1 := by decide

set_option maxRecDepth 100000 in
theorem check_t1_u2v' : ∀ r : {N // N ∈ modelSet L41},
    sig2 (PR L41) r = sig2 (PR Lt1) ⟨{{0, 0, 1}}, by decide⟩ → r.1.card = 1 := by decide

theorem shape_41 : shape ({0, 0, 0, 0, 1} : Multiset (Fin 2)) = {4, 1} := by decide

/-- The partners of `V(a⁴b)`: `{a², a³b}` (Theorem C, hypothesis `Partner41`) or `{a⁴b}`
(shape of a simple partner, Theorem A); the bottom is excluded by counting. -/
theorem partners41 (hP : Partner41 β) {t : Multiset β} (y : MultisetPartition t)
    (Ψ : Set.Iic y ≃o MultisetPartition ({0, 0, 0, 0, 1} : Multiset (Fin 2))) :
    (∃ a b, a ≠ b ∧ nonunit y.blocks = {{a, a}, {a, a, a, b}}) ∨
      (∃ a b, a ≠ b ∧ nonunit y.blocks = {{a, a, a, a, b}}) := by
  rcases Nat.lt_or_ge (nonunit y.blocks).card 2 with hlt | hge
  · rcases Nat.lt_or_ge (nonunit y.blocks).card 1 with h0 | h1
    · exfalso
      have hy0 : nonunit y.blocks = 0 := Multiset.card_eq_zero.mp (by omega)
      have h := Ψ.symm.injective (iic_subsingleton y hy0 (Ψ.symm (botP _))
        (Ψ.symm (oneBlock _ (by decide))))
      have := congrArg (fun p : MultisetPartition ({0, 0, 0, 0, 1} : Multiset (Fin 2)) =>
        p.blocks.card) h
      simp [botP, oneBlock, singletons] at this
    · obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp (show (nonunit y.blocks).card = 1 by omega)
      have hD2 : 2 ≤ D.card := two_le_of_nonunit y D (by rw [hD]; simp)
      obtain ⟨E2⟩ := iic_simple_iso y hD2 hD
      have hsh := shape_eq_of_iso ({0, 0, 0, 0, 1} : Multiset (Fin 2)) D (by decide)
        (Ψ.symm.trans E2)
      rw [shape_41] at hsh
      obtain ⟨a, b, hab, rfl⟩ := eq_of_shape41 hsh.symm
      exact Or.inr ⟨a, b, hab, hD⟩
  · exact Or.inl (hP y hge ⟨Ψ⟩)

/-- The partners of `↓{u²,u³v}`: by rule R2 it is `V(u⁴v)`. -/
theorem partners_t1 (hP : Partner41 β) (u v : α) (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : nonunit x.blocks = {{u, u}, {u, u, u, v}}) {t : Multiset β}
    (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) :
    (∃ a b, a ≠ b ∧ nonunit y.blocks = {{a, a}, {a, a, a, b}}) ∨
      (∃ a b, a ≠ b ∧ nonunit y.blocks = {{a, a, a, a, b}}) := by
  let B : Multiset α := ({0, 0, 0, 0, 1} : Multiset (Fin 2)).map (col2 u v)
  have hB : B = tb u v 4 1 := by simp [B, tb, col2, Multiset.replicate_succ]
  have hB2 : 2 ≤ B.card := by simp [B]
  have hB0 : B ≠ 0 := ne_zero_of_two_le hB2
  obtain ⟨E1⟩ := nStep_iic_iso (NStep.r2 u v 4 1 (Or.inr rfl) le_rfl (Or.inr huv) 0 (by simp))
    (oneBlock B hB0) x (by rw [nonunit_oneBlock hB0 hB2, hB]; rfl)
    (by rw [hx]; simp [tb, Multiset.replicate_succ])
  obtain ⟨M⟩ := multisetPartition_map_iso ({0, 0, 0, 0, 1} : Multiset (Fin 2)) (col2 u v)
    (fun i _ j _ h => col2_injective huv h)
  exact partners41 hP y (Φ.symm.trans (E1.symm.trans ((iicOneBlockIso B hB0).trans M.symm)))

/-- **Lemma 6.4 for `t₁ = {u³v, u²}`.** Under an isomorphism `↓t₁ ≅ ↓y`, the element `{u²v}`
goes to a simple element, and `{u³v}` goes to a simple element unless `ȳ = {a⁴b}`. -/
theorem lemma64_t1 (hP : Partner41 β) (u v : α) (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : nonunit x.blocks = {{u, u}, {u, u, u, v}}) {t : Multiset β}
    (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    (nonunit z.1.blocks = {{u, u, v}} → IsSimple (Φ z).1) ∧
      (nonunit z.1.blocks = {{u, u, u, v}} →
        IsSimple (Φ z).1 ∨ ∃ a b, a ≠ b ∧ nonunit y.blocks = {{a, a, a, a, b}}) := by
  obtain ⟨ex, hex, hexn⟩ := concretize2 Lt1 huv x (by rw [hx]; simp [col2] <;> rfl)
  have hz : ∀ N : Multiset (Multiset (Fin 2)), nonunit z.1.blocks = N.map (Multiset.map (col2 u v)) →
      (ex z).1 = N := fun N h => map_col2_inj huv ((hexn z).symm.trans h)
  rcases partners_t1 hP u v huv x hx y Φ with ⟨a, b, hab, hy⟩ | ⟨a, b, hab, hy⟩
  · obtain ⟨ey, hey, heyn⟩ := concretize2 Lt1 hab y (by rw [hy]; simp [col2] <;> rfl)
    refine ⟨fun h => ?_, fun h => Or.inl ?_⟩
    · exact simple_of_check ex hex ey hey _ heyn Φ z _
        (Subtype.ext (hz {{0, 0, 1}} (by rw [h]; simp [col2] <;> rfl))) check_t1_u2v
    · exact simple_of_check ex hex ey hey _ heyn Φ z _
        (Subtype.ext (hz {{0, 0, 0, 1}} (by rw [h]; simp [col2] <;> rfl))) check_t1_u3v
  · obtain ⟨ey, hey, heyn⟩ := concretize2 L41 hab y (by rw [hy]; simp [col2] <;> rfl)
    refine ⟨fun h => ?_, fun _ => Or.inr ⟨a, b, hab, hy⟩⟩
    exact simple_of_check ex hex ey hey _ heyn Φ z _
      (Subtype.ext (hz {{0, 0, 1}} (by rw [h]; simp [col2] <;> rfl))) check_t1_u2v'

abbrev Lt2 : List (Multiset (Fin 2)) := [{0, 0}, {0, 0, 0, 0, 1}]

set_option maxRecDepth 100000 in
theorem card_Lt2 : (modelSet Lt2).card = 20 := by decide

set_option maxRecDepth 100000 in
theorem check_t2_cover : ∀ r : {N // N ∈ modelSet Lt2},
    Pack ({{0, 0, 0, 0, 1}} : Multiset (Multiset (Fin 2))) r.1 →
      r.1 = {{0, 0, 0, 0, 1}} ∨ r.1 = (Lt2 : Multiset (Multiset (Fin 2))) := by decide

set_option maxRecDepth 100000 in
def c2M : {N // N ∈ modelSet Lt2} := ⟨{{0, 0, 0, 0, 1}}, by decide⟩
set_option maxRecDepth 100000 in
def p2M : {N // N ∈ modelSet Lt2} := ⟨{{0, 0, 1}}, by decide⟩

/-- The checks for the upper covers of `w = {a², a³b}` (must be impossible). -/
def CheckM {k : ℕ} (L : List (Multiset (Fin k))) : Prop :=
  (modelSet L).card ≠ 20 ∨ ∀ r : {N // N ∈ modelSet L},
    sig2 (PR L) r = sig2 (PR Lt2) c2M → r.1.card = 1

/-- The checks for the upper covers of `w = {a⁴b}`. -/
def CheckS {k : ℕ} (L : List (Multiset (Fin k))) : Prop :=
  (modelSet L).card ≠ 20 ∨ ∀ r : {N // N ∈ modelSet L},
    sig2 (PR L) r = sig2 (PR Lt2) p2M → r.1.card = 1

instance {k : ℕ} (L : List (Multiset (Fin k))) : Decidable (CheckM L) := by
  unfold CheckM; infer_instance
instance {k : ℕ} (L : List (Multiset (Fin k))) : Decidable (CheckS L) := by
  unfold CheckS; infer_instance

set_option maxRecDepth 100000 in
theorem checkM_i : CheckM ([{0, 0, 0, 0, 0, 1}] : List (Multiset (Fin 2))) := by decide

set_option maxRecDepth 100000 in
theorem checkM_iiA : ∀ i : Fin 3,
    CheckM (([{2, 0, 0}, {0, 0, 0, 1}] : List (Multiset (Fin 3))).map
      (Multiset.map ![0, 1, i])) := by decide

set_option maxRecDepth 100000 in
theorem checkM_iiB : ∀ i : Fin 3,
    CheckM (([{2, 0, 0, 0, 1}, {0, 0}] : List (Multiset (Fin 3))).map
      (Multiset.map ![0, 1, i])) := by decide

set_option maxRecDepth 100000 in
theorem checkM_iii : ∀ i j : Fin 4,
    CheckM (([{2, 3}, {0, 0}, {0, 0, 0, 1}] : List (Multiset (Fin 4))).map
      (Multiset.map ![0, 1, i, j])) := by decide

set_option maxRecDepth 100000 in
theorem checkS_ii : ∀ i : Fin 3,
    CheckS (([{2, 0, 0, 0, 0, 1}] : List (Multiset (Fin 3))).map
      (Multiset.map ![0, 1, i])) := by decide

set_option maxRecDepth 100000 in
theorem checkS_iii : ∀ i j : Fin 4,
    CheckS (([{2, 3}, {0, 0, 0, 0, 1}] : List (Multiset (Fin 4))).map
      (Multiset.map ![0, 1, i, j])) := by decide

/-! ## Lemma 6.4 for `t₂ = {u⁴v, u²}` -/

/-- An upper cover merges two blocks: the three forms of `ȳ` from `w̄`. -/
theorem merge_cases_L {t : Multiset β} {w y : MultisetPartition t} (h : w ⋖ y) :
    (∃ P Q N, nonunit w.blocks = P ::ₘ Q ::ₘ N ∧ nonunit y.blocks = (P + Q) ::ₘ N) ∨
      (∃ P d N, nonunit w.blocks = P ::ₘ N ∧ nonunit y.blocks = (d ::ₘ P) ::ₘ N) ∨
      (∃ c d, nonunit y.blocks = {c, d} ::ₘ nonunit w.blocks) := by
  obtain ⟨P, Q, R, hP, hQ, hw, hy⟩ := (covBy_iff_split w y).mp h
  have hP1 : 1 ≤ P.card := Multiset.card_pos.mpr hP
  have hQ1 : 1 ≤ Q.card := Multiset.card_pos.mpr hQ
  have hPQ : 2 ≤ (P + Q).card := by rw [Multiset.card_add]; omega
  have hyn : nonunit y.blocks = (P + Q) ::ₘ nonunit R := by
    unfold nonunit; rw [hy, Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hPQ]
  by_cases hP2 : 2 ≤ P.card <;> by_cases hQ2 : 2 ≤ Q.card
  · left
    refine ⟨P, Q, nonunit R, ?_, hyn⟩
    unfold nonunit; rw [hw, Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hP2, Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hQ2]
  · right; left
    obtain ⟨d, rfl⟩ := Multiset.card_eq_one.mp (show Q.card = 1 by omega)
    refine ⟨P, d, nonunit R, ?_, by rw [hyn, add_comm, Multiset.singleton_add]⟩
    unfold nonunit
    rw [hw, Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hP2, Multiset.filter_cons_of_neg (p := fun D : Multiset β => 2 ≤ D.card) _ hQ2]
  · right; left
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (show P.card = 1 by omega)
    refine ⟨Q, c, nonunit R, ?_, by rw [hyn, Multiset.singleton_add]⟩
    unfold nonunit
    rw [hw, Multiset.filter_cons_of_neg (p := fun D : Multiset β => 2 ≤ D.card) _ hP2, Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hQ2]
  · right; right
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (show P.card = 1 by omega)
    obtain ⟨d, rfl⟩ := Multiset.card_eq_one.mp (show Q.card = 1 by omega)
    refine ⟨c, d, ?_⟩
    rw [hyn]
    unfold nonunit
    rw [hw, Multiset.filter_cons_of_neg (p := fun D : Multiset β => 2 ≤ D.card) _ hP2,
      Multiset.filter_cons_of_neg (p := fun D : Multiset β => 2 ≤ D.card) _ hQ2,
      Multiset.singleton_add]
    rfl

theorem canon01 {k : ℕ} (F : Fin (k + 2) → β) (h : F 0 ≠ F 1) :
    canonF F 0 = 0 ∧ canonF F 1 = 1 := by
  have h0 : canonF F 0 = 0 := Fin.ext (by have := canonF_le F 0; rw [Fin.le_def] at this; simp at this ⊢; omega)
  refine ⟨h0, Fin.ext ?_⟩
  have h1 := canonF_le F 1
  rw [Fin.le_def] at h1
  have hne : canonF F 1 ≠ 0 := by
    intro e
    have := canonF_mem F 1
    rw [e] at this
    exact h this
  have : (canonF F 1).val ≠ 0 := fun e => hne (Fin.ext e)
  simp at h1 ⊢
  omega

theorem conc3 (Lc : List (Multiset (Fin 3))) {a b : β} (d : β) (hab : a ≠ b) {t : Multiset β}
    (y : MultisetPartition t)
    (hy : nonunit y.blocks = (Lc : Multiset (Multiset (Fin 3))).map (Multiset.map ![a, b, d])) :
    ∃ i : Fin 3, ∃ e : Set.Iic y ≃ {N // N ∈ modelSet (Lc.map (Multiset.map ![0, 1, i]))},
      (∀ a b, a ≤ b ↔ Pack (e a).1 (e b).1) ∧
      ∀ c, nonunit c.1.blocks = (e c).1.map (Multiset.map ![a, b, d]) := by
  obtain ⟨e, he, hen⟩ := concretize_pat Lc ![a, b, d] y hy
  obtain ⟨h0, h1⟩ := canon01 ![a, b, d] (by simpa using hab)
  have hc : canonF ![a, b, d] = ![0, 1, canonF ![a, b, d] 2] := by
    funext i; fin_cases i
    · exact h0
    · exact h1
    · rfl
  refine ⟨canonF ![a, b, d] 2, ?_⟩
  rw [← hc]
  exact ⟨e, he, hen⟩

theorem conc4 (Lc : List (Multiset (Fin 4))) {a b : β} (c d : β) (hab : a ≠ b) {t : Multiset β}
    (y : MultisetPartition t)
    (hy : nonunit y.blocks = (Lc : Multiset (Multiset (Fin 4))).map (Multiset.map ![a, b, c, d])) :
    ∃ i j : Fin 4, ∃ e : Set.Iic y ≃ {N // N ∈ modelSet (Lc.map (Multiset.map ![0, 1, i, j]))},
      (∀ a b, a ≤ b ↔ Pack (e a).1 (e b).1) ∧
      ∀ z, nonunit z.1.blocks = (e z).1.map (Multiset.map ![a, b, c, d]) := by
  obtain ⟨e, he, hen⟩ := concretize_pat Lc ![a, b, c, d] y hy
  obtain ⟨h0, h1⟩ := canon01 ![a, b, c, d] (by simpa using hab)
  have hc : canonF ![a, b, c, d] =
      ![0, 1, canonF ![a, b, c, d] 2, canonF ![a, b, c, d] 3] := by
    funext i; fin_cases i
    · exact h0
    · exact h1
    · rfl
    · rfl
  refine ⟨canonF ![a, b, c, d] 2, canonF ![a, b, c, d] 3, ?_⟩
  rw [← hc]
  exact ⟨e, he, hen⟩

theorem contra_M {k' : ℕ} {L' : List (Multiset (Fin k'))} {s : Multiset α} {t : Multiset β}
    {x : MultisetPartition s} {y : MultisetPartition t}
    (ex : Set.Iic x ≃ {N // N ∈ modelSet Lt2}) (hex : ∀ a b, a ≤ b ↔ Pack (ex a).1 (ex b).1)
    (ey : Set.Iic y ≃ {N // N ∈ modelSet L'}) (hey : ∀ a b, a ≤ b ↔ Pack (ey a).1 (ey b).1)
    (F' : Fin k' → β) (heyn : ∀ a, nonunit a.1.blocks = (ey a).1.map (Multiset.map F'))
    (Φ : Set.Iic x ≃o Set.Iic y) (c : Set.Iic x) (hc : ex c = c2M) (hns : ¬ IsSimple (Φ c).1)
    (hchk : CheckM L') : False := by
  rcases hchk with hcard | hsig
  · exact hcard ((sig2_transfer ex hex ey hey Φ c).2.trans card_Lt2)
  · exact hns (simple_of_check ex hex ey hey F' heyn Φ c c2M hc hsig)

theorem use_S {k' : ℕ} {L' : List (Multiset (Fin k'))} {s : Multiset α} {t : Multiset β}
    {x : MultisetPartition s} {y : MultisetPartition t}
    (ex : Set.Iic x ≃ {N // N ∈ modelSet Lt2}) (hex : ∀ a b, a ≤ b ↔ Pack (ex a).1 (ex b).1)
    (ey : Set.Iic y ≃ {N // N ∈ modelSet L'}) (hey : ∀ a b, a ≤ b ↔ Pack (ey a).1 (ey b).1)
    (F' : Fin k' → β) (heyn : ∀ a, nonunit a.1.blocks = (ey a).1.map (Multiset.map F'))
    (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) (hz : ex z = p2M)
    (hchk : CheckS L') : IsSimple (Φ z).1 := by
  rcases hchk with hcard | hsig
  · exact absurd ((sig2_transfer ex hex ey hey Φ z).2.trans card_Lt2) hcard
  · exact simple_of_check ex hex ey hey F' heyn Φ z p2M hz hsig

/-- The top of a lower interval goes to the top. -/
theorem iso_symm_top {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) :
    Φ.symm ⟨y, Set.mem_Iic.mpr le_rfl⟩ = ⟨x, Set.mem_Iic.mpr le_rfl⟩ :=
  le_antisymm (Φ.symm ⟨y, Set.mem_Iic.mpr le_rfl⟩).2
    (by rw [OrderIso.le_symm_apply]; exact (Φ ⟨x, Set.mem_Iic.mpr le_rfl⟩).2)

/-- **Lemma 6.4 for `t₂ = {u⁴v, u²}`.** Under an isomorphism `↓t₂ ≅ ↓y`, the elements `{u⁴v}`
and `{u²v}` go to simple elements. -/
theorem lemma64_t2 (hP : Partner41 β) (u v : α) (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : nonunit x.blocks = {{u, u}, {u, u, u, u, v}}) {t : Multiset β}
    (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    (nonunit z.1.blocks = {{u, u, v}} → IsSimple (Φ z).1) ∧
      (nonunit z.1.blocks = {{u, u, u, u, v}} → IsSimple (Φ z).1) := by
  obtain ⟨ex, hex, hexn⟩ := concretize2 Lt2 huv x (by rw [hx]; simp [col2] <;> rfl)
  have hz : ∀ (z : Set.Iic x) (N : Multiset (Multiset (Fin 2))),
      nonunit z.1.blocks = N.map (Multiset.map (col2 u v)) → (ex z).1 = N :=
    fun z N h => map_col2_inj huv ((hexn z).symm.trans h)
  -- the element `c = {u⁴v}` and its image `w`
  let c : Set.Iic x := ex.symm c2M
  have hcM : ex c = c2M := by simp [c]
  have hcn : nonunit c.1.blocks = {({0, 0, 0, 0, 1} : Multiset (Fin 2)).map (col2 u v)} := by
    rw [hexn, hcM]; simp [c2M]
  have hB2 : 2 ≤ (({0, 0, 0, 0, 1} : Multiset (Fin 2)).map (col2 u v)).card := by simp
  obtain ⟨E⟩ := iic_simple_iso c.1 hB2 hcn
  obtain ⟨M⟩ := multisetPartition_map_iso ({0, 0, 0, 0, 1} : Multiset (Fin 2)) (col2 u v)
    (fun i _ j _ h => col2_injective huv h)
  let Ψw : Set.Iic (Φ c).1 ≃o MultisetPartition ({0, 0, 0, 0, 1} : Multiset (Fin 2)) :=
    (iicIic (Φ c)).symm.trans ((iicRestrict Φ c).symm.trans ((iicIic c).trans (E.trans M.symm)))
  -- `w ⋖ y`
  have htop : ∀ q : Set.Iic x, (ex q).1 = (Lt2 : Multiset (Multiset (Fin 2))) → q = ⟨x, Set.mem_Iic.mpr le_rfl⟩ := by
    intro q hq
    apply ex.injective
    apply Subtype.ext
    rw [hq, hz ⟨x, Set.mem_Iic.mpr le_rfl⟩ (Lt2 : Multiset (Multiset (Fin 2))) (by rw [hx]; simp [col2] <;> rfl)]
  have hcov : (Φ c).1 ⋖ y := by
    have hne : (Φ c).1 ≠ y := by
      intro e
      have h1 : Φ c = ⟨y, Set.mem_Iic.mpr le_rfl⟩ := Subtype.ext e
      have h2 : c = ⟨x, Set.mem_Iic.mpr le_rfl⟩ := by rw [← iso_symm_top Φ, ← h1, OrderIso.symm_apply_apply]
      have h3 := congrArg (fun q : Set.Iic x => (nonunit q.1.blocks).card) h2
      simp only [hcn, hx] at h3
      simp at h3
    refine ⟨lt_of_le_of_ne (Φ c).2 hne, fun c' h1 h2 => ?_⟩
    let q := Φ.symm ⟨c', h2.le⟩
    have hcq : c < q := by
      rw [OrderIso.lt_symm_apply]; exact h1
    have hqx : q < ⟨x, Set.mem_Iic.mpr le_rfl⟩ := by
      rw [← iso_symm_top Φ]; exact Φ.symm.lt_iff_lt.mpr h2
    have hp := (hex c q).mp hcq.le
    rw [hcM] at hp
    rcases check_t2_cover (ex q) hp with h | h
    · have : q = c := ex.injective (by rw [hcM]; exact Subtype.ext h)
      exact absurd hcq (by rw [this]; exact lt_irrefl _)
    · exact absurd (htop q h) (ne_of_lt hqx)
  -- the form of `w`: simple
  have hwS : ∃ a b, a ≠ b ∧ nonunit (Φ c).1.blocks = {{a, a, a, a, b}} := by
    rcases partners41 hP (Φ c).1 Ψw with ⟨a, b, hab, hw⟩ | hS
    · exfalso
      have hns : ¬ IsSimple (Φ c).1 := by unfold IsSimple; rw [hw]; simp
      rcases merge_cases_L hcov with ⟨P, Q, N, h1, h2⟩ | ⟨P, d, N, h1, h2⟩ | ⟨c', d, h2⟩
      · have hN : N = 0 := by
          have := congrArg Multiset.card (h1.symm.trans hw); simpa using this
        have hs := congrArg Multiset.sum (h1.symm.trans hw)
        rw [hN] at hs
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Multiset.insert_eq_cons,
          Multiset.sum_singleton] at hs
        obtain ⟨ey, hey, heyn⟩ := concretize2 [{0, 0, 0, 0, 0, 1}] hab y
          (by rw [h2, hN, hs]; simp [col2] <;> rfl)
        exact contra_M ex hex ey hey _ heyn Φ c hcM hns checkM_i
      · have hPm : P ∈ ({{a, a}, {a, a, a, b}} : Multiset (Multiset β)) := by
          rw [← hw, h1]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hPm
        rcases hPm with rfl | rfl
        · have hN : N = {{a, a, a, b}} := by
            rw [hw] at h1; exact (Multiset.cons_inj_right _).mp h1.symm
          obtain ⟨i, ey, hey, heyn⟩ := conc3 [{2, 0, 0}, {0, 0, 0, 1}] d hab y
            (by rw [h2, hN]; simp <;> rfl)
          exact contra_M ex hex ey hey _ heyn Φ c hcM hns (checkM_iiA i)
        · have hN : N = {{a, a}} := by
            rw [hw, Multiset.pair_comm, Multiset.insert_eq_cons] at h1
            exact (Multiset.cons_inj_right _).mp h1.symm
          obtain ⟨i, ey, hey, heyn⟩ := conc3 [{2, 0, 0, 0, 1}, {0, 0}] d hab y
            (by rw [h2, hN]; simp <;> rfl)
          exact contra_M ex hex ey hey _ heyn Φ c hcM hns (checkM_iiB i)
      · obtain ⟨i, j, ey, hey, heyn⟩ := conc4 [{2, 3}, {0, 0}, {0, 0, 0, 1}] c' d hab y
          (by rw [h2, hw]; simp <;> rfl)
        exact contra_M ex hex ey hey _ heyn Φ c hcM hns (checkM_iii i j)
    · exact hS
  obtain ⟨a, b, hab, hw⟩ := hwS
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hzp : ex z = p2M := Subtype.ext (hz z _ (by rw [h]; simp [col2, p2M]))
    rcases merge_cases_L hcov with ⟨P, Q, N, h1, h2⟩ | ⟨P, d, N, h1, h2⟩ | ⟨c', d, h2⟩
    · have := congrArg Multiset.card (h1.symm.trans hw); simp at this
    · have hPm : P ∈ ({{a, a, a, a, b}} : Multiset (Multiset β)) := by rw [← hw, h1]; simp
      rw [Multiset.mem_singleton] at hPm
      subst hPm
      have hN : N = 0 := by
        have := congrArg Multiset.card (h1.symm.trans hw); simpa using this
      obtain ⟨i, ey, hey, heyn⟩ := conc3 [{2, 0, 0, 0, 0, 1}] d hab y
        (by rw [h2, hN]; simp <;> rfl)
      exact use_S ex hex ey hey _ heyn Φ z hzp (checkS_ii i)
    · obtain ⟨i, j, ey, hey, heyn⟩ := conc4 [{2, 3}, {0, 0, 0, 0, 1}] c' d hab y
        (by rw [h2, hw]; simp <;> rfl)
      exact use_S ex hex ey hey _ heyn Φ z hzp (checkS_iii i j)
  · have : z = c := ex.injective (by
      rw [hcM]; exact Subtype.ext (hz z _ (by rw [h]; simp [col2, c2M])))
    rw [this]
    unfold IsSimple
    rw [hw]; rfl

end lemma64

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section partner41

/-- `Partner41` from Theorem C's `(4,1)` partner list `partner_41`. -/
theorem partner41_holds (β : Type*) [DecidableEq β] : Partner41 β := by
  intro t y hy ⟨e⟩
  have h : (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![(1 : Fin 2), 0]) = {0, 0, 0, 0, 1} := by
    decide
  obtain ⟨p, q, hpq, hn⟩ := partner_41 (u := (1 : Fin 2)) (v := 0) (by decide) y hy (h ▸ e)
  refine ⟨q, p, Ne.symm hpq, ?_⟩
  rw [hn]
  congr 2
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.cons_swap p q, Multiset.cons_swap p q]
  congr 2
  exact Multiset.pair_comm _ _

end partner41

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

/-! ### Level-three signatures -/

abbrev Sig2T := (ℕ × ℕ) × Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ)

instance : DecidableEq Sig2T := inferInstance
instance : DecidableEq (Sig2T × Multiset Sig2T × Multiset Sig2T) := inferInstance

section sig3sec

variable {T T' : Type*} [Fintype T] [Fintype T'] [DecidableEq T] [DecidableEq T']

/-- Level-three signature: the level-two signature and the multisets of level-two signatures of
the elements below and above. -/
def sig3 (R : T → T → Prop) [DecidableRel R] (z : T) : Sig2T × Multiset Sig2T × Multiset Sig2T :=
  (sig2 R z, (Finset.univ.filter (fun w => R w z)).val.map (sig2 R),
    (Finset.univ.filter (fun w => R z w)).val.map (sig2 R))

theorem sig3_map (R : T → T → Prop) [DecidableRel R] (R' : T' → T' → Prop) [DecidableRel R']
    (f : T ≃ T') (hf : ∀ a b, R' (f a) (f b) ↔ R a b) (z : T) : sig3 R' (f z) = sig3 R z := by
  unfold sig3
  rw [sig2_map R R' f hf, filter_below_map R R' f hf, filter_above_map R R' f hf,
    Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map]
  have : sig2 R' ∘ f.toEmbedding = sig2 R := funext (fun w => sig2_map R R' f hf w)
  rw [this]

end sig3sec

/-- Transfer of the signatures of levels one to three along an isomorphism of lower intervals. -/
theorem sig_transfer {α β : Type*} {k k' : ℕ} {L : List (Multiset (Fin k))}
    {L' : List (Multiset (Fin k'))} {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t}
    (ex : Set.Iic x ≃ {N // N ∈ modelSet L}) (hex : ∀ a b, a ≤ b ↔ Pack (ex a).1 (ex b).1)
    (ey : Set.Iic y ≃ {N // N ∈ modelSet L'}) (hey : ∀ a b, a ≤ b ↔ Pack (ey a).1 (ey b).1)
    (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    sig1 (PR L') (ey (Φ z)) = sig1 (PR L) (ex z) ∧ sig2 (PR L') (ey (Φ z)) = sig2 (PR L) (ex z) ∧
      sig3 (PR L') (ey (Φ z)) = sig3 (PR L) (ex z) := by
  let G : {N // N ∈ modelSet L} ≃ {N // N ∈ modelSet L'} := ex.symm.trans (Φ.toEquiv.trans ey)
  have hG : ∀ a b, PR L' (G a) (G b) ↔ PR L a b := by
    intro a b
    show Pack (ey (Φ (ex.symm a))).1 (ey (Φ (ex.symm b))).1 ↔ Pack a.1 b.1
    rw [← hey, Φ.le_iff_le, hex]
    simp
  have h2 : G (ex z) = ey (Φ z) := by simp [G]
  rw [← h2]
  exact ⟨sig1_map _ _ G hG _, sig2_map _ _ G hG _, sig3_map _ _ G hG _⟩

/-- The finite check of Lemma 6.2: in the model of `↓⟨P⟩`, an element whose signatures of
levels one to three agree with those of a simple element `⟨D⟩` with `shape D ∈ X'` is simple. -/
def Chk {k : ℕ} (L : List (Multiset (Fin k))) : Prop :=
  ∀ p r : {N // N ∈ modelSet L}, (p.1.card = 1 ∧ ∀ D ∈ p.1, shape D ∈ XS) →
    sig1 (PR L) r = sig1 (PR L) p → sig2 (PR L) r = sig2 (PR L) p →
      sig3 (PR L) r = sig3 (PR L) p → r.1.card = 1

instance {k : ℕ} (L : List (Multiset (Fin k))) : Decidable (Chk L) := by
  unfold Chk; infer_instance

/-- The eight base patterns. -/
def P2 (m n : ℕ) : Multiset (Fin 2) := Multiset.replicate m 0 + Multiset.replicate n 1
def P3 (k : ℕ) : Multiset (Fin 3) :=
  Multiset.replicate k 0 + Multiset.replicate 1 1 + Multiset.replicate 1 2
def P1 (m : ℕ) : Multiset (Fin 1) := Multiset.replicate m 0

set_option maxRecDepth 100000 in
theorem chk_51 : Chk [P2 5 1] := by decide
set_option maxRecDepth 100000 in
theorem chk_22 : Chk [P2 2 2] := by decide
set_option maxRecDepth 100000 in
theorem chk_32 : Chk [P2 3 2] := by decide
set_option maxRecDepth 100000 in
theorem chk_42 : Chk [P2 4 2] := by decide
set_option maxRecDepth 100000 in
theorem chk_211 : Chk [P3 2] := by decide
set_option maxRecDepth 100000 in
theorem chk_311 : Chk [P3 3] := by decide
set_option maxRecDepth 100000 in
theorem chk_411 : Chk [P3 4] := by decide
set_option maxRecDepth 100000 in
theorem chk_6 : Chk [P1 6] := by decide

/-- The shapes of `X = X' ∪ {(5)}`. -/
def XA : Multiset (Multiset ℕ) := {{2, 1}, {3}, {4}, {3, 1}, {4, 1}, {5}}

theorem notXS_of_notXA {m : Multiset ℕ} (h : m ∉ XA) : m ∉ XS := by
  intro h'
  apply h
  simp only [XS, XA, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h' ⊢
  tauto

section lemmaP

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem P2_map (m n : ℕ) (g : Fin 2 → α) :
    (P2 m n).map g = Multiset.replicate m (g 0) + Multiset.replicate n (g 1) := by
  simp [P2, Multiset.map_replicate]

theorem P3_map (k : ℕ) (g : Fin 3 → α) :
    (P3 k).map g = Multiset.replicate k (g 0) + Multiset.replicate 1 (g 1) +
      Multiset.replicate 1 (g 2) := by
  simp [P3, Multiset.map_replicate]

theorem P1_map (m : ℕ) (g : Fin 1 → α) : (P1 m).map g = Multiset.replicate m (g 0) := by
  simp [P1, Multiset.map_replicate]

theorem card_of_XS {D : Multiset α} (h : shape D ∈ XS) : 3 ≤ D.card := by
  rw [← card_eq_sum_shape]
  simp only [XS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.notMem_zero, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h] <;> simp

theorem le_erase_of_mem_sub {T D : Multiset α} {c : α} (hDT : D ≤ T) (hc : c ∈ T - D) :
    D ≤ T.erase c := by
  rw [Multiset.le_iff_count]
  intro a
  have h1 := Multiset.count_pos.mpr hc
  rw [Multiset.count_sub] at h1
  by_cases hac : a = c
  · subst hac
    rw [Multiset.count_erase_self]
    omega
  · rw [Multiset.count_erase_of_ne hac]
    exact Multiset.le_iff_count.mp hDT a

/-- `Φ` restricted to the lower interval of `z`. -/
def restrictIso {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    Set.Iic z.1 ≃o Set.Iic (Φ z).1 :=
  (iicIic z).symm.trans ((iicRestrict Φ z).trans (iicIic (Φ z)))

theorem two_elems_mp {B : Multiset α} (hB : 2 ≤ B.card) :
    ∃ a b : MultisetPartition B, a ≠ b := by
  refine ⟨botP B, oneBlock B (ne_zero_of_two_le hB), fun h => ?_⟩
  have := congrArg (fun p : MultisetPartition B => p.blocks.card) h
  simp [botP, oneBlock, singletons] at this
  omega

/-- An element whose lower interval is `V_B`, where `B` has no multi partner, is simple. -/
theorem isSimple_of_iso {t : Multiset β} (w : MultisetPartition t) {B : Multiset α}
    (E : Set.Iic w ≃o MultisetPartition B) (hB : 2 ≤ B.card) (hN : NoMulti β B) :
    IsSimple w := by
  unfold IsSimple
  rcases Nat.lt_or_ge (nonunit w.blocks).card 2 with hlt | hge
  · rcases Nat.lt_or_ge (nonunit w.blocks).card 1 with h0 | h1
    · exfalso
      have hw0 : nonunit w.blocks = 0 := Multiset.card_eq_zero.mp (by omega)
      obtain ⟨a, b, hab⟩ := two_elems_mp hB
      exact hab (E.symm.injective (iic_subsingleton w hw0 _ _))
    · omega
  · exact (hN t w hge E).elim

/-- Theorem 4.1 for one element: if `shape D ∉ X'`, the image of `⟨D⟩` is simple. -/
theorem simple_image_noXS {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) {D : Multiset α}
    (hz : nonunit z.1.blocks = {D}) (hD : shape D ∉ XS) : IsSimple (Φ z).1 := by
  have hD2 : 2 ≤ D.card := two_le_of_nonunit z.1 D (by rw [hz]; simp)
  obtain ⟨E⟩ := iic_simple_iso z.1 hD2 hz
  exact isSimple_of_iso (Φ z).1 ((restrictIso Φ z).symm.trans E) hD2 (theoremC D hD)

/-- **The base case of Lemma 6.2** for a pattern `P` checked by computation. -/
theorem base_gen {k : ℕ} (P : Multiset (Fin k)) (hchk : Chk [P]) (hP3 : 3 ≤ P.card)
    (hPX : shape P ∉ XS)
    (hexp : ∀ G : Multiset β, shape G = shape P →
      ∃ g : Fin k → β, Function.Injective g ∧ G = P.map g)
    {s : Multiset α} (x : MultisetPartition s) (F : Fin k → α) (hF : Function.Injective F)
    (hx : nonunit x.blocks = {P.map F}) {t : Multiset β} (y : MultisetPartition t)
    (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) {D : Multiset α}
    (hz : nonunit z.1.blocks = {D}) (hD : shape D ∈ XS) : IsSimple (Φ z).1 := by
  have hk : Nonempty (Fin k) := by
    obtain ⟨i, -⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P.card)
    exact ⟨i⟩
  have hshT : shape (P.map F) = shape P := shape_map_inj hF P
  have hT2 : 2 ≤ (P.map F).card := by rw [Multiset.card_map]; omega
  obtain ⟨Ex⟩ := iic_simple_iso x hT2 hx
  have hy : IsSimple y :=
    isSimple_of_iso y (Φ.symm.trans Ex) hT2 (theoremC _ (by rw [hshT]; exact hPX))
  obtain ⟨T', hT'⟩ := Multiset.card_eq_one.mp hy
  have hT'2 : 2 ≤ T'.card := two_le_of_nonunit y T' (by rw [hT']; simp)
  obtain ⟨Ey⟩ := iic_simple_iso y hT'2 hT'
  have hsh := shape_eq_of_iso (P.map F) T' (by rw [Multiset.card_map]; exact hP3)
    (Ex.symm.trans (Φ.trans Ey))
  obtain ⟨F', hF', rfl⟩ := hexp T' (by rw [← hsh, hshT])
  obtain ⟨ex, hex, hexn⟩ := concretize [P] F (Function.invFun F)
    (fun _ _ a _ => Function.leftInverse_invFun hF a) x (by rw [hx]; simp)
  obtain ⟨ey, hey, heyn⟩ := concretize [P] F' (Function.invFun F')
    (fun _ _ a _ => Function.leftInverse_invFun hF' a) y (by rw [hT']; simp)
  obtain ⟨h1, h2, h3⟩ := sig_transfer ex hex ey hey Φ z
  have hzm := hexn z
  rw [hz] at hzm
  have hc : (ex z).1.card = 1 := by
    have := congrArg Multiset.card hzm
    rw [Multiset.card_singleton, Multiset.card_map] at this
    exact this.symm
  obtain ⟨D0, hD0⟩ := Multiset.card_eq_one.mp hc
  have hDD : D = D0.map F := by
    rw [hD0] at hzm
    simpa using hzm
  have hcond : (ex z).1.card = 1 ∧ ∀ E ∈ (ex z).1, shape E ∈ XS := by
    refine ⟨hc, fun E hE => ?_⟩
    rw [hD0, Multiset.mem_singleton] at hE
    rw [hE, ← shape_map_inj hF, ← hDD]
    exact hD
  have := hchk (ex z) (ey (Φ z)) hcond h1 h2 h3
  unfold IsSimple
  rw [heyn, Multiset.card_map, this]

theorem hexp2 (m n : ℕ) (hmn : shape (P2 m n) = {m, n}) :
    ∀ G : Multiset β, shape G = shape (P2 m n) →
      ∃ g : Fin 2 → β, Function.Injective g ∧ G = (P2 m n).map g := by
  intro G hG
  obtain ⟨g, hg, hG'⟩ := explicit_two_gen (hG.trans hmn)
  exact ⟨g, hg, by rw [hG', P2_map]⟩

theorem hexp3 (k : ℕ) (hk : 2 ≤ k) (hsh : shape (P3 k) = {k, 1, 1}) :
    ∀ G : Multiset β, shape G = shape (P3 k) →
      ∃ g : Fin 3 → β, Function.Injective g ∧ G = (P3 k).map g := by
  intro G hG
  obtain ⟨g, hg, hG'⟩ := explicit_k11 hk (hG.trans hsh)
  exact ⟨g, hg, by rw [hG', P3_map]⟩

theorem hexp1 (m : ℕ) (hm : 1 ≤ m) :
    ∀ G : Multiset β, shape G = shape (P1 m) →
      ∃ g : Fin 1 → β, Function.Injective g ∧ G = (P1 m).map g := by
  intro G hG
  obtain ⟨g, hg⟩ := eq_replicate_of_shape (0 : Fin 1) hm
    (show shape (Multiset.replicate m (0 : Fin 1)) = shape G from hG.symm)
  exact ⟨fun _ => g, fun i j _ => Subsingleton.elim i j, by rw [hg, P1_map]⟩

end lemmaP

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section lemmaP2

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem cons_rep_left (a : α) (m : ℕ) (X : Multiset α) :
    a ::ₘ (Multiset.replicate m a + X) = Multiset.replicate (m + 1) a + X := by
  rw [Multiset.replicate_succ, Multiset.cons_add]

theorem cons_rep_right (a : α) (n : ℕ) (X : Multiset α) :
    a ::ₘ (X + Multiset.replicate n a) = X + Multiset.replicate (n + 1) a := by
  rw [Multiset.replicate_succ, Multiset.add_cons]

theorem cons_new (a : α) (X : Multiset α) : a ::ₘ X = X + Multiset.replicate 1 a := by
  rw [Multiset.replicate_one, ← Multiset.singleton_add, add_comm]

/-- Case of Lemma 6.2: `T = c·u^m v` (`2 ≤ m ≤ 4`). -/
theorem case_two (m : ℕ) (hm : 2 ≤ m)
    (h1 : shape (P2 (m + 1) 1) ∈ XA ∨
      (Chk [P2 (m + 1) 1] ∧ shape (P2 (m + 1) 1) = {m + 1, 1} ∧ shape (P2 (m + 1) 1) ∉ XS))
    (h2 : Chk [P2 m 2] ∧ shape (P2 m 2) = {m, 2} ∧ shape (P2 m 2) ∉ XS)
    (h3 : Chk [P3 m] ∧ shape (P3 m) = {m, 1, 1} ∧ shape (P3 m) ∉ XS)
    {T T1 : Multiset α} {c : α} (hT : T = c ::ₘ T1) (h : shape T1 = {m, 1})
    (hTX : shape T ∉ XA) {s : Multiset α} (x : MultisetPartition s) (hx : nonunit x.blocks = {T})
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    {D : Multiset α} (hz : nonunit z.1.blocks = {D}) (hD : shape D ∈ XS) :
    IsSimple (Φ z).1 := by
  obtain ⟨g, hg, hT1⟩ := explicit_two_gen h
  by_cases hc0 : c = g 0
  · have hTe : T = (P2 (m + 1) 1).map g := by
      rw [hT, hT1, P2_map, hc0, cons_rep_left]
    rcases h1 with h1 | ⟨hc, hs, hX⟩
    · exact absurd (by rw [hTe, shape_map_inj hg]; exact h1) hTX
    · exact base_gen (P2 (m + 1) 1) hc (by simp [P2]; omega) hX (hexp2 _ _ hs) x g hg
        (by rw [hx, hTe]) y Φ z hz hD
  by_cases hc1 : c = g 1
  · have hTe : T = (P2 m 2).map g := by
      rw [hT, hT1, P2_map, hc1, cons_rep_right]
    exact base_gen (P2 m 2) h2.1 (by simp [P2]; omega) h2.2.2 (hexp2 _ _ h2.2.1) x g hg
      (by rw [hx, hTe]) y Φ z hz hD
  · have hinj : Function.Injective ![g 0, g 1, c] :=
      inj3 (fun h => absurd (hg h) (by decide)) (Ne.symm hc0) (Ne.symm hc1)
    have hTe : T = (P3 m).map ![g 0, g 1, c] := by
      rw [hT, hT1, P3_map, cons_new]
      rfl
    exact base_gen (P3 m) h3.1 (by simp [P3]; omega) h3.2.2 (hexp3 _ hm h3.2.1) x _ hinj
      (by rw [hx, hTe]) y Φ z hz hD

/-- Case of Lemma 6.2: `T = c·u^m` (`3 ≤ m ≤ 5`). -/
theorem case_one (m : ℕ) (hm : 3 ≤ m)
    (h1 : shape (P1 (m + 1)) ∈ XA ∨ (Chk [P1 (m + 1)] ∧ shape (P1 (m + 1)) ∉ XS))
    (h2 : shape (P2 m 1) ∈ XA ∨
      (Chk [P2 m 1] ∧ shape (P2 m 1) = {m, 1} ∧ shape (P2 m 1) ∉ XS))
    {T T1 : Multiset α} {c : α} (hT : T = c ::ₘ T1) (h : shape T1 = {m})
    (hTX : shape T ∉ XA) {s : Multiset α} (x : MultisetPartition s) (hx : nonunit x.blocks = {T})
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    {D : Multiset α} (hz : nonunit z.1.blocks = {D}) (hD : shape D ∈ XS) :
    IsSimple (Φ z).1 := by
  obtain ⟨g, hT1⟩ := eq_replicate_of_shape (0 : Fin 1) (by omega : 1 ≤ m)
    (show shape (Multiset.replicate m (0 : Fin 1)) = shape T1 by
      rw [h]; exact shape_replicate' _ (by omega))
  by_cases hc0 : c = g
  · have hTe : T = (P1 (m + 1)).map (fun _ => g) := by
      rw [hT, hT1, P1_map, hc0, Multiset.replicate_succ (n := m)]
    have hinj : Function.Injective (fun _ : Fin 1 => g) := fun i j _ => Subsingleton.elim i j
    rcases h1 with h1 | ⟨hc, hX⟩
    · exact absurd (by rw [hTe, shape_map_inj hinj]; exact h1) hTX
    · exact base_gen (P1 (m + 1)) hc (by simp [P1]; omega) hX (hexp1 _ (by omega)) x _ hinj
        (by rw [hx, hTe]) y Φ z hz hD
  · have hinj : Function.Injective ![g, c] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    have hTe : T = (P2 m 1).map ![g, c] := by
      rw [hT, hT1, P2_map, cons_new]
      rfl
    rcases h2 with h2 | ⟨hc, hs, hX⟩
    · exact absurd (by rw [hTe, shape_map_inj hinj]; exact h2) hTX
    · exact base_gen (P2 m 1) hc (by simp [P2]; omega) hX (hexp2 _ _ hs) x _ hinj
        (by rw [hx, hTe]) y Φ z hz hD

/-- **The core of Lemma 6.2**, by induction on `deg T`: for `x̄ = ⟨T⟩` with `shape T ∉ X`, every
isomorphism `↓x ≅ ↓y` maps simple elements to simple elements. -/
theorem lemmaP_core : ∀ (n : ℕ) (T : Multiset α), T.card = n → shape T ∉ XA →
    ∀ {s : Multiset α} (x : MultisetPartition s), nonunit x.blocks = {T} →
    ∀ {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
      (D : Multiset α), nonunit z.1.blocks = {D} → IsSimple (Φ z).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hTn hTX s x hx t y Φ z D hz
  by_cases hD : shape D ∈ XS
  swap
  · exact simple_image_noXS Φ z hz hD
  have hDT : D ≤ T := by
    obtain ⟨F, hF, hDF⟩ := block_le_of_le z.2 (show D ∈ nonunit z.1.blocks by rw [hz]; simp)
    rw [hx, Multiset.mem_singleton] at hF
    rw [← hF]
    exact hDF
  have hDneT : D ≠ T := by
    rintro rfl
    exact notXS_of_notXA hTX hD
  have hD3 : 3 ≤ D.card := card_of_XS hD
  obtain ⟨c, hc⟩ : ∃ c, c ∈ T - D := by
    apply Multiset.exists_mem_of_ne_zero
    intro h0
    exact hDneT (le_antisymm hDT (tsub_eq_zero_iff_le.mp h0))
  have hcT : c ∈ T := Multiset.mem_of_le (Multiset.sub_le_self T D) hc
  have hDT1 : D ≤ T.erase c := le_erase_of_mem_sub hDT hc
  have hT : T = c ::ₘ T.erase c := (Multiset.cons_erase hcT).symm
  have hT1card : (T.erase c).card + 1 = T.card := Multiset.card_erase_add_one hcT
  by_cases hT1X : shape (T.erase c) ∈ XA
  · simp only [XA, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hT1X
    rcases hT1X with h | h | h | h | h | h
    · exact case_two 2 le_rfl (Or.inl (by decide)) ⟨chk_22, by decide, by decide⟩
        ⟨chk_211, by decide, by decide⟩ hT h hTX x hx y Φ z hz hD
    · exact case_one 3 le_rfl (Or.inl (by decide)) (Or.inl (by decide)) hT h hTX x hx y Φ z hz hD
    · exact case_one 4 (by norm_num) (Or.inl (by decide)) (Or.inl (by decide)) hT h hTX x hx y Φ
        z hz hD
    · exact case_two 3 (by norm_num) (Or.inl (by decide)) ⟨chk_32, by decide, by decide⟩
        ⟨chk_311, by decide, by decide⟩ hT h hTX x hx y Φ z hz hD
    · exact case_two 4 (by norm_num) (Or.inr ⟨chk_51, by decide, by decide⟩)
        ⟨chk_42, by decide, by decide⟩ ⟨chk_411, by decide, by decide⟩ hT h hTX x hx y Φ z hz hD
    · exact case_one 5 (by norm_num) (Or.inr ⟨chk_6, by decide⟩)
        (Or.inr ⟨chk_51, by decide, by decide⟩) hT h hTX x hx y Φ z hz hD
  · have hT12 : 2 ≤ (T.erase c).card := by have := Multiset.card_le_card hDT1; omega
    have hTs : T ≤ s :=
      le_of_mem_blocks x (Multiset.mem_of_mem_filter (show T ∈ nonunit x.blocks by rw [hx]; simp))
    have hT1s : ({T.erase c} : Multiset (Multiset α)).sum ≤ s := by
      rw [Multiset.sum_singleton]
      exact (Multiset.erase_le c T).trans hTs
    let z1 := ofNonunit s {T.erase c}
      (by intro E hE; rw [Multiset.mem_singleton] at hE; rw [hE]; exact hT12) hT1s
    have hz1n : nonunit z1.blocks = {T.erase c} := nonunit_ofNonunit _ _ _ _
    have hz1x : z1 ≤ x := by
      rw [le_iff_pack, hz1n, hx]
      exact pack_one' (by rw [Multiset.sum_singleton]; exact Multiset.erase_le c T)
    let w1 : Set.Iic x := ⟨z1, hz1x⟩
    have hzw : z.1 ≤ z1 := by
      rw [le_iff_pack, hz, hz1n]
      exact pack_one' (by rw [Multiset.sum_singleton]; exact hDT1)
    exact ih (T.erase c).card (by omega) (T.erase c) rfl hT1X z1 hz1n (Φ w1).1
      (restrictIso Φ w1) ⟨z.1, hzw⟩ D hz

end lemmaP2

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section twins

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **Lemma 6.2 (Lemma P).** If `T ∈ M(x)` and `shape T ∉ X`, then `Φ⟨D⟩` is simple for every
non-unit `D ≤ T` (in particular for `D = T`). -/
theorem lemmaP {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) {T : Multiset α} (hT : InM x T)
    (hTX : shape T ∉ XA) (z : Set.Iic x) {D : Multiset α} (hz : nonunit z.1.blocks = {D})
    (hDT : D ≤ T) : IsSimple (Φ z).1 := by
  obtain ⟨hT2, B, hB, hTB⟩ := hT
  have hTs : T ≤ s := hTB.trans (le_of_mem_blocks x hB)
  let zT := ofNonunit s {T}
    (by intro E hE; rw [Multiset.mem_singleton] at hE; rw [hE]; exact hT2)
    (by rw [Multiset.sum_singleton]; exact hTs)
  have hzTn : nonunit zT.blocks = {T} := nonunit_ofNonunit _ _ _ _
  have hBn : B ∈ nonunit x.blocks :=
    Multiset.mem_filter.mpr ⟨hB, hT2.trans (Multiset.card_le_card hTB)⟩
  have hzTx : zT ≤ x := by
    rw [le_iff_pack, hzTn]
    exact pack_single_of_le hBn hTB
  let wT : Set.Iic x := ⟨zT, hzTx⟩
  have hzw : z.1 ≤ zT := by
    rw [le_iff_pack, hz, hzTn]
    exact pack_one' (by rw [Multiset.sum_singleton]; exact hDT)
  exact lemmaP_core T.card T rfl hTX zT hzTn (Φ wT).1 (restrictIso Φ wT) ⟨z.1, hzw⟩ D hz

/-- Lemma 6.2, last clause: `⟨D⟩` with `shape D = (5)` goes to a simple element. -/
theorem lemmaP_five {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) {D : Multiset α}
    (hz : nonunit z.1.blocks = {D}) (h5 : shape D = {5}) : IsSimple (Φ z).1 :=
  simple_image_noXS Φ z hz (by rw [h5]; decide)

/-- `e` is *bad* for `Φ` if exactly one of `e`, `Φ e` is simple. -/
def IsBad {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x) : Prop :=
  ¬ (IsSimple e.1 ↔ IsSimple (Φ e).1)

/-- Lemma 6.2, consequence: if a simple `⟨D⟩` is bad, every `T ∈ M(x)` with `D ≤ T` (including
`D` itself) has shape in `X`. -/
theorem lemmaP_bad {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) {D : Multiset α}
    (hz : nonunit z.1.blocks = {D}) (hbad : IsBad Φ z) :
    InM x D ∧ ∀ T, InM x T → D ≤ T → shape T ∈ XA := by
  have hzs : IsSimple z.1 := by unfold IsSimple; rw [hz]; rfl
  have hD : InM x D := by
    obtain ⟨F, hF, hDF⟩ := block_le_of_le z.2 (show D ∈ nonunit z.1.blocks by rw [hz]; simp)
    exact ⟨two_le_of_nonunit z.1 D (by rw [hz]; simp), F, Multiset.mem_of_mem_filter hF, hDF⟩
  refine ⟨hD, fun T hT hDT => ?_⟩
  by_contra hTX
  exact hbad ⟨fun _ => lemmaP Φ hT hTX z hz hDT, fun _ => hzs⟩

/-! ### Lemma 3.3 (twins) -/

/-- Twins: distinct elements of rank `≥ 2` with the same lower covers. -/
def Twins {s : Multiset α} (p q : MultisetPartition s) : Prop :=
  p ≠ q ∧ 2 ≤ rk p ∧ 2 ≤ rk q ∧ ∀ w, w ⋖ p ↔ w ⋖ q

theorem rk_single {s : Multiset α} {p : MultisetPartition s} {D : Multiset α}
    (hp : nonunit p.blocks = {D}) : rk p = D.card - 1 := by
  rw [rk_of_nonunit p hp]; simp

/-- An element given by its non-unit blocks, one rank below `p` and packing into `p̄`, is a
lower cover of `p`. -/
theorem cov_of_nonunit {s : Multiset α} {p : MultisetPartition s} (N : Multiset (Multiset α))
    (hN : ∀ E ∈ N, 2 ≤ E.card) (hpack : Pack N (nonunit p.blocks))
    (hrk : N.sum.card - N.card + 1 = rk p) :
    ∃ w : MultisetPartition s, nonunit w.blocks = N ∧ w ⋖ p := by
  have hs : N.sum ≤ s := hpack.sum_le.trans (nonunit_sum_le p)
  refine ⟨ofNonunit s N hN hs, nonunit_ofNonunit _ _ _ _, ?_⟩
  have hn := nonunit_ofNonunit s N hN hs
  apply covBy_of_rk
  · rw [le_iff_pack, hn]; exact hpack
  · omega
  · rw [rk_of_nonunit _ hn]; omega

theorem pack_of_cov {s : Multiset α} {w p : MultisetPartition s} (h : w ⋖ p) :
    Pack (nonunit w.blocks) (nonunit p.blocks) := (le_iff_pack _ _).mp h.le

theorem simple_cov_multi {s : Multiset α} {w q : MultisetPartition s} (hq : IsMulti q)
    {G : Multiset α} (hw : nonunit w.blocks = {G}) (hwq : w ⋖ q) :
    ∃ M : Multiset α, M.card = 2 ∧ nonunit q.blocks = {M, G} := by
  obtain ⟨M, G', R, hM, hG', hR, hqb, hwb⟩ :=
    simple_lowerCover_form hq (by unfold IsSimple; rw [hw]; rfl) hwq
  have hq2 := nonunit_DG hqb (by omega) hG' hR
  have hw2 : nonunit w.blocks = {G'} := by
    rw [hwb]
    unfold nonunit
    rw [Multiset.filter_add, Multiset.filter_cons_of_pos (p := fun D : Multiset α => 2 ≤ D.card) R hG']
    have h1 : (singletons M).filter (fun D : Multiset α => 2 ≤ D.card) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro D hD
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hD
      simp
    have h2 : R.filter (fun D : Multiset α => 2 ≤ D.card) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro D hD
      rw [hR D hD]
      omega
    rw [h1, h2]
    simp
  rw [hw] at hw2
  have hGG : G = G' := Multiset.singleton_inj.mp hw2
  exact ⟨M, hM, by rw [hq2, hGG]⟩

theorem erase_le_of_cov_simple {s : Multiset α} {p q : MultisetPartition s} {D E : Multiset α}
    (hp : nonunit p.blocks = {D}) (hq : nonunit q.blocks = {E}) (hD : 3 ≤ D.card)
    (h : ∀ w, w ⋖ p ↔ w ⋖ q) : D.card = E.card ∧ ∀ c ∈ D, D.erase c ≤ E := by
  have key : ∀ c ∈ D, D.erase c ≤ E ∧ rk q = rk p := by
    intro c hc
    have hce := Multiset.card_erase_add_one hc
    obtain ⟨w, hw, hwp⟩ := cov_of_nonunit {D.erase c}
      (by intro E' hE'; rw [Multiset.mem_singleton] at hE'; rw [hE']; omega)
      (by rw [hp]; exact pack_one' (by rw [Multiset.sum_singleton]; exact Multiset.erase_le c D))
      (by rw [rk_single hp]; simp; omega)
    have hwq := (h w).mp hwp
    have hpk := pack_of_cov hwq
    rw [hw, hq, pack_singleton_iff, Multiset.sum_singleton] at hpk
    exact ⟨hpk, by rw [rk_covBy hwq, rk_covBy hwp]⟩
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < D.card)
  have hr := (key c hc).2
  rw [rk_single hp, rk_single hq] at hr
  have hE2 : 2 ≤ E.card := two_le_of_nonunit q E (by rw [hq]; simp)
  exact ⟨by omega, fun c hc => (key c hc).1⟩

/-- A multiset lemma for Lemma 3.3(i). -/
theorem eq_of_erase_le {D E : Multiset α} (hcard : D.card = E.card) (h3 : 3 ≤ D.card)
    (hD : ∀ c ∈ D, D.erase c ≤ E) (hE : ∀ e ∈ E, E.erase e ≤ D) : D = E := by
  by_contra hne
  have one : ∀ {A B : Multiset α}, A.card = B.card → A ≠ B → (∀ c ∈ A, A.erase c ≤ B) →
      ∃ a, A = Multiset.replicate A.card a := by
    intro A B hAB hne hA
    have : ∃ a, B.count a < A.count a := by
      by_contra hno
      push Not at hno
      exact hne (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr hno) hAB.ge)
    obtain ⟨a, ha⟩ := this
    refine ⟨a, Multiset.eq_replicate.mpr ⟨rfl, fun c hc => ?_⟩⟩
    by_contra hca
    have := Multiset.le_iff_count.mp (hA c hc) a
    rw [Multiset.count_erase_of_ne (Ne.symm hca)] at this
    omega
  obtain ⟨a, ha⟩ := one hcard hne hD
  obtain ⟨b, hb⟩ := one hcard.symm (Ne.symm hne) hE
  have hab : a ≠ b := by
    rintro rfl
    exact hne (by rw [ha, hb, hcard])
  have haD : a ∈ D.erase a := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]
    conv => rhs; rw [ha]
    rw [Multiset.count_replicate_self]
    omega
  have := Multiset.mem_of_le (hD a (by rw [ha]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    haD
  rw [hb] at this
  exact hab (Multiset.eq_of_mem_replicate this)

/-- **Lemma 3.3(i).** A simple element `⟨D⟩` with `deg D ≥ 3` is determined among simple elements
by its lower covers. -/
theorem simple_eq_of_lowerCovers {s : Multiset α} {p q : MultisetPartition s} {D E : Multiset α}
    (hp : nonunit p.blocks = {D}) (hq : nonunit q.blocks = {E}) (hD : 3 ≤ D.card)
    (h : ∀ w, w ⋖ p ↔ w ⋖ q) : p = q := by
  obtain ⟨hc, h1⟩ := erase_le_of_cov_simple hp hq hD h
  obtain ⟨-, h2⟩ := erase_le_of_cov_simple hq hp (by omega) (fun w => (h w).symm)
  have := eq_of_erase_le hc hD h1 h2
  exact eq_of_nonunit_eq (by rw [hp, hq, this])

theorem nonunit_ne_zero_of_rk {s : Multiset α} {p : MultisetPartition s} (h : 1 ≤ rk p) :
    nonunit p.blocks ≠ 0 := by
  intro h0
  rw [rk_of_nonunit p h0] at h
  simp at h

theorem simple_or_multi {s : Multiset α} {p : MultisetPartition s} (h : 1 ≤ rk p) :
    IsSimple p ∨ IsMulti p := by
  have := nonunit_ne_zero_of_rk h
  have : 1 ≤ (nonunit p.blocks).card := Multiset.card_pos.mpr this
  unfold IsSimple IsMulti
  omega

theorem eq_of_same_type {s : Multiset α} {q q' : MultisetPartition s} (hr : 2 ≤ rk q)
    (h : ∀ w, w ⋖ q ↔ w ⋖ q') (htype : (IsSimple q ∧ IsSimple q') ∨ (IsMulti q ∧ IsMulti q')) :
    q = q' := by
  rcases htype with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp h1
    obtain ⟨E, hE⟩ := Multiset.card_eq_one.mp h2
    exact simple_eq_of_lowerCovers hD hE (by rw [rk_single hD] at hr; omega) h
  · exact eq_of_lowerCovers_eq h1 h2 h

theorem not_simple_multi {s : Multiset α} {p : MultisetPartition s} (h1 : IsSimple p)
    (h2 : IsMulti p) : False := by
  unfold IsSimple at h1; unfold IsMulti at h2; omega

/-- **Lemma 3.3(ii).** A twin pair consists of one simple and one non-simple element. -/
theorem twins_type {s : Multiset α} {p q : MultisetPartition s} (h : Twins p q) :
    (IsSimple p ∧ IsMulti q) ∨ (IsMulti p ∧ IsSimple q) := by
  obtain ⟨hne, hp, hq, hcov⟩ := h
  rcases simple_or_multi (show 1 ≤ rk p by omega) with h1 | h1 <;>
    rcases simple_or_multi (show 1 ≤ rk q by omega) with h2 | h2
  · exact absurd (eq_of_same_type hp hcov (Or.inl ⟨h1, h2⟩)) hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (eq_of_same_type hp hcov (Or.inr ⟨h1, h2⟩)) hne

/-- **Lemma 3.3(ii).** Each element lies in at most one twin pair. -/
theorem twins_unique {s : Multiset α} {p q q' : MultisetPartition s} (h : Twins p q)
    (h' : Twins p q') : q = q' := by
  have hcov : ∀ w, w ⋖ q ↔ w ⋖ q' := fun w => (h.2.2.2 w).symm.trans (h'.2.2.2 w)
  apply eq_of_same_type h.2.2.1 hcov
  rcases twins_type h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases twins_type h' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact Or.inr ⟨a2, b2⟩
  · exact (not_simple_multi a1 b1).elim
  · exact (not_simple_multi b1 a1).elim
  · exact Or.inl ⟨a2, b2⟩

/-- **Lemma 3.3(iii).** Twins have the same proper down-set. -/
theorem twins_lt_iff {s : Multiset α} {p q : MultisetPartition s} (h : Twins p q)
    (w : MultisetPartition s) : w < p ↔ w < q := by
  have key : ∀ {a b : MultisetPartition s}, (∀ v, v ⋖ a ↔ v ⋖ b) → w < a → w < b := by
    intro a b hab hw
    obtain ⟨c, hwc, hca⟩ := exists_le_covBy_of_lt hw
    exact lt_of_le_of_lt hwc ((hab c).mp hca).lt
  exact ⟨key h.2.2.2, key (fun v => (h.2.2.2 v).symm)⟩

theorem covBy_iic {s : Multiset α} {x : MultisetPartition s} {a b : Set.Iic x} :
    a ⋖ b ↔ a.1 ⋖ b.1 := by
  have h := Set.OrdConnected.apply_covBy_apply_iff
    (OrderEmbedding.subtype (fun v => v ∈ Set.Iic x)) (a := a) (b := b)
    (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
        exact Set.ordConnected_Iic)
  exact h.symm

theorem cov_transfer {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) {a b : Set.Iic x}
    (h : ∀ w, w ⋖ a.1 ↔ w ⋖ b.1) (w : MultisetPartition t) : w ⋖ (Φ a).1 → w ⋖ (Φ b).1 := by
  intro hw
  let w' : Set.Iic y := ⟨w, hw.le.trans (Φ a).2⟩
  have h1 : w' ⋖ Φ a := covBy_iic.mpr hw
  have h2 : Φ.symm w' ⋖ a := by
    have := (apply_covBy_apply_iff Φ.symm).mpr h1
    rwa [OrderIso.symm_apply_apply] at this
  have h3 : Φ.symm w' ⋖ b := covBy_iic.mpr ((h _).mp (covBy_iic.mp h2))
  have h4 : w' ⋖ Φ b := by
    have := (apply_covBy_apply_iff Φ).mpr h3
    rwa [OrderIso.apply_symm_apply] at this
  exact covBy_iic.mp h4

/-- **Lemma 3.3(iii).** An isomorphism of lower intervals maps twin pairs to twin pairs. -/
theorem twins_map {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) {a b : Set.Iic x}
    (h : Twins a.1 b.1) : Twins (Φ a).1 (Φ b).1 := by
  obtain ⟨hne, ha, hb, hcov⟩ := h
  refine ⟨fun he => hne (congrArg Subtype.val (Φ.injective (Subtype.ext he))), ?_, ?_, ?_⟩
  · rw [rk_iso_iic]; exact ha
  · rw [rk_iso_iic]; exact hb
  · intro w
    exact ⟨cov_transfer Φ hcov w, cov_transfer Φ (fun v => (hcov v).symm) w⟩

end twins

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section twins4

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem cover_erase {s : Multiset α} {p : MultisetPartition s} {D : Multiset α}
    (hp : nonunit p.blocks = {D}) (hD : 3 ≤ D.card) {c : α} (hc : c ∈ D) :
    ∃ w : MultisetPartition s, nonunit w.blocks = {D.erase c} ∧ w ⋖ p := by
  have hce := Multiset.card_erase_add_one hc
  exact cov_of_nonunit {D.erase c}
    (by intro E' hE'; rw [Multiset.mem_singleton] at hE'; rw [hE']; omega)
    (by rw [hp]; exact pack_one' (by rw [Multiset.sum_singleton]; exact Multiset.erase_le c D))
    (by rw [rk_single hp]; simp; omega)

theorem le_of_cov_simple {s : Multiset α} {w p : MultisetPartition s} {D : Multiset α}
    (hp : nonunit p.blocks = {D}) (h : w ⋖ p) : (nonunit w.blocks).sum ≤ D := by
  have := pack_of_cov h
  rwa [hp, pack_singleton_iff] at this

theorem eq_rep_of_le_rep {M : Multiset α} {u : α} {n : ℕ} (h : M ≤ Multiset.replicate n u) :
    M = Multiset.replicate M.card u :=
  Multiset.eq_replicate.mpr ⟨rfl, fun b hb => Multiset.eq_of_mem_replicate (Multiset.mem_of_le h hb)⟩

theorem erase_rep (u : α) (n : ℕ) : (Multiset.replicate (n + 1) u).erase u = Multiset.replicate n u := by
  rw [Multiset.replicate_succ, Multiset.erase_cons_head]

/-- **Lemma 3.3(iv).** The twin pairs are exactly `(⟨u³⟩, ⟨u²,u²⟩)`, `(⟨u²v⟩, ⟨u²,uv⟩)` and
`(⟨u⁴⟩, ⟨u³,u²⟩)` (this direction: every twin pair with simple `p` is one of them). -/
theorem twins_classify {s : Multiset α} {p q : MultisetPartition s} (h : Twins p q)
    (hp : IsSimple p) : ∃ u v : α,
      (nonunit p.blocks = {{u, u, u}} ∧ nonunit q.blocks = {{u, u}, {u, u}}) ∨
      (u ≠ v ∧ nonunit p.blocks = {{u, u, v}} ∧ nonunit q.blocks = {{u, u}, {u, v}}) ∨
      (nonunit p.blocks = {{u, u, u, u}} ∧ nonunit q.blocks = {{u, u, u}, {u, u}}) := by
  have hq : IsMulti q := by
    rcases twins_type h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact (not_simple_multi hp h1).elim
  obtain ⟨hne, hrp, hrq, hcov⟩ := h
  obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp hp
  have hD3 : 3 ≤ D.card := by rw [rk_single hD] at hrp; omega
  -- every simple lower cover `⟨D - c⟩` of `p` is a lower cover of `q`
  have step : ∀ c ∈ D, ∃ M : Multiset α, M.card = 2 ∧ nonunit q.blocks = {M, D.erase c} := by
    intro c hc
    obtain ⟨w, hw, hwp⟩ := cover_erase hD hD3 hc
    exact simple_cov_multi hq hw ((hcov w).mp hwp)
  have hrk : rk q = rk p := by
    obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < D.card)
    obtain ⟨w, -, hwp⟩ := cover_erase hD hD3 hc
    rw [rk_covBy ((hcov w).mp hwp), rk_covBy hwp]
  have hcovq : ∀ N : Multiset (Multiset α), (∀ E ∈ N, 2 ≤ E.card) → Pack N (nonunit q.blocks) →
      N.sum.card - N.card + 1 = rk q → N.sum ≤ D := by
    intro N hN hpk hr
    obtain ⟨w, hw, hwq⟩ := cov_of_nonunit N hN hpk hr
    have := le_of_cov_simple hD ((hcov w).mpr hwq)
    rwa [hw] at this
  by_cases hall : ∃ u, D = Multiset.replicate D.card u
  · obtain ⟨u, hu⟩ := hall
    obtain ⟨n, hn⟩ : ∃ n, D.card = n + 1 := ⟨D.card - 1, by omega⟩
    have huD : u ∈ D := by rw [hu]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    obtain ⟨M, hM, hqM⟩ := step u huD
    have hG : D.erase u = Multiset.replicate n u := by rw [hu, hn, erase_rep]
    rw [hG] at hqM
    have hrq' : rk q = n := by rw [hrk, rk_single hD]; omega
    -- `M = u²`
    have hMu : M = {u, u} := by
      have hMD : M ≤ D := by
        rcases Nat.lt_or_ge n 3 with hn3 | hn3
        · -- `n = 2`: `⟨M⟩` is a lower cover of `q`
          have := hcovq {M} (by intro E hE; rw [Multiset.mem_singleton] at hE; rw [hE]; omega)
            (by rw [hqM]; exact pack_single_of_le (by simp) le_rfl)
            (by rw [hrq']; simp; omega)
          simpa using this
        · -- `n ≥ 3`: `⟨M, u^{n-1}⟩` is a lower cover of `q`
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have := hcovq {M, Multiset.replicate m u}
            (by
              intro E hE
              rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
              rcases hE with rfl | rfl
              · omega
              · simp; omega)
            (by
              rw [hqM]
              exact pack_pair' le_rfl (Multiset.replicate_le_replicate _ |>.mpr (by omega)))
            (by rw [hrq']; simp; omega)
          rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
          exact (Multiset.le_add_right M _).trans this
      rw [hu] at hMD
      rw [eq_rep_of_le_rep hMD, hM]
      rfl
    subst hMu
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · -- `n = 2`: `p = ⟨u³⟩`, `q = ⟨u², u²⟩`
      have hn2 : n = 2 := by omega
      subst hn2
      refine ⟨u, u, Or.inl ⟨?_, ?_⟩⟩
      · rw [hD, hu, hn]; rfl
      · rw [hqM]; rfl
    rcases Nat.lt_or_ge n 4 with hn4 | hn4
    · -- `n = 3`: `p = ⟨u⁴⟩`, `q = ⟨u³, u²⟩`
      have hn3' : n = 3 := by omega
      subst hn3'
      refine ⟨u, u, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · rw [hD, hu, hn]; rfl
      · rw [hqM, Multiset.pair_comm]; rfl
    · -- `n ≥ 4`: `⟨u², u², u^{n-2}⟩` is a lower cover of `q` but cannot pack into `⟨D⟩`
      exfalso
      obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hpk : Pack ({{u, u}, {u, u}, Multiset.replicate m u} : Multiset (Multiset α))
          (nonunit q.blocks) := by
        have := pack_two (N1 := {{u, u}}) (N2 := {{u, u}, Multiset.replicate m u})
          (F1 := {u, u}) (F2 := Multiset.replicate n u) 0 (by simp)
          (by
            rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, hm]
            rw [show m + 2 = 2 + m by omega, Multiset.replicate_add]
            exact le_of_eq rfl)
        rw [Multiset.singleton_add] at this
        rw [hqM]
        exact this
      have := hcovq _ (by
          intro E hE
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
          rcases hE with rfl | rfl | rfl <;> simp <;> omega) hpk
        (by rw [hrq']; simp; omega)
      have hc := Multiset.card_le_card this
      simp at hc
      omega
  · -- two colours
    push Not at hall
    obtain ⟨c1, hc1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < D.card)
    obtain ⟨c2, hc2, h12⟩ : ∃ c2 ∈ D, c2 ≠ c1 := by
      by_contra hno
      push Not at hno
      exact hall c1 (Multiset.eq_replicate.mpr ⟨rfl, hno⟩)
    obtain ⟨M1, hM1, hq1⟩ := step c1 hc1
    obtain ⟨M2, hM2, hq2⟩ := step c2 hc2
    have hne12 : D.erase c1 ≠ D.erase c2 := by
      intro he
      have := congrArg (Multiset.count c1) he
      rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (Ne.symm h12)] at this
      have := Multiset.count_pos.mpr hc1
      omega
    have hpair := hq1.symm.trans hq2
    have hG2 : D.erase c2 = M1 := by
      have : D.erase c2 ∈ ({M1, D.erase c1} : Multiset (Multiset α)) := by rw [hpair]; simp
      rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
      exact this.resolve_right (Ne.symm hne12)
    have hD3' : D.card = 3 := by
      have := Multiset.card_erase_add_one hc2
      rw [hG2, hM1] at this
      omega
    -- `D = c1 c2 d`
    have hc2' : c2 ∈ D.erase c1 := (Multiset.mem_erase_of_ne h12).mpr hc2
    obtain ⟨d, hd⟩ : ∃ d, (D.erase c1).erase c2 = {d} := by
      apply Multiset.card_eq_one.mp
      have h1 := Multiset.card_erase_add_one hc1
      have h2 := Multiset.card_erase_add_one hc2'
      omega
    have hDe : D = c1 ::ₘ c2 ::ₘ {d} := by
      rw [← hd, Multiset.cons_erase hc2', Multiset.cons_erase hc1]
    have hq12 : nonunit q.blocks = {D.erase c2, D.erase c1} := by rw [hq1, hG2]
    by_cases hd1 : d = c1
    · subst hd1
      refine ⟨d, c2, Or.inr (Or.inl ⟨Ne.symm h12, ?_, ?_⟩)⟩
      · rw [hD, hDe]; congr 1; exact perm_aba
      · rw [hq12, hDe, Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm h12),
          Multiset.erase_cons_head]
        congr 2
        exact Multiset.cons_swap c2 d 0
    by_cases hd2 : d = c2
    · subst hd2
      refine ⟨d, c1, Or.inr (Or.inl ⟨h12, ?_, ?_⟩)⟩
      · rw [hD, hDe]; congr 1; exact perm_abb
      · rw [hq12, hDe, Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm h12),
          Multiset.erase_cons_head, Multiset.pair_comm]
        congr 2
        exact Multiset.cons_swap c1 d 0
    · exfalso
      have hdD : d ∈ D := by rw [hDe]; simp
      obtain ⟨M3, -, hq3⟩ := step d hdD
      have : D.erase d ∈ ({D.erase c2, D.erase c1} : Multiset (Multiset α)) := by
        rw [← hq12, hq3]; simp
      rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
      have hcount : ∀ e, e ∈ D → e ≠ d → D.erase d ≠ D.erase e := by
        intro e he hed hee
        have := congrArg (Multiset.count d) hee
        rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (Ne.symm hed)] at this
        have := Multiset.count_pos.mpr hdD
        omega
      rcases this with h | h
      · exact hcount c2 hc2 (Ne.symm hd2) h
      · exact hcount c1 hc1 (Ne.symm hd1) h

end twins4

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section twinsConv

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem covBy_iff_rk {s : Multiset α} {w p : MultisetPartition s} :
    w ⋖ p ↔ w ≤ p ∧ rk w + 1 = rk p := by
  constructor
  · intro h; exact ⟨h.le, (rk_covBy h).symm⟩
  · rintro ⟨h1, h2⟩; exact covBy_of_rk h1 (by omega) (by omega)

theorem pack_single_iff {P : Multiset α} {W : Multiset (Multiset α)} :
    Pack {P} W ↔ ∃ F ∈ W, P ≤ F :=
  ⟨fun h => pack_block_le h (Multiset.mem_singleton_self P),
    fun ⟨_, hF, hPF⟩ => pack_single_of_le hF hPF⟩

theorem rk_eq_of_nonunit {s : Multiset α} {p : MultisetPartition s} {N : Multiset (Multiset α)}
    (h : nonunit p.blocks = N) : rk p = N.sum.card - N.card := rk_of_nonunit p h

/-- Two elements with the same rank whose lower covers are recognised by the same test on the
non-unit blocks have the same lower covers. -/
theorem same_lc_of {s : Multiset α} {p q : MultisetPartition s} (hr : rk p = rk q)
    (h : ∀ w : MultisetPartition s, rk w + 1 = rk p →
      (Pack (nonunit w.blocks) (nonunit p.blocks) ↔ Pack (nonunit w.blocks) (nonunit q.blocks))) :
    ∀ w, w ⋖ p ↔ w ⋖ q := by
  intro w
  rw [covBy_iff_rk, covBy_iff_rk, le_iff_pack, le_iff_pack, ← hr]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h w h2).mp h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h w h2).mpr h1, h2⟩

theorem ne_of_card_nonunit {s : Multiset α} {p q : MultisetPartition s}
    (h : (nonunit p.blocks).card ≠ (nonunit q.blocks).card) : p ≠ q := by
  rintro rfl; exact h rfl

theorem le_rep_iff {P : Multiset α} {u : α} {n : ℕ} (hP : P.card = n) (hn : n ≤ 3) :
    P ≤ {u, u, u} ↔ P = Multiset.replicate n u := by
  constructor
  · intro h
    have h' : P ≤ Multiset.replicate 3 u := h
    rw [eq_rep_of_le_rep h', hP]
  · rintro rfl
    exact (Multiset.replicate_le_replicate u).mpr hn

/-- **Lemma 3.3(iv), converse, type (3)**: `⟨u³⟩` and `⟨u², u²⟩` are twins. -/
theorem twins_u3 {s : Multiset α} {p q : MultisetPartition s} (u : α)
    (hp : nonunit p.blocks = {{u, u, u}}) (hq : nonunit q.blocks = {{u, u}, {u, u}}) :
    Twins p q := by
  have rp : rk p = 2 := by rw [rk_eq_of_nonunit hp]; rfl
  have rq : rk q = 2 := by rw [rk_eq_of_nonunit hq]; rfl
  refine ⟨ne_of_card_nonunit (by rw [hp, hq]; simp), by omega, by omega, ?_⟩
  apply same_lc_of (by omega)
  intro w hw
  obtain ⟨P, hP, hwP⟩ := rank_one_form w (by omega)
  rw [hwP, hp, hq, pack_single_iff, pack_single_iff]
  simp only [Multiset.mem_singleton, exists_eq_left, Multiset.insert_eq_cons, Multiset.mem_cons,
    or_self]
  constructor
  · intro h
    have h' : P ≤ Multiset.replicate 3 u := h
    rw [eq_rep_of_le_rep h', hP]
    exact le_of_eq rfl
  · intro h
    have := Multiset.eq_of_le_of_card_le h (by rw [hP]; rfl)
    rw [this]
    exact Multiset.le_cons_self _ _

theorem le_uuv_iff {P : Multiset α} {u v : α} (huv : u ≠ v) (hP : P.card = 2) :
    P ≤ {u, u, v} ↔ P = {u, u} ∨ P = {u, v} := by
  constructor
  · intro h
    have hne : ({u, u, v} : Multiset α) - P ≠ 0 := by
      intro h0
      have := Multiset.card_le_card (tsub_eq_zero_iff_le.mp h0)
      simp at this; omega
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hle := le_erase_of_mem_sub h hc
    have hc' : c ∈ ({u, u, v} : Multiset α) := Multiset.mem_of_le (Multiset.sub_le_self _ _) hc
    have hcard : (({u, u, v} : Multiset α).erase c).card = 2 := by
      have := Multiset.card_erase_add_one hc'; simp at this; omega
    have hPe := Multiset.eq_of_le_of_card_le hle (by rw [hcard, hP])
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc'
    rcases hc' with rfl | rfl | rfl
    · right; rw [hPe]; simp
    · right; rw [hPe]; simp
    · left; rw [hPe, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.erase_cons_tail _ huv, Multiset.erase_cons_tail _ huv]
      simp
  · rintro (rfl | rfl)
    · simp only [Multiset.insert_eq_cons]
      exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
    · simp only [Multiset.insert_eq_cons]
      exact Multiset.cons_le_cons _ (by
        rw [Multiset.singleton_le]; simp)

/-- **Lemma 3.3(iv), converse, type (2,1)**: `⟨u²v⟩` and `⟨u², uv⟩` are twins. -/
theorem twins_u2v {s : Multiset α} {p q : MultisetPartition s} {u v : α} (huv : u ≠ v)
    (hp : nonunit p.blocks = {{u, u, v}}) (hq : nonunit q.blocks = {{u, u}, {u, v}}) :
    Twins p q := by
  have rp : rk p = 2 := by rw [rk_eq_of_nonunit hp]; rfl
  have rq : rk q = 2 := by rw [rk_eq_of_nonunit hq]; rfl
  refine ⟨ne_of_card_nonunit (by rw [hp, hq]; simp), by omega, by omega, ?_⟩
  apply same_lc_of (by omega)
  intro w hw
  obtain ⟨P, hP, hwP⟩ := rank_one_form w (by omega)
  rw [hwP, hp, hq, pack_single_iff, pack_single_iff]
  simp only [Multiset.mem_singleton, exists_eq_left, Multiset.insert_eq_cons, Multiset.mem_cons,
    exists_eq_or_imp]
  rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons, le_uuv_iff huv hP]
  constructor
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl
  · rintro (h | h)
    · left; exact Multiset.eq_of_le_of_card_le h (by rw [hP]; rfl)
    · right; exact Multiset.eq_of_le_of_card_le h (by rw [hP]; rfl)

/-- Rank-two non-unit data all of whose blocks are powers of `u`. -/
theorem rank_two_pow {N : Multiset (Multiset α)} {u : α} (h2 : ∀ E ∈ N, 2 ≤ E.card)
    (hu : ∀ E ∈ N, ∀ a ∈ E, a = u) (hr : N.sum.card - N.card = 2) :
    N = {{u, u, u}} ∨ N = {{u, u}, {u, u}} := by
  have hm := two_mul_card_le h2
  have hrep : ∀ E ∈ N, E = Multiset.replicate E.card u :=
    fun E hE => Multiset.eq_replicate.mpr ⟨rfl, hu E hE⟩
  have hc : N.card = 1 ∨ N.card = 2 := by
    rcases Nat.lt_or_ge N.card 1 with h0 | h1
    · have : N = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [this] at hr; simp at hr
    · omega
  rcases hc with hc | hc
  · obtain ⟨P, rfl⟩ := Multiset.card_eq_one.mp hc
    simp at hr
    have hP : P.card = 3 := by have := h2 P (by simp); omega
    left
    rw [hrep P (by simp), hP]; rfl
  · obtain ⟨P1, P2, rfl⟩ := Multiset.card_eq_two.mp hc
    have h1 := h2 P1 (by simp)
    have h2' := h2 P2 (by simp)
    simp at hr
    right
    rw [hrep P1 (by simp), hrep P2 (by simp), show P1.card = 2 by omega,
      show P2.card = 2 by omega]
    rfl

theorem all_u_of_pack {N W : Multiset (Multiset α)} {u : α} (h : Pack N W)
    (hW : ∀ F ∈ W, ∀ a ∈ F, a = u) : ∀ E ∈ N, ∀ a ∈ E, a = u := by
  intro E hE a ha
  obtain ⟨F, hF, hEF⟩ := pack_block_le h hE
  exact hW F hF a (Multiset.mem_of_le hEF ha)

/-- **Lemma 3.3(iv), converse, type (4)**: `⟨u⁴⟩` and `⟨u³, u²⟩` are twins. -/
theorem twins_u4 {s : Multiset α} {p q : MultisetPartition s} (u : α)
    (hp : nonunit p.blocks = {{u, u, u, u}}) (hq : nonunit q.blocks = {{u, u, u}, {u, u}}) :
    Twins p q := by
  have rp : rk p = 3 := by rw [rk_eq_of_nonunit hp]; rfl
  have rq : rk q = 3 := by rw [rk_eq_of_nonunit hq]; rfl
  refine ⟨ne_of_card_nonunit (by rw [hp, hq]; simp), by omega, by omega, ?_⟩
  apply same_lc_of (by omega)
  intro w hw
  have hr : (nonunit w.blocks).sum.card - (nonunit w.blocks).card = 2 := by
    rw [← rk_of_nonunit w rfl]; omega
  have both : nonunit w.blocks = {{u, u, u}} ∨ nonunit w.blocks = {{u, u}, {u, u}} →
      Pack (nonunit w.blocks) {{u, u, u, u}} ∧ Pack (nonunit w.blocks) {{u, u, u}, {u, u}} := by
    rintro (h | h) <;> rw [h]
    · refine ⟨pack_one' ?_, pack_single_of_le (by simp) le_rfl⟩
      simp only [Multiset.sum_singleton, Multiset.insert_eq_cons]
      exact Multiset.le_cons_self _ _
    · refine ⟨pack_one' (le_of_eq ?_), pack_pair' ?_ le_rfl⟩
      · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
        rfl
      · simp only [Multiset.insert_eq_cons]
        exact Multiset.le_cons_self _ _
  rw [hp, hq]
  constructor
  · intro h
    exact (both (rank_two_pow (nonunit_two w)
      (all_u_of_pack h (by intro F hF a ha; simp at hF; rw [hF] at ha; simpa using ha)) hr)).2
  · intro h
    exact (both (rank_two_pow (nonunit_two w)
      (all_u_of_pack h (by
        intro F hF a ha
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
        rcases hF with rfl | rfl <;> simpa using ha)) hr)).1

end twinsConv

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section lemmaR

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A multi element with two different simple lower covers has rank two. -/
theorem rk_two_of_two_simple_covers {t : Multiset β} {z w1 w2 : MultisetPartition t}
    (hz : IsMulti z) {G1 G2 : Multiset β} (h1 : nonunit w1.blocks = {G1})
    (h2 : nonunit w2.blocks = {G2}) (hG : G1 ≠ G2) (c1 : w1 ⋖ z) (c2 : w2 ⋖ z) : rk z = 2 := by
  obtain ⟨M1, hM1, hz1⟩ := simple_cov_multi hz h1 c1
  obtain ⟨M2, hM2, hz2⟩ := simple_cov_multi hz h2 c2
  have hG2 : G2 = M1 := by
    have : G2 ∈ ({M1, G1} : Multiset (Multiset β)) := by rw [← hz1, hz2]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
    exact this.resolve_right (Ne.symm hG)
  have hG1 : G1 = M2 := by
    have : G1 ∈ ({M2, G2} : Multiset (Multiset β)) := by rw [← hz2, hz1]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
    exact this.resolve_right hG
  rw [rk_of_nonunit z hz1]
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
    Multiset.card_add, Multiset.card_cons, Multiset.card_singleton]
  rw [hG1, hM1, hM2]

theorem not_bad_simple {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} {Φ : Set.Iic x ≃o Set.Iic y} {e : Set.Iic x} (h : ¬ IsBad Φ e)
    (he : IsSimple e.1) : IsSimple (Φ e).1 :=
  (not_not.mp h).mp he

/-- The images of the simple lower covers `⟨D - c⟩` of a simple element of minimal bad rank. -/
theorem img_cov {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x) {D : Multiset α}
    (he : nonunit e.1.blocks = {D}) (hD3 : 3 ≤ D.card)
    (hmin : ∀ e' : Set.Iic x, rk e'.1 < rk e.1 → ¬ IsBad Φ e') {c : α} (hc : c ∈ D) :
    ∃ w : Set.Iic x, nonunit w.1.blocks = {D.erase c} ∧ IsSimple (Φ w).1 ∧
      (Φ w).1 ⋖ (Φ e).1 := by
  obtain ⟨w, hw, hwe⟩ := cover_erase he hD3 hc
  let w' : Set.Iic x := ⟨w, hwe.le.trans e.2⟩
  have hws : IsSimple w'.1 := by unfold IsSimple; rw [hw]; rfl
  have hcov : w' ⋖ e := covBy_iic.mpr hwe
  refine ⟨w', hw, not_bad_simple (hmin w' (show rk w < rk e.1 by rw [rk_covBy hwe]; omega)) hws, ?_⟩
  exact covBy_iic.mp ((apply_covBy_apply_iff Φ).mpr hcov)

theorem two_covers_ne {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) {w1 w2 : Set.Iic x} {D : Multiset α}
    {c1 c2 : α} (hc1 : c1 ∈ D) (h12 : c1 ≠ c2) (h1 : nonunit w1.1.blocks = {D.erase c1})
    (h2 : nonunit w2.1.blocks = {D.erase c2}) {G1 G2 : Multiset β}
    (g1 : nonunit (Φ w1).1.blocks = {G1}) (g2 : nonunit (Φ w2).1.blocks = {G2}) : G1 ≠ G2 := by
  intro hG
  have hw : w1 = w2 := by
    apply Φ.injective
    apply Subtype.ext
    apply eq_of_nonunit_eq
    rw [g1, g2, hG]
  have := congrArg (fun w : Set.Iic x => nonunit w.1.blocks) hw
  simp only [h1, h2, Multiset.singleton_inj] at this
  have hc := congrArg (Multiset.count c1) this
  rw [Multiset.count_erase_self, Multiset.count_erase_of_ne h12] at hc
  have := Multiset.count_pos.mpr hc1
  omega

/-- **Lemma 6.3 (Lemma R).** Let `e = ⟨D⟩` be a simple element with non-simple image `Φ e`,
such that no element of smaller rank is bad. Then `D = u³` and `Φ e = ⟨m, m⟩`; or `D = u²v` and
`Φ e = ⟨m₁, m₂⟩` with `m₁ ≠ m₂` of degree two; or `D = u⁴`, `Φ e = ⟨w³, w²⟩` and
`Φ⟨u³⟩ = ⟨w³⟩`. -/
theorem lemmaR {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x) {D : Multiset α}
    (he : nonunit e.1.blocks = {D}) (hz : IsMulti (Φ e).1)
    (hmin : ∀ e' : Set.Iic x, rk e'.1 < rk e.1 → ¬ IsBad Φ e') :
    (∃ u, D = {u, u, u} ∧ ∃ m : Multiset β, m.card = 2 ∧ nonunit (Φ e).1.blocks = {m, m}) ∨
    (∃ u v, u ≠ v ∧ D = {u, u, v} ∧ ∃ m1 m2 : Multiset β, m1.card = 2 ∧ m2.card = 2 ∧
      m1 ≠ m2 ∧ nonunit (Φ e).1.blocks = {m1, m2}) ∨
    (∃ u, D = {u, u, u, u} ∧ ∃ w : β, nonunit (Φ e).1.blocks = {{w, w, w}, {w, w}} ∧
      ∀ e3 : Set.Iic x, nonunit e3.1.blocks = {{u, u, u}} →
        nonunit (Φ e3).1.blocks = {{w, w, w}}) := by
  have hD2 : 2 ≤ D.card := two_le_of_nonunit e.1 D (by rw [he]; simp)
  obtain ⟨E⟩ := iic_simple_iso e.1 hD2 he
  let Ez : Set.Iic (Φ e).1 ≃o MultisetPartition D := (restrictIso Φ e).symm.trans E
  have hsh : shape D ∈ XS := by
    by_contra h
    exact theoremC D h t (Φ e).1 hz Ez
  have hD3 := card_of_XS hsh
  have hrk : rk (Φ e).1 = D.card - 1 := by rw [rk_iso_iic, rk_single he]
  -- two different colours give two different simple lower covers of `Φ e`
  have two : ∀ c1 ∈ D, ∀ c2 ∈ D, c1 ≠ c2 → rk (Φ e).1 = 2 := by
    intro c1 hc1 c2 hc2 h12
    obtain ⟨w1, h1, s1, cv1⟩ := img_cov Φ e he hD3 hmin hc1
    obtain ⟨w2, h2, s2, cv2⟩ := img_cov Φ e he hD3 hmin hc2
    obtain ⟨G1, g1⟩ := Multiset.card_eq_one.mp s1
    obtain ⟨G2, g2⟩ := Multiset.card_eq_one.mp s2
    exact rk_two_of_two_simple_covers hz g1 g2 (two_covers_ne Φ hc1 h12 h1 h2 g1 g2) cv1 cv2
  simp only [XS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsh
  rcases hsh with h | h | h | h | h
  · -- (2,1)
    obtain ⟨g, hg, hDg⟩ := explicit_two_gen h
    have hne : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
    have hD' : D = {g 0, g 0, g 1} := by rw [hDg]; rfl
    subst hD'
    obtain ⟨E1, E2, h1, h2, h12, hE⟩ := partner_two_one hne (Φ e).1 hz Ez
    exact Or.inr (Or.inl ⟨g 0, g 1, hne, rfl, E1, E2, h1, h2, h12, hE⟩)
  · -- (3)
    obtain ⟨g, hDg⟩ := eq_replicate_of_shape (0 : Fin 1) (by norm_num)
      (show shape (Multiset.replicate 3 (0 : Fin 1)) = shape D by
        rw [h]; exact shape_replicate' _ (by norm_num))
    subst hDg
    obtain ⟨m, hm, hmm⟩ := partner_three g (Φ e).1 hz Ez
    exact Or.inl ⟨g, rfl, m, hm, hmm⟩
  · -- (4)
    obtain ⟨g, hDg⟩ := eq_replicate_of_shape (0 : Fin 1) (by norm_num)
      (show shape (Multiset.replicate 4 (0 : Fin 1)) = shape D by
        rw [h]; exact shape_replicate' _ (by norm_num))
    subst hDg
    obtain ⟨w, hw⟩ := partner_four g (Φ e).1 hz Ez
    refine Or.inr (Or.inr ⟨g, rfl, w, ?_, ?_⟩)
    · rw [hw, Multiset.pair_comm]; rfl
    · intro e3 he3
      have hgD : g ∈ Multiset.replicate 4 g := Multiset.mem_replicate.mpr ⟨by norm_num, rfl⟩
      obtain ⟨w3, h3, s3, cv3⟩ := img_cov Φ e he hD3 hmin hgD
      have he3w : e3 = w3 := by
        apply Subtype.ext
        apply eq_of_nonunit_eq
        rw [he3, h3, show (Multiset.replicate 4 g).erase g = Multiset.replicate 3 g from
          erase_rep g 3]
        rfl
      subst he3w
      obtain ⟨G, hG⟩ := Multiset.card_eq_one.mp s3
      obtain ⟨M, hM, hzM⟩ := simple_cov_multi hz hG cv3
      rw [hw] at hzM
      have hGm : G ∈ ({Multiset.replicate 2 w, Multiset.replicate 3 w} : Multiset (Multiset β)) := by
        rw [hzM]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hGm
      rcases hGm with hG2 | hG3
      · exfalso
        have hMm : M ∈ ({Multiset.replicate 2 w, Multiset.replicate 3 w} : Multiset (Multiset β)) := by
          rw [hzM]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hMm
        rcases hMm with hM2 | hM3
        · -- `{M, G} = {w², w²}` would force `w² = w³`
          rw [hM2, hG2] at hzM
          have := congrArg (fun N : Multiset (Multiset β) => (N.map Multiset.card).sum) hzM
          simp at this
        · rw [hM3] at hM; simp at hM
      · rw [hG, hG3]; rfl
  · -- (3,1)
    obtain ⟨g, hg, hDg⟩ := explicit_two_gen h
    have hne : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
    have := two (g 0) (by rw [hDg]; simp) (g 1) (by rw [hDg]; simp) hne
    rw [hrk, hDg] at this
    simp at this
  · -- (4,1)
    obtain ⟨g, hg, hDg⟩ := explicit_two_gen h
    have hne : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
    have := two (g 0) (by rw [hDg]; simp) (g 1) (by rw [hDg]; simp) hne
    rw [hrk, hDg] at this
    simp at this

/-- The bad elements of `Φ⁻¹` are the images of those of `Φ`. -/
theorem isBad_symm {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x) :
    IsBad Φ.symm (Φ e) ↔ IsBad Φ e := by
  unfold IsBad
  rw [OrderIso.symm_apply_apply]
  constructor <;> intro h h' <;> exact h h'.symm

end lemmaR

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section lemmaS2

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- `lemma64_t1` without the hypothesis `Partner41`. -/
theorem lemma64_t1' (u v : α) (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : nonunit x.blocks = {{u, u}, {u, u, u, v}}) {t : Multiset β}
    (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    (nonunit z.1.blocks = {{u, u, v}} → IsSimple (Φ z).1) ∧
      (nonunit z.1.blocks = {{u, u, u, v}} →
        IsSimple (Φ z).1 ∨ ∃ a b, a ≠ b ∧ nonunit y.blocks = {{a, a, a, a, b}}) :=
  lemma64_t1 (partner41_holds β) u v huv x hx y Φ z

/-- `lemma64_t2` without the hypothesis `Partner41`. -/
theorem lemma64_t2' (u v : α) (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : nonunit x.blocks = {{u, u}, {u, u, u, u, v}}) {t : Multiset β}
    (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    (nonunit z.1.blocks = {{u, u, v}} → IsSimple (Φ z).1) ∧
      (nonunit z.1.blocks = {{u, u, u, u, v}} → IsSimple (Φ z).1) :=
  lemma64_t2 (partner41_holds β) u v huv x hx y Φ z

theorem exists_below {s : Multiset α} {x : MultisetPartition s} (N : Multiset (Multiset α))
    (hN : ∀ E ∈ N, 2 ≤ E.card) (hp : Pack N (nonunit x.blocks)) :
    ∃ w : Set.Iic x, nonunit w.1.blocks = N := by
  have hs : N.sum ≤ s := hp.sum_le.trans (nonunit_sum_le x)
  have hn := nonunit_ofNonunit s N hN hs
  exact ⟨⟨ofNonunit s N hN hs, by rw [Set.mem_Iic, le_iff_pack, hn]; exact hp⟩, hn⟩

theorem card_le_of_XA {B : Multiset α} (h : shape B ∈ XA) : B.card ≤ 5 := by
  rw [← card_eq_sum_shape]
  simp only [XA, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  rcases h with h | h | h | h | h | h <;> rw [h] <;> simp

theorem pack_two_members {W : Multiset (Multiset α)} {B C A1 A2 : Multiset α} (hB : B ∈ W)
    (hC : C ∈ W.erase B) (h1 : A1 ≤ C) (h2 : A2 ≤ B) : Pack {A1, A2} W := by
  have hW : W = B ::ₘ C ::ₘ (W.erase B).erase C := by
    rw [Multiset.cons_erase hC, Multiset.cons_erase hB]
  have := pack_two (N1 := {A2}) (N2 := {A1}) (F1 := B) (F2 := C) ((W.erase B).erase C)
    (by rw [Multiset.sum_singleton]; exact h2) (by rw [Multiset.sum_singleton]; exact h1)
  rw [Multiset.singleton_add] at this
  have e : ({A1, A2} : Multiset (Multiset α)) = A2 ::ₘ {A1} := Multiset.pair_comm A1 A2
  rw [e, hW]
  exact this

theorem rep2_le {a : α} {C : Multiset α} (h : 2 ≤ C.count a) : ({a, a} : Multiset α) ≤ C :=
  Multiset.le_count_iff_replicate_le.mp h

theorem tb41 (a b : α) : tb a b 4 1 = {a, a, a, a, b} := rfl
theorem tb31 (a b : α) : tb a b 3 1 = {a, a, a, b} := rfl

/-- **Lemma 6.4, case (4,1).** If `x` is in normal form, `Φ⟨u⁴v⟩` is simple. -/
theorem lemmaS2_41 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (e : Set.Iic x) {D : Multiset α} (he : nonunit e.1.blocks = {D}) (hD : shape D = {4, 1}) :
    IsSimple (Φ e).1 := by
  obtain ⟨a, b, hab, rfl⟩ := eq_of_shape41 hD
  obtain ⟨B, hB, hDB⟩ := block_le_of_le e.2
    (show ({a, a, a, a, b} : Multiset α) ∈ nonunit e.1.blocks by rw [he]; simp)
  have hBM : InM x B := ⟨two_le_of_nonunit x B hB, B, Multiset.mem_of_mem_filter hB, le_rfl⟩
  by_cases hBX : shape B ∈ XA
  swap
  · exact lemmaP Φ hBM hBX e he hDB
  have hBD : B = {a, a, a, a, b} := by
    have h5 := card_le_of_XA hBX
    exact (Multiset.eq_of_le_of_card_le hDB (by simp at h5 ⊢; omega)).symm
  subst hBD
  obtain ⟨C, hC, hCa⟩ := hxN.1 a b 4 1 (Or.inr rfl) le_rfl (Or.inr hab) (by rw [tb41]; exact hB)
  rw [tb41] at hC
  obtain ⟨w, hw⟩ := exists_below {{a, a}, {a, a, a, a, b}}
    (by
      intro E hE
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
      rcases hE with rfl | rfl <;> simp)
    (pack_two_members hB hC (rep2_le hCa) le_rfl)
  have hew : e.1 ≤ w.1 := by
    rw [le_iff_pack, he, hw]
    exact pack_single_of_le (by simp) le_rfl
  exact (lemma64_t2' a b hab w.1 hw (Φ w).1 (restrictIso Φ w) ⟨e.1, hew⟩).2 he

/-- **Lemma 6.4, case (3,1).** If `x` and `y` are in normal form, `Φ⟨u³v⟩` is simple. -/
theorem lemmaS2_31 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (e : Set.Iic x) {D : Multiset α} (he : nonunit e.1.blocks = {D}) (hD : shape D = {3, 1}) :
    IsSimple (Φ e).1 := by
  obtain ⟨g, hg, hDg⟩ := explicit_two_gen hD
  have hab : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
  set a := g 0
  set b := g 1
  have hD' : D = {a, a, a, b} := by rw [hDg]; rfl
  subst hD'
  obtain ⟨B, hB, hDB⟩ := block_le_of_le e.2
    (show ({a, a, a, b} : Multiset α) ∈ nonunit e.1.blocks by rw [he]; simp)
  have hBM : InM x B := ⟨two_le_of_nonunit x B hB, B, Multiset.mem_of_mem_filter hB, le_rfl⟩
  by_cases hBX : shape B ∈ XA
  swap
  · exact lemmaP Φ hBM hBX e he hDB
  -- `B = a³b` or `B = a⁴b`; in both cases another member has `a`-degree `≥ 2`
  have hBk : ∃ k, (k = 3 ∨ k = 4) ∧ B = tb a b k 1 := by
    have h5 := card_le_of_XA hBX
    have h4 : 4 ≤ B.card := by have := Multiset.card_le_card hDB; simpa using this
    rcases Nat.lt_or_ge B.card 5 with hlt | hge
    · exact ⟨3, Or.inl rfl, (Multiset.eq_of_le_of_card_le hDB (by simp; omega)).symm⟩
    · obtain ⟨c, hc⟩ : ∃ c, c ∈ B - {a, a, a, b} := by
        apply Multiset.exists_mem_of_ne_zero
        intro h0
        have := Multiset.card_le_card (tsub_eq_zero_iff_le.mp h0)
        simp at this; omega
      have hle := le_erase_of_mem_sub hDB hc
      have hcB : c ∈ B := Multiset.mem_of_le (Multiset.sub_le_self _ _) hc
      have hBe : B = c ::ₘ {a, a, a, b} := by
        have hce := Multiset.card_erase_add_one hcB
        have := Multiset.eq_of_le_of_card_le hle (by simp at hce ⊢; omega)
        rw [← Multiset.cons_erase hcB, ← this]
      by_cases hca : c = a
      · refine ⟨4, Or.inr rfl, ?_⟩
        rw [hBe, hca]; rfl
      by_cases hcb : c = b
      · exfalso
        have : B = (P2 3 2).map ![a, b] := by
          rw [hBe, hcb, P2_map]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show (Multiset.replicate 3 a + Multiset.replicate 2 b) =
            b ::ₘ (Multiset.replicate 3 a + Multiset.replicate 1 b) from
            (cons_rep_right b 1 _).symm]
          rfl
        rw [this, shape_map_inj (inj2 hab)] at hBX
        exact absurd hBX (by decide)
      · exfalso
        have : B = (P3 3).map ![a, b, c] := by
          rw [hBe, P3_map]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          rw [← cons_new]
          rfl
        rw [this, shape_map_inj (inj3 hab (Ne.symm hca) (Ne.symm hcb))] at hBX
        exact absurd hBX (by decide)
  obtain ⟨k, hk, hBk⟩ := hBk
  obtain ⟨C, hC, hCa⟩ := hxN.1 a b k 1 hk le_rfl (Or.inr hab) (by rw [← hBk]; exact hB)
  rw [← hBk] at hC
  have hDB' : ({a, a, a, b} : Multiset α) ≤ B := hDB
  obtain ⟨w, hw⟩ := exists_below {{a, a}, {a, a, a, b}}
    (by
      intro E hE
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
      rcases hE with rfl | rfl <;> simp)
    (pack_two_members hB hC (rep2_le hCa) hDB')
  have hew : e.1 ≤ w.1 := by
    rw [le_iff_pack, he, hw]
    exact pack_single_of_le (by simp) le_rfl
  rcases (lemma64_t1' a b hab w.1 hw (Φ w).1 (restrictIso Φ w) ⟨e.1, hew⟩).2 he with h | h
  · exact h
  · -- `Φ t₁ = ⟨a'⁴b'⟩` is then a bad simple element of `Φ⁻¹` of shape `(4,1)`
    exfalso
    obtain ⟨a', b', hab', hy1⟩ := h
    have hsh : shape ({a', a', a', a', b'} : Multiset β) = {4, 1} := by
      have : ({a', a', a', a', b'} : Multiset β) = (P2 4 1).map ![a', b'] := by
        rw [P2_map]; rfl
      rw [this, shape_map_inj (inj2 hab')]
      decide
    have := lemmaS2_41 hyN Φ.symm (Φ w) hy1 hsh
    rw [OrderIso.symm_apply_apply] at this
    unfold IsSimple at this
    rw [hw] at this
    simp at this

/-- **Lemma 6.4 (Lemma S2).** For `x`, `y` in normal form, no simple element `⟨D⟩` with
`shape D ∈ {(3,1),(4,1)}` is bad, for `Φ` or for `Φ⁻¹`. -/
theorem lemmaS2 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) :
    (∀ (e : Set.Iic x) (D : Multiset α), nonunit e.1.blocks = {D} →
      (shape D = {3, 1} ∨ shape D = {4, 1}) → ¬ IsBad Φ e) ∧
    (∀ (e : Set.Iic y) (D : Multiset β), nonunit e.1.blocks = {D} →
      (shape D = {3, 1} ∨ shape D = {4, 1}) → ¬ IsBad Φ.symm e) := by
  constructor
  · intro e D he hD hbad
    have hs : IsSimple (Φ e).1 := by
      rcases hD with hD | hD
      · exact lemmaS2_31 hxN hyN Φ e he hD
      · exact lemmaS2_41 hxN Φ e he hD
    exact hbad ⟨fun _ => hs, fun _ => by unfold IsSimple; rw [he]; rfl⟩
  · intro e D he hD hbad
    have hs : IsSimple (Φ.symm e).1 := by
      rcases hD with hD | hD
      · exact lemmaS2_31 hyN hxN Φ.symm e he hD
      · exact lemmaS2_41 hyN Φ.symm e he hD
    exact hbad ⟨fun _ => hs, fun _ => by unfold IsSimple; rw [he]; rfl⟩

end lemmaS2

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

/-- The three types of twin pairs `(p, q)` of Lemma 3.3(iv): `k = 0` is `(⟨u³⟩, ⟨u²,u²⟩)`,
`k = 1` is `(⟨u²v⟩, ⟨u²,uv⟩)`, `k = 2` is `(⟨u⁴⟩, ⟨u³,u²⟩)` (given by the non-unit blocks). -/
def TwinOf {γ : Type*} (k : ℕ) (P Q : Multiset (Multiset γ)) : Prop :=
  (k = 0 ∧ ∃ u, P = {{u, u, u}} ∧ Q = {{u, u}, {u, u}}) ∨
  (k = 1 ∧ ∃ u v, u ≠ v ∧ P = {{u, u, v}} ∧ Q = {{u, u}, {u, v}}) ∨
  (k = 2 ∧ ∃ u, P = {{u, u, u, u}} ∧ Q = {{u, u, u}, {u, u}})

section theoremA

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem twins_symm {s : Multiset α} {p q : MultisetPartition s} (h : Twins p q) : Twins q p :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun w => (h.2.2.2 w).symm⟩

theorem xa_cases {B : Multiset α} (h : shape B ∈ XA) :
    (∃ m, (m = 2 ∨ m = 3 ∨ m = 4) ∧ ∃ a b : α, a ≠ b ∧
      B = Multiset.replicate m a + Multiset.replicate 1 b) ∨
    (∃ m, (m = 3 ∨ m = 4 ∨ m = 5) ∧ ∃ a : α, B = Multiset.replicate m a) := by
  have two : ∀ m, shape B = {m, 1} → ∃ a b : α, a ≠ b ∧
      B = Multiset.replicate m a + Multiset.replicate 1 b := by
    intro m hm
    obtain ⟨g, hg, hB⟩ := explicit_two_gen hm
    exact ⟨g 0, g 1, fun h' => absurd (hg h') (by decide), hB⟩
  have one : ∀ m, 1 ≤ m → shape B = {m} → ∃ a : α, B = Multiset.replicate m a := by
    intro m hm1 hm
    exact eq_replicate_of_shape (0 : Fin 1) hm1
      (by rw [hm]; exact shape_replicate' _ hm1)
  simp only [XA, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨2, Or.inl rfl, two 2 h⟩
  · exact Or.inr ⟨3, Or.inl rfl, one 3 (by norm_num) h⟩
  · exact Or.inr ⟨4, Or.inr (Or.inl rfl), one 4 (by norm_num) h⟩
  · exact Or.inl ⟨3, Or.inr (Or.inl rfl), two 3 h⟩
  · exact Or.inl ⟨4, Or.inr (Or.inr rfl), two 4 h⟩
  · exact Or.inr ⟨5, Or.inr (Or.inr rfl), one 5 (by norm_num) h⟩

/-- A member of shape in `X` with `u`-degree `k ∈ {3,4}` is `u^k v^ε`. -/
theorem tb_of_XA {B : Multiset α} {u : α} {k : ℕ} (hk : k = 3 ∨ k = 4) (hB : shape B ∈ XA)
    (hc : B.count u = k) : ∃ v e, e ≤ 1 ∧ (e = 0 ∨ u ≠ v) ∧ B = tb u v k e := by
  rcases xa_cases hB with ⟨m, hm, a, b, hab, rfl⟩ | ⟨m, hm, a, rfl⟩
  · rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at hc
    by_cases hau : a = u
    · subst hau
      rw [if_pos rfl, if_neg (Ne.symm hab)] at hc
      exact ⟨b, 1, le_rfl, Or.inr hab, by rw [tb, show k = m by omega]⟩
    · rw [if_neg hau] at hc
      split_ifs at hc <;> omega
  · rw [Multiset.count_replicate] at hc
    by_cases hau : a = u
    · subst hau
      rw [if_pos rfl] at hc
      exact ⟨a, 0, by norm_num, Or.inl rfl, by rw [tb, hc]; simp⟩
    · rw [if_neg hau] at hc; omega

/-- A member of shape in `X` above `u²v` with `u`-degree two is `u²v`. -/
theorem uuv_of_XA {B : Multiset α} {u v : α} (huv : u ≠ v) (hle : ({u, u, v} : Multiset α) ≤ B)
    (hB : shape B ∈ XA) (hc : B.count u = 2) : B = {u, u, v} := by
  have hvB : v ∈ B := Multiset.mem_of_le hle (by simp)
  rcases xa_cases hB with ⟨m, hm, a, b, hab, rfl⟩ | ⟨m, hm, a, rfl⟩
  · rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at hc
    by_cases hau : a = u
    · subst hau
      rw [if_pos rfl, if_neg (Ne.symm hab)] at hc
      have hvb : v = b := by
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hvB
        rcases hvB with ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd h.symm huv
        · exact h
      subst hvb
      have hm2 : m = 2 := by omega
      subst hm2
      rfl
    · rw [if_neg hau] at hc
      split_ifs at hc <;> omega
  · have huB : u ∈ Multiset.replicate m a := Multiset.mem_of_le hle (by simp)
    rw [Multiset.eq_of_mem_replicate huB, Multiset.eq_of_mem_replicate hvB] at huv
    exact absurd rfl huv

theorem members_XA {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x) {D : Multiset α}
    (he : nonunit e.1.blocks = {D}) (hbad : IsBad Φ e) :
    ∃ B ∈ nonunit x.blocks, D ≤ B ∧ shape B ∈ XA := by
  obtain ⟨B, hB, hDB⟩ := block_le_of_le e.2 (show D ∈ nonunit e.1.blocks by rw [he]; simp)
  have hBM : InM x B := ⟨two_le_of_nonunit x B hB, B, Multiset.mem_of_mem_filter hB, le_rfl⟩
  exact ⟨B, hB, hDB, (lemmaP_bad Φ e he hbad).2 B hBM hDB⟩

theorem pack_into_member {W : Multiset (Multiset α)} {B : Multiset α} (hB : B ∈ W)
    {N : Multiset (Multiset α)} (h : N.sum ≤ B) : Pack N W := by
  rw [← Multiset.cons_erase hB]
  exact pack_one _ h

theorem pair_le_of_mem {u v : α} (huv : u ≠ v) {C : Multiset α} (hu : u ∈ C) (hv : v ∈ C) :
    ({u, v} : Multiset α) ≤ C := by
  rw [Multiset.le_iff_count]
  intro a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  by_cases hau : a = u
  · subst hau; simp [huv]; exact Multiset.count_pos.mpr hu
  · by_cases hav : a = v
    · subst hav; simp [hau]; exact Multiset.count_pos.mpr hv
    · simp [hau, hav]

theorem count_ge_of_le {D B : Multiset α} (h : D ≤ B) (u : α) : D.count u ≤ B.count u :=
  Multiset.le_iff_count.mp h u

/-- The twin of `⟨u^k⟩` (`k = 3, 4`) lies below `x` when `x` is normal and `⟨u^k⟩` is bad. -/
theorem twin_below_pow {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (e : Set.Iic x) {u : α} {k : ℕ} (hk : k = 3 ∨ k = 4)
    (he : nonunit e.1.blocks = {Multiset.replicate k u}) (hbad : IsBad Φ e) :
    ∃ q : Set.Iic x, nonunit q.1.blocks =
      {Multiset.replicate (k - 1) u, Multiset.replicate 2 u} := by
  obtain ⟨B, hB, hDB, hBX⟩ := members_XA Φ e he hbad
  have hcB : k ≤ B.count u := by
    have := count_ge_of_le hDB u
    rwa [Multiset.count_replicate_self] at this
  have h2 : ∀ E ∈ ({Multiset.replicate (k - 1) u, Multiset.replicate 2 u} :
      Multiset (Multiset α)), 2 ≤ E.card := by
    intro E hE
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
    rcases hE with rfl | rfl <;> simp <;> omega
  by_cases hbig : k + 1 ≤ B.count u
  · -- `u^{k+1} ≤ B` contains `u^{k-1} + u²`
    apply exists_below _ h2
    apply pack_into_member hB
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    rw [← Multiset.replicate_add]
    exact Multiset.le_count_iff_replicate_le.mp (by omega)
  · obtain ⟨v, ε, hε, huv, hBt⟩ := tb_of_XA (u := u) hk hBX (by omega)
    obtain ⟨C, hC, hCu⟩ := hxN.1 u v k ε hk hε huv (by rw [← hBt]; exact hB)
    rw [← hBt] at hC
    apply exists_below _ h2
    have := pack_two_members hB hC (A1 := Multiset.replicate 2 u)
      (A2 := Multiset.replicate (k - 1) u) (Multiset.le_count_iff_replicate_le.mp hCu)
      ((Multiset.replicate_le_replicate u).mpr (by omega) |>.trans hDB)
    rw [Multiset.pair_comm]
    exact this

/-- The twin `⟨u², uv⟩` of a bad `⟨u²v⟩` lies below a normal `x`. -/
theorem twin_below_uuv {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (e : Set.Iic x) {u v : α} (huv : u ≠ v) (he : nonunit e.1.blocks = {{u, u, v}})
    (hbad : IsBad Φ e) : ∃ q : Set.Iic x, nonunit q.1.blocks = {{u, u}, {u, v}} := by
  obtain ⟨B, hB, hDB, hBX⟩ := members_XA Φ e he hbad
  have h2 : ∀ E ∈ ({{u, u}, {u, v}} : Multiset (Multiset α)), 2 ≤ E.card := by
    intro E hE
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
    rcases hE with rfl | rfl <;> simp
  have hcB : 2 ≤ B.count u := by
    have := count_ge_of_le hDB u
    simp [Multiset.count_cons, Ne.symm huv] at this
    omega
  by_cases hbig : 3 ≤ B.count u
  · apply exists_below _ h2
    apply pack_into_member hB
    have hv := count_ge_of_le hDB v
    simp [Multiset.count_cons, huv] at hv
    rw [Multiset.le_iff_count]
    intro a
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    by_cases hau : a = u
    · subst hau; simp [huv]; omega
    · by_cases hav : a = v
      · subst hav; simp [hau]; omega
      · simp [hau, hav]
  · have hBe := uuv_of_XA huv hDB hBX (by omega)
    subst hBe
    obtain ⟨C, hC, hCi⟩ := hxN.2 u v huv hB
    apply exists_below _ h2
    by_cases hCu : 2 ≤ C.count u
    · exact pack_two_members hB hC (Multiset.le_count_iff_replicate_le.mp hCu)
        (by simp only [Multiset.insert_eq_cons]
            exact Multiset.cons_le_cons _ (by rw [Multiset.singleton_le]; simp))
    · -- `C` contains `u` and `v`
      have huC : u ∈ C ∧ v ∈ C := by
        have hcard := hCi
        have hsub : C ∩ {u, u, v} ≤ {u, u, v} := Multiset.inter_le_right
        have hcu : (C ∩ {u, u, v}).count u ≤ 1 := by
          rw [Multiset.count_inter]; omega
        constructor
        · by_contra hu
          have h0 : (C ∩ {u, u, v}).count u = 0 := by
            rw [Multiset.count_inter, Multiset.count_eq_zero.mpr hu]; simp
          have hle : C ∩ {u, u, v} ≤ {v} := by
            rw [Multiset.le_iff_count]
            intro a
            by_cases hau : a = u
            · subst hau; rw [h0] <;> exact Nat.zero_le _
            · have := Multiset.le_iff_count.mp hsub a
              simp [Multiset.count_cons, hau] at this ⊢ <;> exact this
          have := Multiset.card_le_card hle
          rw [Multiset.card_singleton] at this; omega
        · by_contra hv
          have h0 : (C ∩ {u, u, v}).count v = 0 := by
            rw [Multiset.count_inter, Multiset.count_eq_zero.mpr hv]; simp
          have hle : C ∩ {u, u, v} ≤ {u} := by
            rw [Multiset.le_iff_count]
            intro a
            by_cases hav : a = v
            · subst hav; rw [h0] <;> exact Nat.zero_le _
            · by_cases hau : a = u
              · subst hau; simpa using hcu
              · have := Multiset.le_iff_count.mp hsub a
                simp [Multiset.count_cons, hau, hav] at this ⊢ <;> exact this
          have := Multiset.card_le_card hle
          rw [Multiset.card_singleton] at this; omega
      have hUC : ({u, v} : Multiset α) ≤ C := pair_le_of_mem huv huC.1 huC.2
      have := pack_two_members hB hC (A1 := {u, v}) (A2 := {u, u}) hUC
        (by simp only [Multiset.insert_eq_cons]
            exact Multiset.cons_le_cons _ (by rw [Multiset.singleton_le]; simp))
      rw [Multiset.pair_comm]
      exact this

end theoremA

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section theoremA2

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem card_mem_pair {γ : Type*} {X A B : Multiset γ} (h : X ∈ ({A, B} : Multiset (Multiset γ))) :
    X.card = A.card ∨ X.card = B.card := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The pairs of `TwinOf` are twins. -/
theorem twins_of_twinOf {s : Multiset α} {p q : MultisetPartition s} {k : ℕ}
    (h : TwinOf k (nonunit p.blocks) (nonunit q.blocks)) : Twins p q := by
  rcases h with ⟨-, u, hp, hq⟩ | ⟨-, u, v, huv, hp, hq⟩ | ⟨-, u, hp, hq⟩
  · exact twins_u3 u hp hq
  · exact twins_u2v huv hp hq
  · exact twins_u4 u hp hq

/-- The image of the twin `q` of a simple `p` with non-simple image is a simple twin of `Φ p`,
and the pair `(Φ q, Φ p)` is of one of the three types. -/
theorem cross_classify {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) {p q : Set.Iic x}
    (hpq : Twins p.1 q.1) (hz : IsMulti (Φ p).1) : ∃ u v : β,
      (nonunit (Φ q).1.blocks = {{u, u, u}} ∧ nonunit (Φ p).1.blocks = {{u, u}, {u, u}}) ∨
      (u ≠ v ∧ nonunit (Φ q).1.blocks = {{u, u, v}} ∧
        nonunit (Φ p).1.blocks = {{u, u}, {u, v}}) ∨
      (nonunit (Φ q).1.blocks = {{u, u, u, u}} ∧
        nonunit (Φ p).1.blocks = {{u, u, u}, {u, u}}) := by
  have h1 := twins_map Φ hpq
  have hqs : IsSimple (Φ q).1 := by
    rcases twins_type h1 with ⟨a, -⟩ | ⟨-, b⟩
    · exact (not_simple_multi a hz).elim
    · exact b
  exact twins_classify (twins_symm h1) hqs

/-- **Theorem 6.5 (Theorem A), simple case.** For `x`, `y` in normal form, a simple element
`p = ⟨D⟩` with non-simple image lies in a twin pair `(p, q)` of one of the three types, and
`Φ` maps it crosswise onto a twin pair `(Φ q, Φ p)` of the same type. -/
theorem theoremA_simple {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x)
    {D : Multiset α} (he : nonunit e.1.blocks = {D}) (hz : IsMulti (Φ e).1) :
    ∃ (q : Set.Iic x) (k : ℕ), TwinOf k (nonunit e.1.blocks) (nonunit q.1.blocks) ∧
      TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ e).1.blocks) := by
  have hes : IsSimple e.1 := by unfold IsSimple; rw [he]; rfl
  have hbad : IsBad Φ e := fun h => not_simple_multi (h.mp hes) hz
  have hD2 : 2 ≤ D.card := two_le_of_nonunit e.1 D (by rw [he]; simp)
  obtain ⟨E⟩ := iic_simple_iso e.1 hD2 he
  let Ez : Set.Iic (Φ e).1 ≃o MultisetPartition D := (restrictIso Φ e).symm.trans E
  have hsh : shape D ∈ XS := by
    by_contra h
    exact theoremC D h t (Φ e).1 hz Ez
  have hS2 := (lemmaS2 hxN hyN Φ).1 e D he
  simp only [XS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsh
  rcases hsh with h | h | h | h | h
  · -- type (2,1)
    obtain ⟨g, hg, hDg⟩ := explicit_two_gen h
    have hne : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
    have hD' : D = {g 0, g 0, g 1} := by rw [hDg]; rfl
    subst hD'
    obtain ⟨E1, E2, h1, h2, h12, hE⟩ := partner_two_one hne (Φ e).1 hz Ez
    obtain ⟨q, hq⟩ := twin_below_uuv hxN Φ e hne he hbad
    have hpq : TwinOf 1 (nonunit e.1.blocks) (nonunit q.1.blocks) :=
      Or.inr (Or.inl ⟨rfl, g 0, g 1, hne, he, hq⟩)
    obtain ⟨u, v, hc⟩ := cross_classify Φ (twins_of_twinOf hpq) hz
    rcases hc with ⟨-, hc⟩ | hc | ⟨-, hc⟩
    · exfalso
      rw [hE] at hc
      obtain ⟨a1, a2⟩ := eq_of_pair_gg' hc
      exact h12 (a1.trans a2.symm)
    · exact ⟨q, 1, hpq, Or.inr (Or.inl ⟨rfl, u, v, hc⟩)⟩
    · exfalso
      have : ({u, u, u} : Multiset β) ∈ ({E1, E2} : Multiset (Multiset β)) := by
        rw [← hE, hc]; simp
      rcases card_mem_pair this with h' | h' <;> simp at h' <;> omega
  · -- type (3)
    obtain ⟨g, hDg⟩ := eq_replicate_of_shape (0 : Fin 1) (by norm_num)
      (show shape (Multiset.replicate 3 (0 : Fin 1)) = shape D by
        rw [h]; exact shape_replicate' _ (by norm_num))
    subst hDg
    obtain ⟨m, hm, hmm⟩ := partner_three g (Φ e).1 hz Ez
    obtain ⟨q, hq⟩ := twin_below_pow hxN Φ e (Or.inl rfl) he hbad
    have hpq : TwinOf 0 (nonunit e.1.blocks) (nonunit q.1.blocks) :=
      Or.inl ⟨rfl, g, by rw [he]; rfl, by rw [hq]; rfl⟩
    obtain ⟨u, v, hc⟩ := cross_classify Φ (twins_of_twinOf hpq) hz
    rcases hc with hc | ⟨huv, -, hc⟩ | ⟨-, hc⟩
    · exact ⟨q, 0, hpq, Or.inl ⟨rfl, u, hc⟩⟩
    · exfalso
      rw [hmm] at hc
      obtain ⟨a1, a2⟩ := eq_of_pair_gg' hc.symm
      exact huv (pair_inj_left (a1.trans a2.symm))
    · exfalso
      rw [hmm] at hc
      obtain ⟨a1, a2⟩ := eq_of_pair_gg' hc.symm
      have := congrArg Multiset.card (a1.trans a2.symm)
      simp at this
  · -- type (4)
    obtain ⟨g, hDg⟩ := eq_replicate_of_shape (0 : Fin 1) (by norm_num)
      (show shape (Multiset.replicate 4 (0 : Fin 1)) = shape D by
        rw [h]; exact shape_replicate' _ (by norm_num))
    subst hDg
    obtain ⟨w, hw⟩ := partner_four g (Φ e).1 hz Ez
    obtain ⟨q, hq⟩ := twin_below_pow hxN Φ e (Or.inr rfl) he hbad
    have hpq : TwinOf 2 (nonunit e.1.blocks) (nonunit q.1.blocks) :=
      Or.inr (Or.inr ⟨rfl, g, by rw [he]; rfl, by rw [hq]; rfl⟩)
    obtain ⟨u, v, hc⟩ := cross_classify Φ (twins_of_twinOf hpq) hz
    have hw3 : Multiset.replicate 3 w ∈ nonunit (Φ e).1.blocks := by rw [hw]; simp
    rcases hc with ⟨-, hc⟩ | ⟨-, -, hc⟩ | hc
    · exfalso
      rw [hc] at hw3
      rcases card_mem_pair hw3 with h' | h' <;> simp at h'
    · exfalso
      rw [hc] at hw3
      rcases card_mem_pair hw3 with h' | h' <;> simp at h'
    · exact ⟨q, 2, hpq, Or.inr (Or.inr ⟨rfl, u, hc⟩)⟩
  · exact absurd (hS2 (Or.inl h)) (not_not.mpr hbad)
  · exact absurd (hS2 (Or.inr h)) (not_not.mpr hbad)

theorem rk_pos_of_simple {s : Multiset α} {p : MultisetPartition s} (h : IsSimple p) :
    1 ≤ rk p := by
  obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp h
  have := two_le_of_nonunit p D (by rw [hD]; simp)
  rw [rk_single hD]; omega

/-- **Theorem 6.5 (Theorem A).** For `x`, `y` in normal form and `Φ : ↓x ≅ ↓y`, every bad
element lies in a twin pair `(p, q)` (`p` simple) of one of the three types of Lemma 3.3(iv), and
`Φ` maps it crosswise onto a twin pair `(p', q') = (Φ q, Φ p)` of the same type. -/
theorem theoremA {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x)
    (hbad : IsBad Φ e) :
    ∃ (p q : Set.Iic x) (k : ℕ), (e = p ∨ e = q) ∧
      TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks) ∧
      TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks) ∧
      Twins p.1 q.1 ∧ Twins (Φ q).1 (Φ p).1 := by
  have fin : ∀ (p q : Set.Iic x) (k : ℕ), (e = p ∨ e = q) →
      TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks) →
      TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks) →
      ∃ (p q : Set.Iic x) (k : ℕ), (e = p ∨ e = q) ∧
        TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks) ∧
        TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks) ∧
        Twins p.1 q.1 ∧ Twins (Φ q).1 (Φ p).1 :=
    fun p q k h1 h2 h3 => ⟨p, q, k, h1, h2, h3, twins_of_twinOf h2, twins_of_twinOf h3⟩
  by_cases hes : IsSimple e.1
  · have hzs : ¬ IsSimple (Φ e).1 := fun h => hbad ⟨fun _ => h, fun _ => hes⟩
    have hz : IsMulti (Φ e).1 := by
      rcases simple_or_multi (show 1 ≤ rk (Φ e).1 by rw [rk_iso_iic]; exact rk_pos_of_simple hes)
        with h | h
      · exact absurd h hzs
      · exact h
    obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp hes
    obtain ⟨q, k, h1, h2⟩ := theoremA_simple hxN hyN Φ e hD hz
    exact fin e q k (Or.inl rfl) h1 h2
  · have hzs : IsSimple (Φ e).1 := by
      by_contra h
      exact hbad ⟨fun h' => absurd h' hes, fun h' => absurd h' h⟩
    have he : IsMulti e.1 := by
      rcases simple_or_multi (show 1 ≤ rk e.1 by
          rw [← rk_iso_iic Φ e]; exact rk_pos_of_simple hzs) with h | h
      · exact absurd h hes
      · exact h
    obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp hzs
    have hz' : IsMulti (Φ.symm (Φ e)).1 := by rw [OrderIso.symm_apply_apply]; exact he
    obtain ⟨q', k, h1, h2⟩ := theoremA_simple hyN hxN Φ.symm (Φ e) hD hz'
    rw [OrderIso.symm_apply_apply] at h2
    refine fin (Φ.symm q') e k (Or.inr rfl) h2 ?_
    rw [OrderIso.apply_symm_apply]
    exact h1

end theoremA2

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.partner41_holds
#print axioms OMA.S_oeis_a369713.lemma64_t1'
#print axioms OMA.S_oeis_a369713.lemma64_t2'
#print axioms OMA.S_oeis_a369713.simple_eq_of_lowerCovers
#print axioms OMA.S_oeis_a369713.twins_type
#print axioms OMA.S_oeis_a369713.twins_unique
#print axioms OMA.S_oeis_a369713.twins_lt_iff
#print axioms OMA.S_oeis_a369713.twins_map
#print axioms OMA.S_oeis_a369713.twins_classify
#print axioms OMA.S_oeis_a369713.twins_u3
#print axioms OMA.S_oeis_a369713.twins_u2v
#print axioms OMA.S_oeis_a369713.twins_u4
#print axioms OMA.S_oeis_a369713.lemmaP_core
#print axioms OMA.S_oeis_a369713.lemmaP
#print axioms OMA.S_oeis_a369713.lemmaP_five
#print axioms OMA.S_oeis_a369713.lemmaP_bad
#print axioms OMA.S_oeis_a369713.lemmaR
#print axioms OMA.S_oeis_a369713.lemmaS2_41
#print axioms OMA.S_oeis_a369713.lemmaS2_31
#print axioms OMA.S_oeis_a369713.lemmaS2
#print axioms OMA.S_oeis_a369713.theoremA_simple
#print axioms OMA.S_oeis_a369713.theoremA
#print axioms OMA.S_oeis_a369713.chk_411
