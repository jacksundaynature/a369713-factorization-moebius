import ClassificationUpper

/-!
# The upper intervals `[x, 1̂]` that are partition lattices

If `[x, 1̂] ≅ V_t` for some multiset `t` (of any colour type), then the blocks of `x` are free
(`free_of_ici_iso`). Hence `[x, 1̂] ≇ [y, 1̂]` when exactly one of `x.blocks`, `y.blocks` is
free, without any hypothesis on the shapes (`ici_not_iso_of_free_of_not_free`).

Proof outline: the counts `N_Q = #{y : ↓y ≅ Q}` for one-atom posets `Q` do not increase from
`V_W` to `[x, 1̂]` (`card_le_of_oneAtom`); for chains and for `V_(b)` they are computed from the
colour counts `c_b` (`chain_count`, `count_Vb_le`, `count_V4_le`); the atoms are preserved
(`atoms_le`) and so is the rank (`card_eq_of_ici_iso`). This forces equal shapes, so
`|[x, 1̂]| = |V_W|`, and `W` is free.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper2a

/-- `P` has at most one element covering a least element. -/
def OneAtom (P : Type*) [PartialOrder P] : Prop :=
  ∀ b a a' : P, (∀ c, b ≤ c) → b ⋖ a → b ⋖ a' → a = a'

theorem OneAtom.of_iso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    (h : OneAtom Q) : OneAtom P := by
  intro b a a' hb ha ha'
  apply e.injective
  refine h (e b) (e a) (e a') (fun c => ?_) ((apply_covBy_apply_iff e).mpr ha)
    ((apply_covBy_apply_iff e).mpr ha')
  have := e.monotone (hb (e.symm c))
  simpa using this

/-- Lower intervals along a monotone surjection with upward lifting whose fibres over the elements
below `f z` are trivial. -/
theorem iic_iso_of_fibre {P R : Type*} [PartialOrder P] [PartialOrder R] (f : P →o R)
    (hs : Function.Surjective f) (hl : ∀ a r, f a ≤ r → ∃ b, a ≤ b ∧ f b = r) (z : P)
    (hu : ∀ a, a ≤ z → ∀ b, f b = f a → b = a) :
    Nonempty (Set.Iic z ≃o Set.Iic (f z)) := by
  let g : Set.Iic z → Set.Iic (f z) := fun a => ⟨f a.1, f.monotone a.2⟩
  have hmap : ∀ a b : Set.Iic z, g a ≤ g b ↔ a ≤ b := by
    intro a b
    refine ⟨fun h => ?_, fun h => f.monotone h⟩
    obtain ⟨c, hac, hc⟩ := hl a.1 (f b.1) h
    have := hu b.1 b.2 c hc
    rw [this] at hac
    exact hac
  have hinj : Function.Injective g := by
    intro a b h
    have : f a.1 = f b.1 := congrArg Subtype.val h
    exact Subtype.ext (hu b.1 b.2 a.1 this)
  have hsurj : Function.Surjective g := by
    intro r
    obtain ⟨c, hc⟩ := hs r.1
    obtain ⟨b, hcb, hb⟩ := hl c (f z) (by rw [hc]; exact r.2)
    have := hu z le_rfl b hb
    rw [this] at hcb
    exact ⟨⟨c, hcb⟩, Subtype.ext hc⟩
  exact ⟨⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun {a b} => hmap a b⟩⟩

variable {α : Type*} [DecidableEq α] {s : Multiset α}

/-- Upward lifting for the standard map `V(x.blocks) → [x, 1̂]`. -/
theorem upMap_lift (x : MultisetPartition s) (P : MultisetPartition x.blocks) (y : Set.Ici x)
    (h : upMap x P ≤ y) : ∃ Q, P ≤ Q ∧ upMap x Q = y := by
  have h' : PRefines (P.blocks.map Multiset.sum) y.1.blocks := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨d, hd, hd'⟩ := lift_grouping Multiset.sum c P.blocks hc.symm
  have hne : ∀ D ∈ d.map Multiset.sum, D ≠ 0 := by
    intro D hD h0
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
    apply y.1.blocks_ne_zero (E.map Multiset.sum).sum
    · rw [← hc', ← hd']
      exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hE)
    · rw [← sum_sum_gen, h0]
      simp
  let P' : MultisetPartition x.blocks :=
    ⟨d.map Multiset.sum, by rw [← sum_sum_gen, hd, P.sum_blocks], hne⟩
  refine ⟨P', ⟨d, hd, rfl⟩, ?_⟩
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [upMap_blocks, ← hc', ← hd', Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro D _
  exact sum_sum_gen D

theorem map_sum_singletons {β : Type*} (M : Multiset (Multiset β)) :
    (singletons M).map Multiset.sum = M := by
  unfold singletons
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id M]
  apply Multiset.map_congr rfl
  intro a _
  simp

/-- The blocks of the image of `z` under the standard map, via the non-unit blocks of `z`. -/
theorem upFun_blocks_eq (x : MultisetPartition s) (z : MultisetPartition x.blocks) :
    (upFun x z).blocks =
      (nonunit z.blocks).map Multiset.sum + (x.blocks - (nonunit z.blocks).sum) := by
  show z.blocks.map Multiset.sum = _
  conv_lhs => rw [nonunit_add_units z]
  rw [Multiset.map_add, map_sum_singletons]

/-- **Lemma 1** (injectivity on the atoms): two pairs of blocks with the same merge are equal. -/
theorem pair_eq_of_merge_eq (x : MultisetPartition s) {P P' : Multiset (Multiset α)}
    (hP : P.card = 2) (hP' : P'.card = 2) (hPW : P ≤ x.blocks) (hP'W : P' ≤ x.blocks)
    (h : P.sum ::ₘ (x.blocks - P) = P'.sum ::ₘ (x.blocks - P')) : P = P' := by
  have h2 : P.sum ::ₘ P' = P'.sum ::ₘ P := by
    have hl : P.sum ::ₘ (x.blocks - P) + P + P' = (P.sum ::ₘ P') + x.blocks := by
      simp only [Multiset.cons_add]
      rw [tsub_add_cancel_of_le hPW, add_comm]
    have hr : P'.sum ::ₘ (x.blocks - P') + P + P' = (P'.sum ::ₘ P) + x.blocks := by
      simp only [Multiset.cons_add]
      rw [add_assoc, add_comm P P', ← add_assoc, tsub_add_cancel_of_le hP'W, add_comm]
    have : P.sum ::ₘ (x.blocks - P) + P + P' = P'.sum ::ₘ (x.blocks - P') + P + P' := by rw [h]
    rw [hl, hr] at this
    exact add_right_cancel this
  by_cases he : P.sum = P'.sum
  · rw [he] at h2
    exact (Multiset.cons_inj_right _).mp h2.symm
  · exfalso
    have hm : P.sum ∈ P := by
      have : P.sum ∈ P'.sum ::ₘ P := by rw [← h2]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp this with h | h
      · exact absurd h he
      · exact h
    obtain ⟨B, C, rfl⟩ := Multiset.card_eq_two.mp hP
    have hB : B ≠ 0 := x.blocks_ne_zero B (Multiset.mem_of_le hPW (by simp))
    have hC : C ≠ 0 := x.blocks_ne_zero C (Multiset.mem_of_le hPW (by simp))
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with hm | hm
    · apply hC
      have := congrArg Multiset.card hm
      rw [Multiset.card_add] at this
      exact Multiset.card_eq_zero.mp (by omega)
    · apply hB
      have := congrArg Multiset.card hm
      rw [Multiset.card_add] at this
      exact Multiset.card_eq_zero.mp (by omega)

/-- The atom of `V(x.blocks)` merging the pair `P`. -/
noncomputable def pairElem (x : MultisetPartition s) (P : Multiset (Multiset α)) (hP : P.card = 2)
    (hPW : P ≤ x.blocks) : MultisetPartition x.blocks :=
  ofNonunit x.blocks {P} (by simp [hP]) (by simpa using hPW)

theorem upFun_pairElem (x : MultisetPartition s) (P : Multiset (Multiset α)) (hP : P.card = 2)
    (hPW : P ≤ x.blocks) :
    (upFun x (pairElem x P hP hPW)).blocks = P.sum ::ₘ (x.blocks - P) := by
  rw [upFun_blocks_eq, pairElem, nonunit_ofNonunit]
  simp

theorem x_covBy_pairElem (x : MultisetPartition s) (P : Multiset (Multiset α)) (hP : P.card = 2)
    (hPW : P ≤ x.blocks) : x ⋖ upFun x (pairElem x P hP hPW) := by
  rw [covBy_iff_card]
  refine ⟨le_upFun x _, ?_⟩
  rw [upFun_pairElem, Multiset.card_cons, Multiset.card_sub hPW, hP]
  have := Multiset.card_le_card hPW
  omega

/-- The non-unit blocks of `z` contain no two different pairs. -/
def Thin {γ : Type*} {t : Multiset γ} (z : MultisetPartition t) : Prop :=
  ∀ G ∈ nonunit z.blocks, ∀ G' ∈ nonunit z.blocks, ∀ E F : Multiset γ, E ≤ G → F ≤ G' →
    E.card = 2 → F.card = 2 → E = F

omit [DecidableEq α] in
/-- Covers in `V_s` stay covers in a lower interval of the upper interval. -/
theorem covBy_iic_ici {x y : MultisetPartition s} {hy : x ≤ y} (a b : Set.Iic (⟨y, hy⟩ : Set.Ici x))
    (h : a.1.1 ⋖ b.1.1) : a ⋖ b := by
  refine ⟨h.1, fun c h1 h2 => h.2 h1 h2⟩

/-- Below an element with one atom, the preimages are thin. -/
theorem thin_of_oneAtom (x : MultisetPartition s) (y : Set.Ici x) (hy : OneAtom (Set.Iic y))
    (z : MultisetPartition x.blocks) (hz : upMap x z ≤ y) : Thin z := by
  intro G hG G' hG' E F hEG hFG' hE hF
  have hEW : E ≤ x.blocks := hEG.trans ((Multiset.le_sum_of_mem hG).trans (nonunit_sum_le z))
  have hFW : F ≤ x.blocks := hFG'.trans ((Multiset.le_sum_of_mem hG').trans (nonunit_sum_le z))
  have hpe : pairElem x E hE hEW ≤ z := by
    rw [le_iff_pack, pairElem, nonunit_ofNonunit]
    exact pack_single_of_le hG hEG
  have hpf : pairElem x F hF hFW ≤ z := by
    rw [le_iff_pack, pairElem, nonunit_ofNonunit]
    exact pack_single_of_le hG' hFG'
  let b : Set.Iic y := ⟨⟨x, Set.mem_Ici.mpr le_rfl⟩, y.2⟩
  let a : Set.Iic y := ⟨upMap x (pairElem x E hE hEW), (upMap x).monotone hpe |>.trans hz⟩
  let a' : Set.Iic y := ⟨upMap x (pairElem x F hF hFW), (upMap x).monotone hpf |>.trans hz⟩
  have hb : ∀ c : Set.Iic y, b ≤ c := fun c => c.1.2
  have := hy b a a' hb (covBy_iic_ici b a (x_covBy_pairElem x E hE hEW))
    (covBy_iic_ici b a' (x_covBy_pairElem x F hF hFW))
  have h2 : (upFun x (pairElem x E hE hEW)).blocks = (upFun x (pairElem x F hF hFW)).blocks :=
    congrArg (fun w : Set.Iic y => w.1.1.blocks) this
  rw [upFun_pairElem, upFun_pairElem] at h2
  exact pair_eq_of_merge_eq x hE hF hEW hFW h2

/-- A non-unit multiset all of whose pairs are `P`: it is `P`, or `P = d²` and it is a power of `d`. -/
theorem block_of_pairs {γ : Type*} [DecidableEq γ] {G P : Multiset γ} (hG : 2 ≤ G.card)
    (h : ∀ E ≤ G, E.card = 2 → E = P) :
    G = P ∨ ∃ d, P = Multiset.replicate 2 d ∧ G = Multiset.replicate G.card d := by
  by_cases hn : G.Nodup
  · left
    by_cases h2 : G.card = 2
    · exact h G le_rfl h2
    · exfalso
      have h3 : 3 ≤ G.card := by omega
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
      obtain ⟨G1, rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.card_cons] at h3
      obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G1.card by omega)
      obtain ⟨G2, rfl⟩ := Multiset.exists_cons_of_mem hc
      rw [Multiset.card_cons] at h3
      obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G2.card by omega)
      obtain ⟨G3, rfl⟩ := Multiset.exists_cons_of_mem he
      have hac : a ≠ c := by
        intro hh; subst hh; simp at hn
      have hae : a ≠ e := by
        intro hh; subst hh; simp at hn
      have hce : c ≠ e := by
        intro hh; subst hh
        have := (Multiset.nodup_cons.mp hn).2
        simp at this
      have h1 := h {a, c} (by
        rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, ← Multiset.singleton_add]
        exact Multiset.add_le_add_left (by simp [Multiset.singleton_le]) ) (by simp)
      have h2' := h {a, e} (by
        rw [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        refine Multiset.add_le_add_left ?_
        rw [Multiset.singleton_le]; simp) (by simp)
      rw [← h2'] at h1
      exact hce (pair_inj_left h1)
  · right
    rw [Multiset.nodup_iff_count_le_one] at hn
    push Not at hn
    obtain ⟨d, hd⟩ := hn
    have hdd : Multiset.replicate 2 d ≤ G := Multiset.le_count_iff_replicate_le.mp hd
    have hP : P = Multiset.replicate 2 d := (h _ hdd (by simp)).symm
    refine ⟨d, hP, Multiset.eq_replicate.mpr ⟨rfl, fun b hb => ?_⟩⟩
    by_contra hbd
    have hdmem : d ∈ G := Multiset.count_pos.mp (by omega)
    have hle : ({b, d} : Multiset γ) ≤ G := by
      rw [Multiset.le_iff_subset (by simp [hbd])]
      intro c hc
      simp at hc
      rcases hc with rfl | rfl
      · exact hb
      · exact hdmem
    have := h _ hle (by simp)
    rw [hP] at this
    have : b ∈ Multiset.replicate 2 d := by rw [← this]; simp
    exact hbd (Multiset.eq_of_mem_replicate this)

end upper2a

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper2b

variable {α : Type*} [DecidableEq α] {s : Multiset α}

/-- Pairs inside non-unit blocks of two preimages below a one-atom element agree. -/
theorem pair_agree (x : MultisetPartition s) (y : Set.Ici x) (hy : OneAtom (Set.Iic y))
    (z z' : MultisetPartition x.blocks) (hz : upMap x z ≤ y) (hz' : upMap x z' ≤ y)
    {G G' E F : Multiset (Multiset α)} (hG : G ∈ nonunit z.blocks) (hG' : G' ∈ nonunit z'.blocks)
    (hEG : E ≤ G) (hFG' : F ≤ G') (hE : E.card = 2) (hF : F.card = 2) : E = F := by
  have hEW : E ≤ x.blocks := hEG.trans ((Multiset.le_sum_of_mem hG).trans (nonunit_sum_le z))
  have hFW : F ≤ x.blocks := hFG'.trans ((Multiset.le_sum_of_mem hG').trans (nonunit_sum_le z'))
  have hpe : pairElem x E hE hEW ≤ z := by
    rw [le_iff_pack, pairElem, nonunit_ofNonunit]
    exact pack_single_of_le hG hEG
  have hpf : pairElem x F hF hFW ≤ z' := by
    rw [le_iff_pack, pairElem, nonunit_ofNonunit]
    exact pack_single_of_le hG' hFG'
  let b : Set.Iic y := ⟨⟨x, Set.mem_Ici.mpr le_rfl⟩, y.2⟩
  let a : Set.Iic y := ⟨upMap x (pairElem x E hE hEW), (upMap x).monotone hpe |>.trans hz⟩
  let a' : Set.Iic y := ⟨upMap x (pairElem x F hF hFW), (upMap x).monotone hpf |>.trans hz'⟩
  have hb : ∀ c : Set.Iic y, b ≤ c := fun c => c.1.2
  have := hy b a a' hb (covBy_iic_ici b a (x_covBy_pairElem x E hE hEW))
    (covBy_iic_ici b a' (x_covBy_pairElem x F hF hFW))
  have h2 : (upFun x (pairElem x E hE hEW)).blocks = (upFun x (pairElem x F hF hFW)).blocks :=
    congrArg (fun w : Set.Iic y => w.1.1.blocks) this
  rw [upFun_pairElem, upFun_pairElem] at h2
  exact pair_eq_of_merge_eq x hE hF hEW hFW h2

/-- A multiset with at least two elements contains a pair. -/
theorem exists_pair_le_of_two {γ : Type*} {G : Multiset γ} (hG : 2 ≤ G.card) :
    ∃ E ≤ G, E.card = 2 := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
  obtain ⟨G1, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at hG
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G1.card by omega)
  refine ⟨{a, b}, ?_, by simp⟩
  rw [Multiset.insert_eq_cons]
  exact Multiset.cons_le_cons a (Multiset.singleton_le.mpr hb)

theorem nonunit_card_le_rk {γ : Type*} [DecidableEq γ] {t : Multiset γ} (z : MultisetPartition t) :
    (nonunit z.blocks).card ≤ rk z := by
  have h1 := mass_eq z
  have h2 := two_mul_card_le (nonunit_two z)
  omega

theorem rk_upFun (x : MultisetPartition s) (z : MultisetPartition x.blocks) :
    (upFun x z).blocks.card = z.blocks.card := by
  show (z.blocks.map Multiset.sum).card = _
  simp

/-- Preimages whose non-unit blocks are powers of one block `d` are determined by their image. -/
theorem eq_of_upFun_eq_pow (x : MultisetPartition s) (z z' : MultisetPartition x.blocks)
    (d : Multiset α) (hd : d ≠ 0)
    (hz : ∀ G ∈ nonunit z.blocks, G = Multiset.replicate G.card d)
    (hz' : ∀ G ∈ nonunit z'.blocks, G = Multiset.replicate G.card d)
    (h : (upFun x z).blocks = (upFun x z').blocks) : z = z' := by
  have hinj : Function.Injective (fun n : ℕ => n • d) := by
    intro m n hmn
    have := congrArg Multiset.card hmn
    simp only [Multiset.card_nsmul] at this
    have : 0 < d.card := Multiset.card_pos.mpr hd
    exact Nat.eq_of_mul_eq_mul_right this (by linarith)
  have hne : ∀ m, 2 ≤ m → m • d ≠ d := by
    intro m hm h'
    have := hinj (show m • d = 1 • d by rw [one_smul]; exact h')
    omega
  -- the multiset of sizes of the non-unit blocks
  have key : ∀ (w : MultisetPartition x.blocks),
      (∀ G ∈ nonunit w.blocks, G = Multiset.replicate G.card d) →
      ∀ m, 2 ≤ m → ((nonunit w.blocks).map Multiset.card).count m =
        (upFun x w).blocks.count (m • d) - x.blocks.count (m • d) := by
    intro w hw m hm
    rw [upFun_blocks_eq, Multiset.count_add, Multiset.count_sub]
    have hsum : (nonunit w.blocks).map Multiset.sum =
        ((nonunit w.blocks).map Multiset.card).map (fun n => n • d) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro G hG
      rw [hw G hG]
      simp
    have h0 : (nonunit w.blocks).sum.count (m • d) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      obtain ⟨G, hG, hmG⟩ := Multiset.mem_join.mp (show m • d ∈ Multiset.join (nonunit w.blocks) from hmem)
      rw [hw G hG] at hmG
      exact hne m hm (Multiset.eq_of_mem_replicate hmG)
    rw [hsum, Multiset.count_map_eq_count' _ _ hinj, h0]
    omega
  have hL : (nonunit z.blocks).map Multiset.card = (nonunit z'.blocks).map Multiset.card := by
    ext m
    by_cases hm : 2 ≤ m
    · rw [key z hz m hm, key z' hz' m hm, h]
    · rw [Multiset.count_eq_zero.mpr, Multiset.count_eq_zero.mpr]
      · intro hmem
        obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hmem
        exact hm (nonunit_two z' G hG)
      · intro hmem
        obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hmem
        exact hm (nonunit_two z G hG)
  apply eq_of_nonunit_eq
  have e1 : nonunit z.blocks =
      ((nonunit z.blocks).map Multiset.card).map (fun n => Multiset.replicate n d) := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (nonunit z.blocks)]
    exact Multiset.map_congr rfl (fun G hG => hz G hG)
  have e2 : nonunit z'.blocks =
      ((nonunit z'.blocks).map Multiset.card).map (fun n => Multiset.replicate n d) := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (nonunit z'.blocks)]
    exact Multiset.map_congr rfl (fun G hG => hz' G hG)
  rw [e1, e2, hL]

/-- **Trivial fibres** of the standard map over the elements below a one-atom element. -/
theorem fibre_unique (x : MultisetPartition s) (y : Set.Ici x) (hy : OneAtom (Set.Iic y))
    (z z' : MultisetPartition x.blocks) (hz : upMap x z ≤ y) (h : upMap x z = upMap x z') :
    z = z' := by
  have hz' : upMap x z' ≤ y := h ▸ hz
  have hb : (upFun x z).blocks = (upFun x z').blocks := congrArg (fun w : Set.Ici x => w.1.blocks) h
  have hrk : rk z = rk z' := by
    have := congrArg Multiset.card hb
    rw [rk_upFun, rk_upFun] at this
    unfold rk
    rw [this]
  by_cases hN : nonunit z.blocks = 0
  · have hr0 : rk z = 0 := by
      have := mass_eq z
      rw [hN] at this
      simp at this
      omega
    have hN' : nonunit z'.blocks = 0 := by
      have := nonunit_card_le_rk z'
      exact Multiset.card_eq_zero.mp (by omega)
    exact eq_of_nonunit_eq (by rw [hN, hN'])
  · obtain ⟨G0, hG0⟩ := Multiset.exists_mem_of_ne_zero hN
    obtain ⟨P, hPG, hP⟩ := exists_pair_le_of_two (nonunit_two z G0 hG0)
    have hall : ∀ w : MultisetPartition x.blocks, upMap x w ≤ y →
        ∀ G ∈ nonunit w.blocks, ∀ E ≤ G, E.card = 2 → E = P := by
      intro w hw G hG E hEG hE
      exact pair_agree x y hy w z hw hz hG hG0 hEG hPG hE hP
    have hform : ∀ w : MultisetPartition x.blocks, upMap x w ≤ y → ∀ G ∈ nonunit w.blocks,
        G = P ∨ ∃ d, P = Multiset.replicate 2 d ∧ G = Multiset.replicate G.card d :=
      fun w hw G hG => block_of_pairs (nonunit_two w G hG) (hall w hw G hG)
    by_cases hdiag : ∃ d, P = Multiset.replicate 2 d
    · obtain ⟨d, hd⟩ := hdiag
      have hpow : ∀ w : MultisetPartition x.blocks, upMap x w ≤ y →
          ∀ G ∈ nonunit w.blocks, G = Multiset.replicate G.card d := by
        intro w hw G hG
        rcases hform w hw G hG with hGP | ⟨d', hd', hGd'⟩
        · rw [hGP, hd]; simp
        · rw [hd] at hd'
          have : d = d' := by
            have := congrArg (fun M => d ∈ M) hd'
            simp at this
            exact this
          rw [this]; exact hGd'
      have hd0 : d ≠ 0 := by
        apply x.blocks_ne_zero d
        have h1 : d ∈ P := by rw [hd]; simp
        exact Multiset.mem_of_le
          (hPG.trans ((Multiset.le_sum_of_mem hG0).trans (nonunit_sum_le z))) h1
      exact eq_of_upFun_eq_pow x z z' d hd0 (hpow z hz) (hpow z' hz') hb
    · have hrep : ∀ w : MultisetPartition x.blocks, upMap x w ≤ y →
          nonunit w.blocks = Multiset.replicate (rk w) P := by
        intro w hw
        have hw1 : nonunit w.blocks = Multiset.replicate (nonunit w.blocks).card P :=
          Multiset.eq_replicate.mpr ⟨rfl, fun G hG => by
            rcases hform w hw G hG with h1 | ⟨d, hd, -⟩
            · exact h1
            · exact absurd ⟨d, hd⟩ hdiag⟩
        have hm := mass_eq w
        rw [hw1] at hm
        simp [Multiset.sum_replicate, Multiset.card_nsmul, hP] at hm
        rw [hw1]
        congr 1
        omega
      apply eq_of_nonunit_eq
      rw [hrep z hz, hrep z' hz', hrk]

/-- **Counting through the standard map**: for a poset `Q` with one atom, the elements `y` of
`[x, 1̂]` with `[x, y] ≅ Q` are at most as many as the elements of `V(x.blocks)` with
lower interval `≅ Q`. -/
theorem card_le_of_oneAtom (x : MultisetPartition s) (Q : Type*) [PartialOrder Q]
    (hQ : OneAtom Q) :
    Nat.card {y : Set.Ici x // Nonempty (Set.Iic y ≃o Q)} ≤
      Nat.card {z : MultisetPartition x.blocks // Nonempty (Set.Iic z ≃o Q)} := by
  have key : ∀ y : {y : Set.Ici x // Nonempty (Set.Iic y ≃o Q)},
      ∃ z : MultisetPartition x.blocks, upMap x z = y.1 ∧ Nonempty (Set.Iic z ≃o Q) := by
    rintro ⟨y, ⟨e⟩⟩
    obtain ⟨z, hz⟩ := upMap_surjective x y
    have hy1 : OneAtom (Set.Iic y) := OneAtom.of_iso e hQ
    have hu : ∀ a, a ≤ z → ∀ b, upMap x b = upMap x a → b = a := by
      intro a ha b hab
      have hay : upMap x a ≤ y := hz ▸ (upMap x).monotone ha
      exact (fibre_unique x y hy1 a b hay hab.symm).symm
    obtain ⟨Θ⟩ := iic_iso_of_fibre (upMap x) (upMap_surjective x) (upMap_lift x) z hu
    refine ⟨z, hz, ⟨Θ.trans ((OrderIso.setCongr _ _ (by rw [hz])).trans e)⟩⟩
  choose F hF using key
  refine Nat.card_le_card_of_injective (fun y => ⟨F y, (hF y).2⟩) ?_
  intro y y' h
  have : upMap x (F y) = upMap x (F y') := by
    have := congrArg Subtype.val h
    simp only at this
    rw [this]
  rw [(hF y).1, (hF y').1] at this
  exact Subtype.ext this

end upper2b

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper2c

/-! ### Counting tools -/

theorem card_le_of_cover {P I : Type*} [Finite P] [Fintype I] (p : P → Prop) (f : I → P)
    (h : ∀ z, p z → ∃ i, f i = z) : Nat.card {z // p z} ≤ Fintype.card I := by
  choose g hg using fun z : {z // p z} => h z.1 z.2
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective g
    (fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab]))

theorem le_card_of_inj {P I : Type*} [Finite P] [Fintype I] (p : P → Prop) (f : I → P)
    (hf : Function.Injective f) (h : ∀ i, p (f i)) : Fintype.card I ≤ Nat.card {z // p z} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun i => ⟨f i, h i⟩)
    (fun a b hab => hf (congrArg Subtype.val hab))

/-! ### Chains `Fin (m+1)` -/

theorem fin_covBy_val {n : ℕ} {a b : Fin n} (h : a ⋖ b) : b.val = a.val + 1 := by
  have hlt : a.val < b.val := Fin.lt_iff_val_lt_val.mp h.lt
  by_contra hne
  have hc : a.val + 1 < n := by have := b.2; omega
  exact h.2 (c := ⟨a.val + 1, hc⟩) (Fin.lt_iff_val_lt_val.mpr (by simp))
    (Fin.lt_iff_val_lt_val.mpr (by simp; omega))

theorem fin_exists_covBy {n : ℕ} (b : Fin n) (hb : b.val ≠ 0) : ∃ a, a ⋖ b := by
  refine ⟨⟨b.val - 1, by have := b.2; omega⟩, Fin.lt_iff_val_lt_val.mpr (by simp; omega), ?_⟩
  intro c h1 h2
  rw [Fin.lt_iff_val_lt_val] at h1 h2
  simp at h1
  omega

theorem oneAtom_fin (n : ℕ) : OneAtom (Fin n) :=
  fun _ _ _ _ ha ha' => ha.unique_right ha'

/-- A poset whose order is the order of a rank function onto `[0, m]` is the chain `Fin (m+1)`. -/
theorem iso_fin_of_rank {P : Type*} [PartialOrder P] (f : P → ℕ) (m : ℕ)
    (hle : ∀ a b, a ≤ b ↔ f a ≤ f b) (hm : ∀ a, f a ≤ m) (hs : ∀ j, j ≤ m → ∃ a, f a = j) :
    Nonempty (P ≃o Fin (m + 1)) := by
  let g : P → Fin (m + 1) := fun a => ⟨f a, by have := hm a; omega⟩
  have hinj : Function.Injective g := by
    intro a b h
    have : f a = f b := congrArg Fin.val h
    exact le_antisymm ((hle a b).mpr this.le) ((hle b a).mpr this.ge)
  have hsurj : Function.Surjective g := by
    intro j
    obtain ⟨a, ha⟩ := hs j.val (by have := j.2; omega)
    exact ⟨a, Fin.ext ha⟩
  exact ⟨⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun {a b} => by
    show g a ≤ g b ↔ a ≤ b
    rw [hle, Fin.le_iff_val_le_val]⟩⟩

variable {γ : Type*} [DecidableEq γ]

/-- The rank of `z` with `↓z ≅ Fin (m+1)` is `m`, and ranks below `z` are the values. -/
theorem rk_val_of_iic_fin {s : Multiset γ} (z : MultisetPartition s) {m : ℕ}
    (Θ : Set.Iic z ≃o Fin (m + 1)) (w : Set.Iic z) : (Θ w).val = rk w.1 :=
  rank_iso (fun w : Set.Iic z => rk w.1) (fun i : Fin (m + 1) => i.val) rk_iic_covBy
    rk_iic_ne_zero (fun _ _ h => fin_covBy_val h) (fun b hb => fin_exists_covBy b hb) Θ w

theorem rk_of_iic_fin {s : Multiset γ} (z : MultisetPartition s) {m : ℕ}
    (Θ : Set.Iic z ≃o Fin (m + 1)) : rk z = m := by
  rw [← rk_val_of_iic_fin z Θ ⟨z, Set.mem_Iic.mpr le_rfl⟩]
  have h1 := Θ.monotone (show Θ.symm (Fin.last m) ≤ ⟨z, Set.mem_Iic.mpr le_rfl⟩ from
    (Θ.symm (Fin.last m)).2)
  rw [OrderIso.apply_symm_apply, Fin.le_iff_val_le_val] at h1
  simp at h1
  have h2 := (Θ ⟨z, Set.mem_Iic.mpr le_rfl⟩).2
  omega

/-- The element of `V_s` with one non-unit pair. -/
noncomputable def pairEl (s : Multiset γ) (E : Multiset γ) (hE : E.card = 2) (hEs : E ≤ s) :
    MultisetPartition s :=
  ofNonunit s {E} (by simp [hE]) (by simpa using hEs)

theorem rk_pairEl (s : Multiset γ) (E : Multiset γ) (hE : E.card = 2) (hEs : E ≤ s) :
    rk (pairEl s E hE hEs) = 1 := by
  unfold pairEl
  rw [rk_of_nonunit _ (nonunit_ofNonunit _ _ _ _)]
  simp [hE]

omit [DecidableEq γ] in
theorem botP_covBy_of_rk_one {s : Multiset γ} (a : MultisetPartition s) (h : rk a = 1) :
    botP s ⋖ a := by
  rw [covBy_iff_card]
  refine ⟨botP_le a, ?_⟩
  have h1 := card_blocks_le a
  have h2 : (botP s).blocks.card = s.card := by simp [botP, singletons]
  unfold rk at h
  omega

/-- In `V_s`: pairs inside non-unit blocks of a one-atom element are equal. -/
theorem pairs_eq_of_oneAtom {s : Multiset γ} (z : MultisetPartition s) (hz : OneAtom (Set.Iic z))
    {G G' E F : Multiset γ} (hG : G ∈ nonunit z.blocks) (hG' : G' ∈ nonunit z.blocks)
    (hEG : E ≤ G) (hFG : F ≤ G') (hE : E.card = 2) (hF : F.card = 2) : E = F := by
  have hEs : E ≤ s := hEG.trans ((Multiset.le_sum_of_mem hG).trans (nonunit_sum_le z))
  have hFs : F ≤ s := hFG.trans ((Multiset.le_sum_of_mem hG').trans (nonunit_sum_le z))
  have ha : pairEl s E hE hEs ≤ z := by
    rw [le_iff_pack, pairEl, nonunit_ofNonunit]
    exact pack_single_of_le hG hEG
  have hb : pairEl s F hF hFs ≤ z := by
    rw [le_iff_pack, pairEl, nonunit_ofNonunit]
    exact pack_single_of_le hG' hFG
  let b0 : Set.Iic z := ⟨botP s, botP_le z⟩
  have := hz b0 ⟨_, ha⟩ ⟨_, hb⟩ (fun c => botP_le c.1)
    ((iic_covBy_iff _ _).mpr (botP_covBy_of_rk_one _ (rk_pairEl s E hE hEs)))
    ((iic_covBy_iff _ _).mpr (botP_covBy_of_rk_one _ (rk_pairEl s F hF hFs)))
  have h2 := congrArg (fun w : Set.Iic z => nonunit w.1.blocks) this
  simp only [pairEl, nonunit_ofNonunit] at h2
  exact Multiset.singleton_inj.mp h2

/-- `j` copies of a pair as non-unit blocks. -/
noncomputable def repEl (s : Multiset γ) (E : Multiset γ) (hE : E.card = 2) (j : ℕ)
    (hj : j • E ≤ s) : MultisetPartition s :=
  ofNonunit s (Multiset.replicate j E)
    (by intro D hD; rw [Multiset.eq_of_mem_replicate hD, hE])
    (by rwa [Multiset.sum_replicate])

theorem rel_replicate {α β : Type*} (r : α → β → Prop) {a : α} {b : β} (h : r a b) (n : ℕ) :
    Multiset.Rel r (Multiset.replicate n a) (Multiset.replicate n b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ]
    exact Multiset.Rel.cons h ih

theorem pack_replicate {E : Multiset γ} {j j' : ℕ} (h : j ≤ j') :
    Pack (Multiset.replicate j E) (Multiset.replicate j' E) := by
  refine ⟨Multiset.replicate j {E} + Multiset.replicate (j' - j) 0, ?_, ?_⟩
  · simp [Multiset.sum_replicate, Multiset.nsmul_singleton]
  · have : Multiset.replicate j' E = Multiset.replicate j E + Multiset.replicate (j' - j) E := by
      rw [← Multiset.replicate_add]; congr 1; omega
    rw [this]
    exact Multiset.Rel.add (rel_replicate _ (by simp) j) (rel_replicate _ (by simp) _)

/-- Elements below `j` copies of a pair. -/
theorem nonunit_le_rep {s : Multiset γ} {E : Multiset γ} (hE : E.card = 2) {m : ℕ}
    (w z : MultisetPartition s) (hz : nonunit z.blocks = Multiset.replicate m E) (hw : w ≤ z) :
    nonunit w.blocks = Multiset.replicate (nonunit w.blocks).card E ∧
      (nonunit w.blocks).card ≤ m := by
  have hp := (le_iff_pack w z).mp hw
  rw [hz] at hp
  have h1 : nonunit w.blocks = Multiset.replicate (nonunit w.blocks).card E := by
    apply Multiset.eq_replicate.mpr ⟨rfl, fun D hD => ?_⟩
    obtain ⟨F, hF, hDF⟩ := pack_block_le hp hD
    rw [Multiset.eq_of_mem_replicate hF] at hDF
    have h2 := nonunit_two w D hD
    have h3 := Multiset.card_le_card hDF
    exact eq_of_le_pair hDF (by omega) hE
  refine ⟨h1, ?_⟩
  have := Multiset.card_le_card hp.sum_le
  rw [h1, Multiset.sum_replicate, Multiset.sum_replicate, Multiset.card_nsmul,
    Multiset.card_nsmul, hE] at this
  omega

theorem rk_eq_card_of_rep {s : Multiset γ} {E : Multiset γ} (hE : E.card = 2)
    (w : MultisetPartition s) (hw : nonunit w.blocks = Multiset.replicate (nonunit w.blocks).card E) :
    rk w = (nonunit w.blocks).card := by
  have := mass_eq w
  rw [hw, Multiset.sum_replicate, Multiset.card_nsmul, hE, Multiset.card_replicate] at this
  omega

/-- `↓⟨E^m⟩ ≅ Fin (m+1)` for a pair `E`. -/
theorem iic_rep_fin {s : Multiset γ} {E : Multiset γ} (hE : E.card = 2) {m : ℕ}
    (z : MultisetPartition s) (hz : nonunit z.blocks = Multiset.replicate m E) :
    Nonempty (Set.Iic z ≃o Fin (m + 1)) := by
  have hzs : m • E ≤ s := by
    have := nonunit_sum_le z
    rwa [hz, Multiset.sum_replicate] at this
  apply iso_fin_of_rank (fun w : Set.Iic z => (nonunit w.1.blocks).card) m
  · intro a b
    obtain ⟨ha, -⟩ := nonunit_le_rep hE a.1 z hz a.2
    obtain ⟨hb, -⟩ := nonunit_le_rep hE b.1 z hz b.2
    constructor
    · intro h
      have := Multiset.card_le_card ((le_iff_pack a.1 b.1).mp h).sum_le
      rw [ha, hb, Multiset.sum_replicate, Multiset.sum_replicate, Multiset.card_nsmul,
        Multiset.card_nsmul] at this
      have h0 : 0 < E.card := by omega
      exact Nat.le_of_mul_le_mul_right this h0
    · intro h
      show a.1 ≤ b.1
      rw [le_iff_pack, ha, hb]
      exact pack_replicate h
  · intro a
    exact (nonunit_le_rep hE a.1 z hz a.2).2
  · intro j hj
    have hjs : j • E ≤ s := (nsmul_le_nsmul_left (Multiset.zero_le E) hj).trans hzs
    refine ⟨⟨repEl s E hE j hjs, ?_⟩, ?_⟩
    · show repEl s E hE j hjs ≤ z
      rw [le_iff_pack, repEl, nonunit_ofNonunit, hz]
      exact pack_replicate hj
    · simp [repEl, nonunit_ofNonunit]

end upper2c

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper2d

variable {γ : Type*} [DecidableEq γ]

theorem rk_mono {s : Multiset γ} {w w' : MultisetPartition s} (h : w ≤ w') : rk w ≤ rk w' := by
  have := card_le_of_le h
  unfold rk
  omega

theorem rk_le_card {s : Multiset γ} (w : MultisetPartition s) : rk w ≤ s.card := by
  unfold rk; omega

/-- Elements below `⟨d³⟩`. -/
theorem below_cube {s : Multiset γ} {d : γ} (z w : MultisetPartition s)
    (hz : nonunit z.blocks = {Multiset.replicate 3 d}) (hw : w ≤ z) :
    nonunit w.blocks = 0 ∨ nonunit w.blocks = {Multiset.replicate (rk w + 1) d} := by
  have hp := (le_iff_pack w z).mp hw
  rw [hz] at hp
  have hsum := Multiset.card_le_card hp.sum_le
  simp only [Multiset.sum_singleton, Multiset.card_replicate] at hsum
  have h2 := two_mul_card_le (nonunit_two w)
  rcases Nat.lt_or_ge (nonunit w.blocks).card 1 with h0 | h1
  · left; exact Multiset.card_eq_zero.mp (by omega)
  · right
    obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp (by omega : (nonunit w.blocks).card = 1)
    have hDm : D ∈ nonunit w.blocks := by rw [hD]; simp
    obtain ⟨F, hF, hDF⟩ := pack_block_le hp hDm
    rw [Multiset.mem_singleton] at hF
    rw [hF] at hDF
    have hDr := eq_replicate_of_le_replicate hDF
    have hrk := rk_of_nonunit w hD
    simp only [Multiset.sum_singleton, Multiset.card_singleton] at hrk
    have hD2 := nonunit_two w D hDm
    rw [hD, hDr]
    congr 2
    omega

/-- `↓⟨d³⟩ ≅ Fin 3`. -/
theorem iic_cube_fin {s : Multiset γ} {d : γ} (z : MultisetPartition s)
    (hz : nonunit z.blocks = {Multiset.replicate 3 d}) :
    Nonempty (Set.Iic z ≃o Fin (2 + 1)) := by
  have hrz : rk z = 2 := by rw [rk_of_nonunit z hz]; simp
  have hzs : Multiset.replicate 3 d ≤ s := by
    have := nonunit_sum_le z; rwa [hz, Multiset.sum_singleton] at this
  apply iso_fin_of_rank (fun w : Set.Iic z => rk w.1) 2
  · intro a b
    refine ⟨fun h => rk_mono h, fun h => ?_⟩
    show a.1 ≤ b.1
    rcases below_cube z a.1 hz a.2 with ha | ha
    · rw [(nonunit_card_eq_zero_iff a.1).mp (by rw [ha]; rfl)]
      exact botP_le _
    · rcases below_cube z b.1 hz b.2 with hb | hb
      · have hb0 : rk b.1 = 0 := by rw [rk_of_nonunit b.1 hb]; simp
        have h' : rk a.1 ≤ rk b.1 := h
        have := nonunit_two a.1 _ (by rw [ha]; exact Multiset.mem_singleton_self _)
        simp at this
        omega
      · rw [le_iff_pack, ha, hb]
        exact pack_single_of_le (Multiset.mem_singleton_self _)
          (Multiset.replicate_le_replicate _ |>.mpr (by omega))
  · intro a
    have := rk_mono (show a.1 ≤ z from a.2)
    omega
  · intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact ⟨⟨botP s, botP_le z⟩, by show rk (botP s) = 0; exact rk_botP s⟩
    · have hle : Multiset.replicate 2 d ≤ s :=
        (Multiset.replicate_le_replicate _ |>.mpr (by omega)).trans hzs
      refine ⟨⟨pairEl s (Multiset.replicate 2 d) (by simp) hle, ?_⟩, rk_pairEl s _ (by simp) hle⟩
      show pairEl s _ _ _ ≤ z
      rw [le_iff_pack, pairEl, nonunit_ofNonunit, hz]
      exact pack_single_of_le (Multiset.mem_singleton_self _)
        (Multiset.replicate_le_replicate _ |>.mpr (by omega))
    · exact ⟨⟨z, Set.mem_Iic.mpr le_rfl⟩, hrz⟩

omit [DecidableEq γ] in
theorem rep_inj {A B : Multiset γ} {m : ℕ} (hm : 1 ≤ m)
    (h : Multiset.replicate m A = Multiset.replicate m B) : A = B := by
  have : A ∈ Multiset.replicate m B := by
    rw [← h]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  exact Multiset.eq_of_mem_replicate this

/-- **Classification of chains** `↓z ≅ Fin (m+1)` in `V_s`. -/
theorem chain_classify {s : Multiset γ} (z : MultisetPartition s) {m : ℕ} (hm : 1 ≤ m)
    (Θ : Set.Iic z ≃o Fin (m + 1)) :
    (∃ d, nonunit z.blocks = Multiset.replicate m (Multiset.replicate 2 d)) ∨
      (m = 2 ∧ ∃ d, nonunit z.blocks = {Multiset.replicate 3 d}) ∨
      (∃ g h, g ≠ h ∧ nonunit z.blocks = Multiset.replicate m {g, h}) := by
  have hrk := rk_of_iic_fin z Θ
  have hone : OneAtom (Set.Iic z) := OneAtom.of_iso Θ (oneAtom_fin _)
  set N := nonunit z.blocks with hNdef
  have hN : N ≠ 0 := by
    intro h0
    have := mass_eq z
    rw [← hNdef, h0] at this
    simp at this
    omega
  obtain ⟨G0, hG0⟩ := Multiset.exists_mem_of_ne_zero hN
  obtain ⟨P, hPG, hP⟩ := exists_pair_le_of_two (nonunit_two z G0 hG0)
  have hall : ∀ G ∈ N, ∀ E ≤ G, E.card = 2 → E = P :=
    fun G hG E hEG hE => pairs_eq_of_oneAtom z hone hG hG0 hEG hPG hE hP
  have hform : ∀ G ∈ N, G = P ∨ ∃ d, P = Multiset.replicate 2 d ∧ G = Multiset.replicate G.card d :=
    fun G hG => block_of_pairs (nonunit_two z G hG) (hall G hG)
  by_cases hdiag : ∃ d, P = Multiset.replicate 2 d
  · obtain ⟨d, hd⟩ := hdiag
    have hpow : ∀ G ∈ N, G = Multiset.replicate G.card d := by
      intro G hG
      rcases hform G hG with hGP | ⟨d', hd', hGd'⟩
      · rw [hGP, hd]; simp
      · rw [hd] at hd'
        have : d = d' := by
          have := congrArg (fun M => d ∈ M) hd'
          simp at this
          exact this
        rw [this]; exact hGd'
    by_cases hbig : ∃ G ∈ N, 3 ≤ G.card
    · obtain ⟨G, hG, hG3⟩ := hbig
      by_cases hsingle : G.card = 3 ∧ N.erase G = 0
      · right; left
        have hNG : N = {G} := by
          rw [← Multiset.cons_erase hG, hsingle.2]; rfl
        have := rk_of_nonunit z hNG
        simp [hsingle.1] at this
        refine ⟨by omega, d, ?_⟩
        rw [hNG, hpow G hG, hsingle.1]
      · exfalso
        -- two different elements of rank two below `z`
        have hGs : G ≤ s := (Multiset.le_sum_of_mem hG).trans (nonunit_sum_le z)
        have hGd := hpow G hG
        have h3s : Multiset.replicate 3 d ≤ s := by
          rw [hGd] at hGs
          exact (Multiset.replicate_le_replicate _ |>.mpr hG3).trans hGs
        have hpk1 : Pack {Multiset.replicate 3 d} N := pack_single_of_le hG (by
          rw [hGd]; exact Multiset.replicate_le_replicate _ |>.mpr hG3)
        have hpk2 : Pack {Multiset.replicate 2 d, Multiset.replicate 2 d} N := by
          obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hG
          by_cases h4 : 4 ≤ G.card
          · rw [hR]
            refine pack_one R ?_
            rw [hGd]
            simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
            rw [← Multiset.replicate_add]
            exact Multiset.replicate_le_replicate _ |>.mpr (by omega)
          · have hG3' : G.card = 3 := by omega
            have hR0 : R ≠ 0 := by
              intro h0
              apply hsingle
              refine ⟨hG3', ?_⟩
              rw [hR, h0]; simp
            obtain ⟨G', hG'⟩ := Multiset.exists_mem_of_ne_zero hR0
            obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hG'
            have hG'N : G' ∈ N := by rw [hR]; exact Multiset.mem_cons_of_mem hG'
            have hG'2 := nonunit_two z G' hG'N
            rw [hR, hR']
            have hA : ({Multiset.replicate 2 d} : Multiset (Multiset γ)).sum ≤ G := by
              rw [Multiset.sum_singleton, hGd]
              exact Multiset.replicate_le_replicate _ |>.mpr (by omega)
            have hB : ({Multiset.replicate 2 d} : Multiset (Multiset γ)).sum ≤ G' := by
              rw [Multiset.sum_singleton, hpow G' hG'N]
              exact Multiset.replicate_le_replicate _ |>.mpr hG'2
            have := pack_two R' hA hB
            simpa [Multiset.insert_eq_cons, Multiset.singleton_add] using this
        obtain ⟨w1, hw1, hw1z⟩ := exists_elem_le z {Multiset.replicate 3 d} (by simp) hpk1
        obtain ⟨w2, hw2, hw2z⟩ := exists_elem_le z {Multiset.replicate 2 d, Multiset.replicate 2 d}
          (by simp) hpk2
        have r1 : rk w1 = 2 := by rw [rk_of_nonunit w1 hw1]; simp
        have r2 : rk w2 = 2 := by rw [rk_of_nonunit w2 hw2]; simp
        have e1 := rk_val_of_iic_fin z Θ ⟨w1, hw1z⟩
        have e2 := rk_val_of_iic_fin z Θ ⟨w2, hw2z⟩
        have heq : Θ ⟨w1, hw1z⟩ = Θ ⟨w2, hw2z⟩ := Fin.ext (by rw [e1, e2]; simp [r1, r2])
        have := congrArg (fun w : Set.Iic z => nonunit w.1.blocks) (Θ.injective heq)
        simp only [hw1, hw2] at this
        have := congrArg Multiset.card this
        simp at this
    · push Not at hbig
      left
      refine ⟨d, ?_⟩
      have hN2 : N = Multiset.replicate N.card (Multiset.replicate 2 d) := by
        apply Multiset.eq_replicate.mpr ⟨rfl, fun G hG => ?_⟩
        have h2 := nonunit_two z G hG
        have h3 := hbig G hG
        rw [hpow G hG]
        congr 1; omega
      have hr := rk_eq_card_of_rep (E := Multiset.replicate 2 d) (by simp) z hN2
      rw [hN2, ← hr, hrk]
  · right; right
    obtain ⟨g, h, hgh⟩ := Multiset.card_eq_two.mp hP
    have hne : g ≠ h := by
      intro e; apply hdiag; exact ⟨g, by rw [hgh, e]; rfl⟩
    refine ⟨g, h, hne, ?_⟩
    have hN2 : N = Multiset.replicate N.card P := by
      apply Multiset.eq_replicate.mpr ⟨rfl, fun G hG => ?_⟩
      rcases hform G hG with h1 | ⟨d, hd, -⟩
      · exact h1
      · exact absurd ⟨d, hd⟩ hdiag
    have hr := rk_eq_card_of_rep hP z hN2
    rw [hN2, ← hr, hrk, hgh]

end upper2d

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper2e

variable {γ : Type*} [DecidableEq γ]

/-- The colours of multiplicity at least `b` (so `c_b = (cnt b s).card`). -/
def cnt (b : ℕ) (s : Multiset γ) : Finset γ := s.toFinset.filter (fun g => b ≤ s.count g)

theorem mem_cnt {b : ℕ} (hb : 1 ≤ b) {s : Multiset γ} {g : γ} : g ∈ cnt b s ↔ b ≤ s.count g := by
  unfold cnt
  rw [Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨And.right, fun h => ⟨Multiset.count_pos.mp (by omega), h⟩⟩

theorem le_count_of_mem_cnt {b : ℕ} {s : Multiset γ} {g : γ} (h : g ∈ cnt b s) :
    b ≤ s.count g := (Finset.mem_filter.mp h).2

theorem nsmul_finset_le {s : Multiset γ} {m : ℕ} {e : Finset γ} (he : ∀ g ∈ e, m ≤ s.count g) :
    m • e.val ≤ s := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_nsmul]
  by_cases ha : a ∈ e
  · rw [Multiset.count_eq_one_of_mem e.nodup ha]
    simpa using he a ha
  · rw [Multiset.count_eq_zero.mpr ha]
    simp

theorem rep_pair_le {s : Multiset γ} {m : ℕ} {d : γ} (h : 2 * m ≤ s.count d) :
    m • Multiset.replicate 2 d ≤ s := by
  rw [Multiset.nsmul_replicate]
  exact Multiset.le_count_iff_replicate_le.mp (by rw [mul_comm]; exact h)

/-- The index type of the chains `↓z ≅ Fin (m+1)`: `⟨d², …, d²⟩`, `⟨d³⟩` (for `m = 2`), and
`⟨gh, …, gh⟩`. -/
abbrev ChainIdx (s : Multiset γ) (m : ℕ) :=
  {d // d ∈ cnt (2 * m) s} ⊕ ({d // d ∈ (cnt 3 s).filter (fun _ => m = 2)} ⊕
    {e // e ∈ (cnt m s).powersetCard 2})

noncomputable def chainCtor (s : Multiset γ) (m : ℕ) : ChainIdx s m → MultisetPartition s
  | Sum.inl d => repEl s (Multiset.replicate 2 d.1) (by simp) m
      (rep_pair_le (le_count_of_mem_cnt d.2))
  | Sum.inr (Sum.inl d) => ofNonunit s {Multiset.replicate 3 d.1} (by simp)
      (by
        rw [Multiset.sum_singleton]
        exact Multiset.le_count_iff_replicate_le.mp
          (le_count_of_mem_cnt (Finset.mem_filter.mp d.2).1))
  | Sum.inr (Sum.inr e) => repEl s e.1.val
      (by rw [← Finset.card_def]; exact (Finset.mem_powersetCard.mp e.2).2) m
      (nsmul_finset_le (fun g hg => le_count_of_mem_cnt ((Finset.mem_powersetCard.mp e.2).1 hg)))

theorem nonunit_chainCtor_inl (s : Multiset γ) (m : ℕ) (d : {d // d ∈ cnt (2 * m) s}) :
    nonunit (chainCtor s m (Sum.inl d)).blocks = Multiset.replicate m (Multiset.replicate 2 d.1) := by
  simp [chainCtor, repEl, nonunit_ofNonunit]

theorem nonunit_chainCtor_mid (s : Multiset γ) (m : ℕ)
    (d : {d // d ∈ (cnt 3 s).filter (fun _ => m = 2)}) :
    nonunit (chainCtor s m (Sum.inr (Sum.inl d))).blocks = {Multiset.replicate 3 d.1} := by
  simp [chainCtor, nonunit_ofNonunit]

theorem nonunit_chainCtor_inr (s : Multiset γ) (m : ℕ) (e : {e // e ∈ (cnt m s).powersetCard 2}) :
    nonunit (chainCtor s m (Sum.inr (Sum.inr e))).blocks = Multiset.replicate m e.1.val := by
  simp [chainCtor, repEl, nonunit_ofNonunit]

theorem card_chainIdx (s : Multiset γ) (m : ℕ) :
    Fintype.card (ChainIdx s m) = (cnt (2 * m) s).card +
      ((cnt 3 s).filter (fun _ => m = 2)).card + (cnt m s).card.choose 2 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    Finset.card_powersetCard]
  ring

theorem chainCtor_injective (s : Multiset γ) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (chainCtor s m) := by
  intro i j hij
  have h : nonunit (chainCtor s m i).blocks = nonunit (chainCtor s m j).blocks := by rw [hij]
  have m2 : ∀ d : {d // d ∈ (cnt 3 s).filter (fun _ => m = 2)}, m = 2 :=
    fun d => (Finset.mem_filter.mp d.2).2
  rcases i with d | d | e <;> rcases j with d' | d' | e'
  · rw [nonunit_chainCtor_inl, nonunit_chainCtor_inl] at h
    have := rep_inj hm h
    have : d.1 = d'.1 := by
      have := congrArg (fun M => d.1 ∈ M) this; simpa using this
    rw [Subtype.ext this]
  · rw [nonunit_chainCtor_inl, nonunit_chainCtor_mid] at h
    have hc := congrArg Multiset.card h
    have := m2 d'
    simp at hc
    omega
  · rw [nonunit_chainCtor_inl, nonunit_chainCtor_inr] at h
    have h1 := rep_inj hm h
    have := e'.1.nodup
    rw [← h1] at this
    simp at this
  · rw [nonunit_chainCtor_inl, nonunit_chainCtor_mid] at h
    have hc := congrArg Multiset.card h
    have := m2 d
    simp at hc
    omega
  · rw [nonunit_chainCtor_mid, nonunit_chainCtor_mid] at h
    have h1 := Multiset.singleton_inj.mp h
    have : d.1 = d'.1 := by
      have := congrArg (fun M => d.1 ∈ M) h1; simpa using this
    rw [Subtype.ext this]
  · rw [nonunit_chainCtor_mid, nonunit_chainCtor_inr] at h
    have hc := congrArg Multiset.card h
    have := m2 d
    simp at hc
    omega
  · rw [nonunit_chainCtor_inr, nonunit_chainCtor_inl] at h
    have h1 := rep_inj hm h
    have := e.1.nodup
    rw [h1] at this
    simp at this
  · rw [nonunit_chainCtor_inr, nonunit_chainCtor_mid] at h
    have hc := congrArg Multiset.card h
    have := m2 d'
    simp at hc
    omega
  · rw [nonunit_chainCtor_inr, nonunit_chainCtor_inr] at h
    have h1 := rep_inj hm h
    have : e.1 = e'.1 := Finset.val_inj.mp h1
    rw [Subtype.ext this]

theorem chainCtor_chain (s : Multiset γ) (m : ℕ) (i : ChainIdx s m) :
    Nonempty (Set.Iic (chainCtor s m i) ≃o Fin (m + 1)) := by
  rcases i with d | d | e
  · exact iic_rep_fin (by simp) _ (nonunit_chainCtor_inl s m d)
  · have hm : m = 2 := (Finset.mem_filter.mp d.2).2
    obtain ⟨Θ⟩ := iic_cube_fin _ (nonunit_chainCtor_mid s m d)
    exact ⟨Θ.trans (Fin.castOrderIso (by omega))⟩
  · exact iic_rep_fin (by rw [← Finset.card_def]; exact (Finset.mem_powersetCard.mp e.2).2) _
      (nonunit_chainCtor_inr s m e)

theorem chainCtor_cover (s : Multiset γ) {m : ℕ} (hm : 1 ≤ m) (z : MultisetPartition s)
    (hz : Nonempty (Set.Iic z ≃o Fin (m + 1))) : ∃ i, chainCtor s m i = z := by
  obtain ⟨Θ⟩ := hz
  have hsum := nonunit_sum_le z
  rcases chain_classify z hm Θ with ⟨d, hd⟩ | ⟨h2, d, hd⟩ | ⟨g, h, hgh, hd⟩
  · rw [hd, Multiset.sum_replicate, Multiset.nsmul_replicate] at hsum
    have hc : 2 * m ≤ s.count d := by
      have := Multiset.le_count_iff_replicate_le.mpr hsum; rw [mul_comm]; exact this
    refine ⟨Sum.inl ⟨d, (mem_cnt (by omega)).mpr hc⟩, eq_of_nonunit_eq ?_⟩
    rw [nonunit_chainCtor_inl, hd]
  · rw [hd, Multiset.sum_singleton] at hsum
    have hc : 3 ≤ s.count d := Multiset.le_count_iff_replicate_le.mpr hsum
    refine ⟨Sum.inr (Sum.inl ⟨d, Finset.mem_filter.mpr ⟨(mem_cnt (by omega)).mpr hc, h2⟩⟩),
      eq_of_nonunit_eq ?_⟩
    rw [nonunit_chainCtor_mid, hd]
  · have hnd : ({g, h} : Multiset γ).Nodup := by simp [hgh]
    let e : Finset γ := ({g, h} : Multiset γ).toFinset
    have hev : e.val = {g, h} := by
      show (({g, h} : Multiset γ).toFinset).val = _
      rw [Multiset.toFinset_val, hnd.dedup]
    rw [hd, Multiset.sum_replicate] at hsum
    have hcnt : ∀ a ∈ ({g, h} : Multiset γ), m ≤ s.count a := by
      intro a ha
      have h1 := Multiset.le_iff_count.mp hsum a
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem hnd ha] at h1
      simpa using h1
    have he : e ∈ (cnt m s).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun a ha => (mem_cnt hm).mpr (hcnt a (Multiset.mem_toFinset.mp ha)), ?_⟩
      rw [Finset.card_def, hev]; simp
    refine ⟨Sum.inr (Sum.inr ⟨e, he⟩), eq_of_nonunit_eq ?_⟩
    rw [nonunit_chainCtor_inr, hd]
    show Multiset.replicate m e.val = _
    rw [hev]

/-- **Number of chains**: `#{z : ↓z ≅ Fin (m+1)} = c_{2m} + [m = 2] c_3 + C(c_m, 2)`. -/
theorem chain_count (s : Multiset γ) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {z : MultisetPartition s // Nonempty (Set.Iic z ≃o Fin (m + 1))} =
      (cnt (2 * m) s).card + ((cnt 3 s).filter (fun _ => m = 2)).card +
        (cnt m s).card.choose 2 := by
  rw [← card_chainIdx]
  apply le_antisymm
  · exact card_le_of_cover _ (chainCtor s m) (fun z hz => chainCtor_cover s hm z hz)
  · exact le_card_of_inj _ (chainCtor s m) (chainCtor_injective s hm) (chainCtor_chain s m)

end upper2e

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper2f

/-- `V_(b)`: the partitions of `u^b` (one colour). -/
abbrev Vb (b : ℕ) := MultisetPartition (Multiset.replicate b ())

theorem oneAtom_Vb (b : ℕ) : OneAtom (Vb b) := by
  intro l a a' hl ha ha'
  have hl0 : l = botP _ := le_antisymm (hl _) (botP_le l)
  subst hl0
  have r1 : rk a = 1 := by rw [rk_covBy ha, rk_botP]
  have r2 : rk a' = 1 := by rw [rk_covBy ha', rk_botP]
  exact eq_of_nonunit_eq ((rank_one_replicate () b a r1).trans (rank_one_replicate () b a' r2).symm)

variable {γ : Type*} [DecidableEq γ]

theorem shape_Vb_notXS {b : ℕ} (hb : 5 ≤ b) : shape (Multiset.replicate b ()) ∉ XS := by
  rw [shape_replicate' () (by omega)]
  intro h
  simp only [XS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  rcases h with h | h | h | h | h
  · have := congrArg Multiset.card h; simp at this
  · have := Multiset.singleton_inj.mp h; omega
  · have := Multiset.singleton_inj.mp h; omega
  · have := congrArg Multiset.card h; simp at this
  · have := congrArg Multiset.card h; simp at this

/-- The simple elements `⟨d^b⟩` have `↓z ≅ V_(b)`. -/
theorem iic_simple_Vb {s : Multiset γ} {b : ℕ} (hb : 2 ≤ b) (z : MultisetPartition s) (d : γ)
    (hz : nonunit z.blocks = {Multiset.replicate b d}) : Nonempty (Set.Iic z ≃o Vb b) := by
  obtain ⟨Θ⟩ := iic_simple_iso z (G := Multiset.replicate b d) (by simpa using hb) hz
  haveI : Nonempty γ := ⟨d⟩
  obtain ⟨Ψ⟩ := multisetPartition_map_iso (Multiset.replicate b d) (fun _ => ())
    (fun a _ a' _ _ => by
      simp only [Set.mem_setOf_eq] at *
      rw [Multiset.eq_of_mem_replicate ‹a ∈ _›, Multiset.eq_of_mem_replicate ‹a' ∈ _›])
  rw [Multiset.map_replicate] at Ψ
  exact ⟨Θ.trans Ψ⟩

/-- An element with `↓z ≅ V_(b)` (`b ≥ 3`) and one non-unit block is `⟨d^b⟩`. -/
theorem simple_of_iic_Vb {s : Multiset γ} {b : ℕ} (hb : 3 ≤ b) (z : MultisetPartition s)
    (Θ : Set.Iic z ≃o Vb b) {G : Multiset γ} (hG : nonunit z.blocks = {G}) :
    ∃ d, G = Multiset.replicate b d := by
  have hB0 : Multiset.replicate b () ≠ 0 := by
    intro h; have := congrArg Multiset.card h; simp at this; omega
  have hrk := rk_top_of_iso hB0 Θ
  have hm := rk_of_nonunit z hG
  simp only [Multiset.sum_singleton, Multiset.card_singleton, Multiset.card_replicate] at hrk hm
  have hG3 : 3 ≤ G.card := by omega
  obtain ⟨Ψ⟩ := iic_simple_iso z (G := G) (by omega) hG
  have hsh := shape_eq_of_iso G (Multiset.replicate b ()) hG3 (Ψ.symm.trans Θ)
  exact eq_replicate_of_shape () (by omega) hsh.symm

theorem nonunit_ne_zero_of_iic_Vb {s : Multiset γ} {b : ℕ} (hb : 2 ≤ b) (z : MultisetPartition s)
    (Θ : Set.Iic z ≃o Vb b) : nonunit z.blocks ≠ 0 := by
  intro h0
  have hB0 : Multiset.replicate b () ≠ 0 := by
    intro h; have := congrArg Multiset.card h; simp at this; omega
  have hrk := rk_top_of_iso hB0 Θ
  have := rk_of_nonunit z h0
  simp at hrk this
  omega

noncomputable def simpleCtor (s : Multiset γ) (b : ℕ) (hb : 2 ≤ b) :
    {d // d ∈ cnt b s} → MultisetPartition s :=
  fun d => ofNonunit s {Multiset.replicate b d.1} (by simpa using hb)
    (by rw [Multiset.sum_singleton]
        exact Multiset.le_count_iff_replicate_le.mp (le_count_of_mem_cnt d.2))

theorem simpleCtor_injective (s : Multiset γ) (b : ℕ) (hb : 2 ≤ b) :
    Function.Injective (simpleCtor s b hb) := by
  intro d d' h
  have h1 : nonunit (simpleCtor s b hb d).blocks = nonunit (simpleCtor s b hb d').blocks := by
    rw [h]
  simp only [simpleCtor, nonunit_ofNonunit] at h1
  have h2 := Multiset.singleton_inj.mp h1
  have : d.1 = d'.1 := by
    have hm : d.1 ∈ Multiset.replicate b d.1 := Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    rw [h2] at hm
    exact Multiset.eq_of_mem_replicate hm
  exact Subtype.ext this

/-- `c_b ≤ #{z : ↓z ≅ V_(b)}` (`b ≥ 2`). -/
theorem le_count_Vb (s : Multiset γ) {b : ℕ} (hb : 2 ≤ b) :
    (cnt b s).card ≤ Nat.card {z : MultisetPartition s // Nonempty (Set.Iic z ≃o Vb b)} := by
  rw [← Fintype.card_coe]
  refine le_card_of_inj _ (simpleCtor s b hb) (simpleCtor_injective s b hb) (fun d => ?_)
  exact iic_simple_Vb hb _ d.1 (by simp [simpleCtor, nonunit_ofNonunit])

/-- `#{z : ↓z ≅ V_(b)} ≤ c_b` for `b ≥ 5` (Theorem C). -/
theorem count_Vb_le (s : Multiset γ) {b : ℕ} (hb : 5 ≤ b) :
    Nat.card {z : MultisetPartition s // Nonempty (Set.Iic z ≃o Vb b)} ≤ (cnt b s).card := by
  rw [← Fintype.card_coe]
  refine card_le_of_cover _ (simpleCtor s b (by omega)) (fun z ⟨Θ⟩ => ?_)
  have hne := nonunit_ne_zero_of_iic_Vb (by omega) z Θ
  by_cases hm : IsMulti z
  · exact (theoremC (Multiset.replicate b ()) (shape_Vb_notXS hb) s z hm Θ).elim
  · have h1 : (nonunit z.blocks).card = 1 := by
      unfold IsMulti at hm
      have := Multiset.card_pos.mpr hne
      omega
    obtain ⟨G, hG⟩ := Multiset.card_eq_one.mp h1
    obtain ⟨d, rfl⟩ := simple_of_iic_Vb (by omega) z Θ hG
    have hs := nonunit_sum_le z
    rw [hG, Multiset.sum_singleton] at hs
    have hc : b ≤ s.count d := Multiset.le_count_iff_replicate_le.mpr hs
    refine ⟨⟨d, (mem_cnt (by omega)).mpr hc⟩, eq_of_nonunit_eq ?_⟩
    simp [simpleCtor, nonunit_ofNonunit, hG]

/-- `#{z : ↓z ≅ V_(4)} ≤ c_4 + c_5` (Theorem 4.1: the partner `⟨d², d³⟩`). -/
theorem count_V4_le (s : Multiset γ) :
    Nat.card {z : MultisetPartition s // Nonempty (Set.Iic z ≃o Vb 4)} ≤
      (cnt 4 s).card + (cnt 5 s).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_sum]
  let f : {d // d ∈ cnt 4 s} ⊕ {d // d ∈ cnt 5 s} → MultisetPartition s := fun i =>
    match i with
    | Sum.inl d => simpleCtor s 4 (by omega) d
    | Sum.inr d => ofNonunit s {Multiset.replicate 2 d.1, Multiset.replicate 3 d.1} (by simp)
        (by
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
          rw [← Multiset.replicate_add]
          exact Multiset.le_count_iff_replicate_le.mp (le_count_of_mem_cnt d.2))
  refine card_le_of_cover _ f (fun z ⟨Θ⟩ => ?_)
  have hne := nonunit_ne_zero_of_iic_Vb (by omega) z Θ
  have hs := nonunit_sum_le z
  by_cases hm : IsMulti z
  · obtain ⟨g, hg⟩ := partner_four () z hm Θ
    rw [hg] at hs
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
    rw [← Multiset.replicate_add] at hs
    have hc : 5 ≤ s.count g := Multiset.le_count_iff_replicate_le.mpr hs
    refine ⟨Sum.inr ⟨g, (mem_cnt (by omega)).mpr hc⟩, eq_of_nonunit_eq ?_⟩
    simp only [f, hg]
    exact nonunit_ofNonunit _ _ _ _
  · have h1 : (nonunit z.blocks).card = 1 := by
      unfold IsMulti at hm
      have := Multiset.card_pos.mpr hne
      omega
    obtain ⟨G, hG⟩ := Multiset.card_eq_one.mp h1
    obtain ⟨d, rfl⟩ := simple_of_iic_Vb (by omega) z Θ hG
    rw [hG, Multiset.sum_singleton] at hs
    have hc : 4 ≤ s.count d := Multiset.le_count_iff_replicate_le.mpr hs
    refine ⟨Sum.inl ⟨d, (mem_cnt (by omega)).mpr hc⟩, eq_of_nonunit_eq ?_⟩
    simp [f, simpleCtor, nonunit_ofNonunit, hG]

end upper2f

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper2g

/-! ### Transfer of the counts -/

theorem card_iic_congr {P P' Q : Type*} [PartialOrder P] [PartialOrder P'] [PartialOrder Q]
    (Φ : P ≃o P') :
    Nat.card {y : P // Nonempty (Set.Iic y ≃o Q)} =
      Nat.card {y : P' // Nonempty (Set.Iic y ≃o Q)} := by
  refine Nat.card_congr (Equiv.subtypeEquiv Φ.toEquiv (fun y => ?_))
  constructor
  · rintro ⟨e⟩; exact ⟨(iicIso Φ y).symm.trans e⟩
  · rintro ⟨e⟩; exact ⟨(iicIso Φ y).trans e⟩

variable {α : Type*} [DecidableEq α] {s : Multiset α}

/-- Fibres of the standard map over elements of rank `≤ 1` are trivial (**Lemma 1**). -/
theorem upMap_eq_of_rk_le_one (x : MultisetPartition s) (a b : MultisetPartition x.blocks)
    (ha : rk a ≤ 1) (h : upMap x b = upMap x a) : b = a := by
  have hb : (upFun x b).blocks = (upFun x a).blocks := congrArg (fun w : Set.Ici x => w.1.blocks) h
  have hrk : rk b = rk a := by
    have := congrArg Multiset.card hb
    rw [rk_upFun, rk_upFun] at this
    unfold rk; rw [this]
  rcases (show rk a = 0 ∨ rk a = 1 by omega) with h0 | h1
  · have e1 := nonunit_card_le_rk a
    have e2 := nonunit_card_le_rk b
    exact eq_of_nonunit_eq (by
      rw [Multiset.card_eq_zero.mp (by omega : (nonunit b.blocks).card = 0),
        Multiset.card_eq_zero.mp (by omega : (nonunit a.blocks).card = 0)])
  · obtain ⟨P, hP, hPW, hPa⟩ := rank_one_le a h1
    obtain ⟨Q, hQ, hQW, hQb⟩ := rank_one_le b (by omega)
    rw [upFun_blocks_eq, upFun_blocks_eq, hPa, hQb] at hb
    simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.singleton_add] at hb
    have := pair_eq_of_merge_eq x hQ hP hQW hPW hb
    exact eq_of_nonunit_eq (by rw [hPa, hQb, this])

/-- Atoms of `[x, 1̂]` are at least as many as atoms of `V(x.blocks)`. -/
theorem atoms_le (x : MultisetPartition s) :
    Nat.card {z : MultisetPartition x.blocks // Nonempty (Set.Iic z ≃o Fin (1 + 1))} ≤
      Nat.card {y : Set.Ici x // Nonempty (Set.Iic y ≃o Fin (1 + 1))} := by
  have key : ∀ z : MultisetPartition x.blocks, Nonempty (Set.Iic z ≃o Fin (1 + 1)) →
      Nonempty (Set.Iic (upMap x z) ≃o Fin (1 + 1)) := by
    rintro z ⟨Θ⟩
    have hz := rk_of_iic_fin z Θ
    obtain ⟨Ψ⟩ := iic_iso_of_fibre (upMap x) (upMap_surjective x) (upMap_lift x) z
      (fun a ha b hab => upMap_eq_of_rk_le_one x a b (by have := rk_mono ha; omega) hab)
    exact ⟨Ψ.symm.trans Θ⟩
  refine Nat.card_le_card_of_injective (fun z => ⟨upMap x z.1, key z.1 z.2⟩) ?_
  intro z z' h
  have h' : upMap x z.1 = upMap x z'.1 := congrArg Subtype.val h
  obtain ⟨Θ⟩ := z'.2
  exact Subtype.ext (upMap_eq_of_rk_le_one x z'.1 z.1 (by rw [rk_of_iic_fin z'.1 Θ]) h')

/-- The rank of the top: `|t| = |x.blocks|` for `[x, 1̂] ≅ V_t`. -/
theorem card_eq_of_ici_iso {β : Type*} [DecidableEq β] (x : MultisetPartition s) (hs : s ≠ 0)
    {t : Multiset β} (ht : t ≠ 0) (Φ : Set.Ici x ≃o MultisetPartition t) :
    x.blocks.card = t.card := by
  let f : Set.Ici x → ℕ := fun y => x.blocks.card - y.1.blocks.card
  have hf : ∀ a b : Set.Ici x, a ⋖ b → f b = f a + 1 := by
    intro a b h
    have hamb : a.1 ⋖ b.1 := ⟨h.1, fun c h1 h2 => h.2 (c := ⟨c, le_trans a.2 h1.le⟩) h1 h2⟩
    have h1 := ((covBy_iff_card _ _).mp hamb).2
    have h2 := card_le_of_le (show x ≤ a.1 from a.2)
    simp only [f]
    omega
  have hf' : ∀ b : Set.Ici x, f b ≠ 0 → ∃ a, a ⋖ b := by
    intro b hb
    obtain ⟨P, hP⟩ := upMap_surjective x b
    have hPb : P.blocks.card = b.1.blocks.card := by
      rw [← hP]; exact (rk_upFun x P).symm
    have hrk : rk P ≠ 0 := by
      unfold rk; simp only [f] at hb; omega
    obtain ⟨P', hP'⟩ := rk_ne_zero hrk
    have hamb : (upMap x P').1 ⋖ (upMap x P).1 := by
      rw [covBy_iff_card]
      refine ⟨(upMap x).monotone hP'.le, ?_⟩
      show (upFun x P').blocks.card = (upFun x P).blocks.card + 1
      rw [rk_upFun, rk_upFun]
      exact ((covBy_iff_card _ _).mp hP').2
    refine ⟨upMap x P', ?_⟩
    rw [← hP]
    exact ⟨hamb.1, fun c h1 h2 => hamb.2 h1 h2⟩
  have hrank := rank_iso f rk hf hf' (fun _ _ h => rk_covBy h) (fun _ h => rk_ne_zero h) Φ
  let ytop : Set.Ici x := ⟨oneBlock s hs, le_oneBlock hs x⟩
  have htop : Φ ytop = oneBlock t ht := by
    apply le_antisymm (le_oneBlock ht _)
    have := Φ.monotone (show Φ.symm (oneBlock t ht) ≤ ytop from le_oneBlock hs _)
    rwa [OrderIso.apply_symm_apply] at this
  have := hrank ytop
  rw [htop, rk_oneBlock] at this
  simp only [f, ytop, oneBlock, Multiset.card_singleton] at this
  have hW : 1 ≤ x.blocks.card := by
    rcases Nat.eq_zero_or_pos x.blocks.card with h0 | h0
    · exfalso; apply hs
      rw [← x.sum_blocks, Multiset.card_eq_zero.mp h0]; simp
    · exact h0
  have hT : 1 ≤ t.card := Multiset.card_pos.mpr ht
  omega

omit [DecidableEq α] in
/-- Blocks of at most two elements are free. -/
theorem free_of_card_le_two {W : Multiset (Multiset α)} (h : W.card ≤ 2) : Free W := by
  intro S T hS hT hd hS0 hT0 _
  have hle := add_le_of_disjoint hS hT hd
  have h1 := Multiset.card_pos.mpr hS0
  have h2 := Multiset.card_pos.mpr hT0
  apply Multiset.eq_of_le_of_card_le hle
  rw [Multiset.card_add]
  omega

/-! ### Counting the colours -/

variable {γ : Type*} [DecidableEq γ]

theorem cnt_anti {b b' : ℕ} (h : b ≤ b') (u : Multiset γ) : cnt b' u ⊆ cnt b u := by
  intro g hg
  unfold cnt at *
  rw [Finset.mem_filter] at *
  exact ⟨hg.1, le_trans h hg.2⟩

theorem cnt_eq_empty {b : ℕ} {u : Multiset γ} (h : u.card < b) : cnt b u = ∅ := by
  apply Finset.filter_false_of_mem
  intro g _ hg
  have := Multiset.count_le_card g u
  omega

theorem card_eq_sum_cnt (u : Multiset γ) {K : ℕ} (hK : u.card ≤ K) :
    u.card = ∑ i ∈ Finset.range K, (cnt (i + 1) u).card := by
  have h1 : ∀ i, (cnt (i + 1) u).card = ∑ g ∈ u.toFinset, if i + 1 ≤ u.count g then 1 else 0 := by
    intro i; unfold cnt; rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_lhs => rw [← Multiset.toFinset_sum_count_eq u]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.card_filter]
  have : (Finset.range K).filter (fun i => i + 1 ≤ u.count g) = Finset.range (u.count g) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := Multiset.count_le_card g u
    omega
  rw [this, Finset.card_range]

theorem shape_count_eq (u : Multiset γ) (n : ℕ) :
    (shape u).count n = (u.toFinset.filter (fun g => u.count g = n)).card := by
  unfold shape
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val, Multiset.toFinset_val]
  congr 1
  apply Multiset.filter_congr
  intro g _
  exact eq_comm

theorem filter_card_add (u : Multiset γ) (n : ℕ) :
    (u.toFinset.filter (fun g => u.count g = n)).card + (cnt (n + 1) u).card =
      (u.toFinset.filter (fun g => n ≤ u.count g)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext g
    simp only [cnt, Finset.mem_union, Finset.mem_filter]
    by_cases hm : g ∈ u.toFinset
    · simp only [hm, true_and]
      constructor
      · rintro (h | h) <;> omega
      · intro h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr h'
    · simp [hm]
  · rw [Finset.disjoint_left]
    intro g h1 h2
    simp only [cnt, Finset.mem_filter] at h1 h2
    have := h1.2
    have := h2.2
    omega

/-- Equal colour counts `c_b` for all `b` give equal shapes. -/
theorem shape_eq_of_cnt {δ : Type*} [DecidableEq δ] (u : Multiset γ) (v : Multiset δ)
    (h : ∀ b, (cnt b u).card = (cnt b v).card) : shape u = shape v := by
  ext n
  rw [shape_count_eq, shape_count_eq]
  have e1 := filter_card_add u n
  have e2 := filter_card_add v n
  have h3 := h (n + 1)
  have h4 := h n
  unfold cnt at h4
  omega

/-- The atom-count arithmetic: the atom count `C(r,2) + d` and `k` fix `(r, d)`. -/
theorem rd_eq {r d r' d' k : ℕ} (hk : 3 ≤ k) (hd : d ≤ r) (hd' : d' ≤ r') (h1 : r + d ≤ k)
    (h1' : r' + d' ≤ k) (h0 : d = 0 → r = k) (h0' : d' = 0 → r' = k)
    (h : r.choose 2 + d = r'.choose 2 + d') : r = r' ∧ d = d' := by
  have step : ∀ {r d r' d' : ℕ}, d ≤ r → r + d ≤ k → (d' = 0 → r' = k) →
      r.choose 2 + d = r'.choose 2 + d' → r < r' → False := by
    intro r d r' d' hd h1 h0' h hlt
    have c1 : (r + 1).choose 2 = r + r.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have c2 : (r + 2).choose 2 = (r + 1) + (r + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rcases (show r' = r + 1 ∨ r + 2 ≤ r' by omega) with e | e
    · subst e
      have hd0 : d' = 0 := by omega
      have := h0' hd0
      omega
    · have := Nat.choose_le_choose 2 e
      omega
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · exact (step hd h1 h0' h hlt).elim
  · subst heq; exact ⟨rfl, by omega⟩
  · exact (step hd' h1' h0 h.symm hgt).elim

theorem choose_two_lt {a b : ℕ} (ha : 1 ≤ a) (h : a < b) : a.choose 2 < b.choose 2 := by
  have c1 : (a + 1).choose 2 = a + a.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have := Nat.choose_le_choose 2 (show a + 1 ≤ b by omega)
  omega

end upper2g

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper2h

theorem filter_const_card {γ : Type*} (P : Prop) [Decidable P] (S : Finset γ) :
    (S.filter (fun _ => P)).card = if P then S.card else 0 := by
  by_cases h : P <;> simp [h]

theorem sum_range_four (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 4), f i = f 0 + f 1 + f 2 + f 3 + ∑ i ∈ Finset.range k, f (i + 4) := by
  rw [add_comm k 4, Finset.sum_range_add]
  simp [Finset.sum_range_succ, add_comm]

theorem cnt_zero_eq {γ : Type*} [DecidableEq γ] (u : Multiset γ) : cnt 0 u = cnt 1 u := by
  ext g
  simp only [cnt, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨h, -⟩; exact ⟨h, Multiset.count_pos.mpr h⟩
  · rintro ⟨h, -⟩; exact ⟨h, Nat.zero_le _⟩

theorem cnt_card_anti {γ : Type*} [DecidableEq γ] (u : Multiset γ) (b b' : ℕ) (h : b ≤ b') :
    (cnt b' u).card ≤ (cnt b u).card :=
  Finset.card_le_card (cnt_anti h u)

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α}

theorem subsingleton_zero (P Q : MultisetPartition (0 : Multiset β)) : P = Q := by
  have hP := eq_zero_of_sum_eq_zero P.blocks_ne_zero P.sum_blocks
  have hQ := eq_zero_of_sum_eq_zero Q.blocks_ne_zero Q.sum_blocks
  exact MultisetPartition.ext (by rw [hP, hQ])

/-- **Problem (c).** If the upper interval `[x, 1̂]` is isomorphic to some `V_t`
(any colour type, any `t`), then the blocks of `x` are free. -/
theorem free_of_ici_iso (x : MultisetPartition s) (t : Multiset β)
    (hΦ : Nonempty (Set.Ici x ≃o MultisetPartition t)) : Free x.blocks := by
  obtain ⟨Φ⟩ := hΦ
  by_cases hk : x.blocks.card ≤ 2
  · exact free_of_card_le_two hk
  push Not at hk
  have hs : s ≠ 0 := by
    intro h0
    subst h0
    have := eq_zero_of_sum_eq_zero x.blocks_ne_zero x.sum_blocks
    rw [this] at hk
    simp at hk
  have ht : t ≠ 0 := by
    intro h0
    subst h0
    have e := subsingleton_zero (Φ ⟨x, Set.mem_Ici.mpr le_rfl⟩) (Φ ⟨oneBlock s hs, le_oneBlock hs x⟩)
    have e2 := congrArg (fun y : Set.Ici x => y.1.blocks.card) (Φ.injective e)
    simp only [oneBlock, Multiset.card_singleton] at e2
    omega
  have hcard := card_eq_of_ici_iso x hs ht Φ
  set W := x.blocks with hWdef
  set k := W.card with hkdef
  -- transfer of the counts along `[x, 1̂] ≅ V_t` and the standard map
  have tr : ∀ (Q : Type) [PartialOrder Q], OneAtom Q →
      Nat.card {z : MultisetPartition t // Nonempty (Set.Iic z ≃o Q)} ≤
        Nat.card {z : MultisetPartition W // Nonempty (Set.Iic z ≃o Q)} := by
    intro Q _ hQ
    rw [← card_iic_congr Φ]
    exact card_le_of_oneAtom x Q hQ
  have chain : ∀ m, 1 ≤ m →
      (cnt (2 * m) t).card + ((cnt 3 t).filter (fun _ => m = 2)).card + (cnt m t).card.choose 2 ≤
        (cnt (2 * m) W).card + ((cnt 3 W).filter (fun _ => m = 2)).card +
          (cnt m W).card.choose 2 := by
    intro m hm
    rw [← chain_count t hm, ← chain_count W hm]
    exact tr (Fin (m + 1)) (oneAtom_fin _)
  have atoms : (cnt 2 W).card + (cnt 1 W).card.choose 2 ≤
      (cnt 2 t).card + (cnt 1 t).card.choose 2 := by
    have h1 := chain_count t (m := 1) le_rfl
    have h2 := chain_count W (m := 1) le_rfl
    have h3 := atoms_le x
    rw [card_iic_congr Φ, ← hWdef] at h3
    rw [filter_const_card, if_neg (by omega), Nat.mul_one] at h1 h2
    omega
  have q1 := chain 1 le_rfl
  have q2 := chain 2 (by omega)
  have q3 := chain 3 (by omega)
  have q4 := chain 4 (by omega)
  simp only [filter_const_card] at q1 q2 q3 q4
  norm_num at q1 q2 q3 q4
  have v4 : (cnt 4 t).card ≤ (cnt 4 W).card + (cnt 5 W).card :=
    (le_count_Vb t (b := 4) (by omega)).trans ((tr (Vb 4) (oneAtom_Vb 4)).trans (count_V4_le W))
  have vb : ∀ b, 5 ≤ b → (cnt b t).card ≤ (cnt b W).card := fun b hb =>
    (le_count_Vb t (b := b) (by omega)).trans ((tr (Vb b) (oneAtom_Vb b)).trans (count_Vb_le W hb))
  -- the sums `k = Σ c_b`
  have sW := card_eq_sum_cnt W (K := k + 4) (by omega)
  have sT := card_eq_sum_cnt t (K := k + 4) (by omega)
  rw [sum_range_four] at sW sT
  simp only [zero_add, Nat.reduceAdd] at sW sT
  -- `(r, d)` agree
  have restW : ∀ i ∈ Finset.range k, (cnt (i + 4 + 1) W).card ≤ (cnt 2 W).card :=
    fun i _ => cnt_card_anti W 2 (i + 4 + 1) (by omega)
  have restT : ∀ i ∈ Finset.range k, (cnt (i + 4 + 1) t).card ≤ (cnt 2 t).card :=
    fun i _ => cnt_card_anti t 2 (i + 4 + 1) (by omega)
  have zW : (cnt 2 W).card = 0 → (cnt 1 W).card = k := by
    intro h0
    have h3 := cnt_card_anti W 2 3 (by omega)
    have h4 := cnt_card_anti W 2 4 (by omega)
    have hz : ∑ i ∈ Finset.range k, (cnt (i + 4 + 1) W).card = 0 :=
      Finset.sum_eq_zero (fun i hi => by have := restW i hi; omega)
    omega
  have zT : (cnt 2 t).card = 0 → (cnt 1 t).card = k := by
    intro h0
    have h3 := cnt_card_anti t 2 3 (by omega)
    have h4 := cnt_card_anti t 2 4 (by omega)
    have hz : ∑ i ∈ Finset.range k, (cnt (i + 4 + 1) t).card = 0 :=
      Finset.sum_eq_zero (fun i hi => by have := restT i hi; omega)
    omega
  obtain ⟨e1, e2⟩ := rd_eq (k := k) (by omega) (cnt_card_anti W 1 2 (by omega)) (cnt_card_anti t 1 2 (by omega))
    (by omega) (by omega) zW zT (by omega)
  -- all `c_b` with `b ≥ 5` agree, and `c_3 + c_4`
  have hle : ∀ i ∈ Finset.range k, (cnt (i + 4 + 1) t).card ≤ (cnt (i + 4 + 1) W).card :=
    fun i _ => vb _ (by omega)
  have hsum := Finset.sum_le_sum hle
  rw [e2] at q2
  have h34 : (cnt 3 t).card + (cnt 4 t).card = (cnt 3 W).card + (cnt 4 W).card := by omega
  have hsumeq : ∑ i ∈ Finset.range k, (cnt (i + 4 + 1) t).card =
      ∑ i ∈ Finset.range k, (cnt (i + 4 + 1) W).card := by omega
  have hbig : ∀ b, 5 ≤ b → (cnt b t).card = (cnt b W).card := by
    intro b hb
    by_cases hbk : b < k + 5
    · have := (Finset.sum_eq_sum_iff_of_le hle).mp hsumeq (b - 5) (Finset.mem_range.mpr (by omega))
      rwa [show b - 5 + 4 + 1 = b by omega] at this
    · rw [cnt_eq_empty (show t.card < b by omega), cnt_eq_empty (show W.card < b by omega)]
      simp
  have e6 := hbig 6 (by omega)
  have e8 := hbig 8 (by omega)
  have a43 := cnt_card_anti W 3 4 (by omega)
  have a54 := cnt_card_anti W 4 5 (by omega)
  -- `c_3` and `c_4`
  have e3 : (cnt 3 t).card ≤ (cnt 3 W).card := by
    by_contra hc
    push Not at hc
    have := choose_two_lt (a := (cnt 3 W).card) (by omega) hc
    omega
  have e4 : (cnt 4 t).card = (cnt 4 W).card := by
    by_contra hc
    have hc' : (cnt 4 W).card < (cnt 4 t).card := by omega
    rcases Nat.eq_zero_or_pos (cnt 4 W).card with h0 | h0
    · omega
    · have := choose_two_lt (a := (cnt 4 W).card) h0 hc'
      omega
  have hall : ∀ b, (cnt b W).card = (cnt b t).card := by
    intro b
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b by omega)
      with rfl | rfl | rfl | rfl | rfl | hb
    · rw [cnt_zero_eq, cnt_zero_eq]; exact e1
    · exact e1
    · exact e2
    · omega
    · exact e4.symm
    · exact (hbig b hb).symm
  have hsh := shape_eq_of_cnt W t hall
  -- equal shapes: `V_W ≅ V_t`, so `|[x, 1̂]| = |V_W|` and `W` is free
  obtain ⟨g, -⟩ := Multiset.exists_mem_of_ne_zero ht
  haveI : Nonempty β := ⟨g⟩
  obtain ⟨f, hf, hft⟩ := exists_rename_of_shape W.card W t rfl hsh
  obtain ⟨Ψ⟩ := multisetPartition_map_iso W f hf
  rw [hft] at Ψ
  have hc1 : Nat.card (Set.Ici x) = Nat.card (MultisetPartition W) :=
    (Nat.card_congr Φ.toEquiv).trans (Nat.card_congr Ψ.toEquiv).symm
  exact (card_Ici_le x).2.mp hc1

/-- **Corollary.** If the blocks of `x` are free and those of `y` are not, the upper intervals
`[x, 1̂]` and `[y, 1̂]` are not isomorphic (no hypothesis on the shapes or the colour types). -/
theorem ici_not_iso_of_free_of_not_free {s' : Multiset β} (x : MultisetPartition s)
    (y : MultisetPartition s') (hx : Free x.blocks) (hy : ¬ Free y.blocks) :
    IsEmpty (Set.Ici x ≃o Set.Ici y) :=
  ⟨fun e => hy (free_of_ici_iso y x.blocks ⟨e.symm.trans (upIso x hx).symm⟩)⟩

end upper2h

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.free_of_ici_iso
#print axioms OMA.S_oeis_a369713.ici_not_iso_of_free_of_not_free
#print axioms OMA.S_oeis_a369713.card_le_of_oneAtom
#print axioms OMA.S_oeis_a369713.chain_count
