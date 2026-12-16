import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cover
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Preorder.Chain
import Mathlib.Algebra.Order.Group.End

-- Declarations below, up to the section "Intervals", are copied verbatim from Automorphisms8.lean.

namespace OMA.S_oeis_a369713

/-- Refinement of multiset partitions: `P` refines `Q` if the blocks of `P` can be grouped so
that the unions of the groups are the blocks of `Q`. -/
def PRefines {α : Type*} (P Q : Multiset (Multiset α)) : Prop :=
  ∃ blocks : Multiset (Multiset (Multiset α)), blocks.sum = P ∧ blocks.map Multiset.sum = Q

/-- The partitions of the multiset `s` into nonempty blocks. -/
@[ext] structure MultisetPartition {α : Type*} (s : Multiset α) where
  /-- The blocks. -/
  blocks : Multiset (Multiset α)
  sum_blocks : blocks.sum = s
  blocks_ne_zero : ∀ B ∈ blocks, B ≠ 0

theorem mem_sum_of_mem {α : Type*} {P : Multiset (Multiset α)} {B : Multiset α} {a : α}
    (hB : B ∈ P) (ha : a ∈ B) : a ∈ P.sum :=
  Multiset.mem_of_le (Multiset.le_sum_of_mem hB) ha

section partitions

variable {α : Type*}

theorem prefines_refl (P : Multiset (Multiset α)) : PRefines P P :=
  ⟨P.map (fun a => ({a} : Multiset (Multiset α))), Multiset.sum_map_singleton P, by simp⟩

theorem map_split_gen {β γ : Type*} (f : β → γ) (s : Multiset β)
    (u v : Multiset γ) (h : s.map f = u + v) :
    ∃ a b, s = a + b ∧ a.map f = u ∧ b.map f = v := by
  classical
  induction u using Multiset.induction_on generalizing s with
  | empty => exact ⟨0, s, by simp, by simp, by simpa using h⟩
  | cons c u ih =>
    have hc : c ∈ s.map f := by rw [h]; simp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    have ht : t.map f = u + v := by simpa using h
    obtain ⟨a', b, rfl, ha', hb⟩ := ih t ht
    exact ⟨a ::ₘ a', b, by simp, by simp [ha'], hb⟩

theorem sum_sum_gen (s : Multiset (Multiset (Multiset α))) :
    s.sum.sum = (s.map Multiset.sum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem prefines_group (c b : Multiset (Multiset (Multiset α)))
    (h : b.map Multiset.sum = c.sum) : PRefines b.sum (c.map Multiset.sum) := by
  induction c using Multiset.induction_on generalizing b with
  | empty =>
    have hb : b = 0 := by simpa using h
    subst b
    exact ⟨0, by simp, by simp⟩
  | cons a c ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen Multiset.sum b a c.sum (by simpa using h)
    obtain ⟨d, hd, he⟩ := ih v hv
    refine ⟨u.sum ::ₘ d, ?_, ?_⟩
    · simp [hd]
    · simp [he, sum_sum_gen, hu]

theorem prefines_trans {P Q R : Multiset (Multiset α)} (hPQ : PRefines P Q)
    (hQR : PRefines Q R) : PRefines P R := by
  obtain ⟨b, rfl, hb⟩ := hPQ
  obtain ⟨c, hc, rfl⟩ := hQR
  exact prefines_group c b (hb.trans hc.symm)

theorem blocks_card_gen (b : Multiset (Multiset (Multiset α)))
    (hb : ∀ s ∈ b, s ≠ 0) :
    b.card ≤ b.sum.card ∧ (b.card = b.sum.card → b.map Multiset.sum = b.sum) := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons s b ih =>
    have hs : s ≠ 0 := hb s (by simp)
    have hsc : 0 < s.card := Multiset.card_pos.mpr hs
    obtain ⟨hle, heq⟩ := ih (fun t ht => hb t (by simp [ht]))
    constructor
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
      omega
    · intro he
      have hsc1 : s.card = 1 := by
        simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add] at he
        omega
      have hbc : b.card = b.sum.card := by
        simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add] at he
        omega
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hsc1
      simp [heq hbc]

theorem prefines_card {P Q : Multiset (Multiset α)} (hQ : ∀ B ∈ Q, B ≠ 0)
    (h : PRefines P Q) : Q.card ≤ P.card ∧ (Q.card = P.card → P = Q) := by
  obtain ⟨b, rfl, rfl⟩ := h
  have hb : ∀ s ∈ b, s ≠ 0 := by
    intro s hs he
    exact hQ s.sum (Multiset.mem_map_of_mem _ hs) (by simp [he])
  have := blocks_card_gen b hb
  simp only [Multiset.card_map]
  exact ⟨this.1, fun h => (this.2 h).symm⟩

instance multisetPartitionOrder (s : Multiset α) : PartialOrder (MultisetPartition s) where
  le P Q := PRefines P.blocks Q.blocks
  lt P Q := PRefines P.blocks Q.blocks ∧ ¬ PRefines Q.blocks P.blocks
  le_refl P := prefines_refl P.blocks
  le_trans _ _ _ := prefines_trans
  le_antisymm P Q hPQ hQP := by
    apply MultisetPartition.ext
    obtain ⟨h1, h2⟩ := prefines_card Q.blocks_ne_zero hPQ
    exact h2 (Nat.le_antisymm h1 (prefines_card P.blocks_ne_zero hQP).1)

theorem multisetPartition_le_iff {s : Multiset α} (P Q : MultisetPartition s) :
    P ≤ Q ↔ PRefines P.blocks Q.blocks := Iff.rfl

theorem psum_map_map {β : Type*} (f : α → β) (B : Multiset (Multiset α)) :
    (B.map (Multiset.map f)).sum = B.sum.map f := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih => simp [ih]

theorem prefines_map {β : Type*} (f : α → β) {P Q : Multiset (Multiset α)} (h : PRefines P Q) :
    PRefines (P.map (Multiset.map f)) (Q.map (Multiset.map f)) := by
  obtain ⟨b, rfl, rfl⟩ := h
  refine ⟨b.map (Multiset.map (Multiset.map f)), ?_, ?_⟩
  · rw [psum_map_map]
  · rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c _
    exact psum_map_map f c

/-- Renaming the colours by a map injective on the colours of `s`. -/
theorem multisetPartition_map_iso {β : Type*} [Nonempty α] (s : Multiset α) (f : α → β)
    (hf : Set.InjOn f {a | a ∈ s}) :
    Nonempty (MultisetPartition s ≃o MultisetPartition (s.map f)) := by
  classical
  let g : β → α := Function.invFunOn f {a | a ∈ s}
  have hgf : ∀ a ∈ s, g (f a) = a := fun a ha => hf.leftInvOn_invFunOn ha
  have memP : ∀ (P : MultisetPartition s), ∀ B ∈ P.blocks, ∀ a ∈ B, a ∈ s := by
    intro P B hB a ha
    rw [← P.sum_blocks]
    exact mem_sum_of_mem hB ha
  have back : ∀ (P : MultisetPartition s),
      (P.blocks.map (Multiset.map f)).map (Multiset.map g) = P.blocks := by
    intro P
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id P.blocks]
    apply Multiset.map_congr rfl
    intro B hB
    simp only [Function.comp_apply, Multiset.map_map, id]
    conv_rhs => rw [← Multiset.map_id B]
    exact Multiset.map_congr rfl (fun a ha => hgf a (memP P B hB a ha))
  let F : MultisetPartition s → MultisetPartition (s.map f) := fun P =>
    ⟨P.blocks.map (Multiset.map f), by rw [psum_map_map, P.sum_blocks], by
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
      simpa using P.blocks_ne_zero C hC⟩
  have gs : (s.map f).map g = s := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl (fun a ha => hgf a ha)
  let G : MultisetPartition (s.map f) → MultisetPartition s := fun Q =>
    ⟨Q.blocks.map (Multiset.map g), by rw [psum_map_map, Q.sum_blocks, gs], by
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
      simpa using Q.blocks_ne_zero C hC⟩
  have memQ : ∀ (Q : MultisetPartition (s.map f)), ∀ B ∈ Q.blocks, ∀ b ∈ B, b ∈ s.map f := by
    intro Q B hB b hb
    rw [← Q.sum_blocks]
    exact mem_sum_of_mem hB hb
  have fg : ∀ b ∈ s.map f, f (g b) = b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    rw [hgf a ha]
  have FG : ∀ Q, F (G Q) = Q := by
    intro Q
    apply MultisetPartition.ext
    show (Q.blocks.map (Multiset.map g)).map (Multiset.map f) = Q.blocks
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id Q.blocks]
    apply Multiset.map_congr rfl
    intro B hB
    simp only [Function.comp_apply, Multiset.map_map, id]
    conv_rhs => rw [← Multiset.map_id B]
    exact Multiset.map_congr rfl (fun b hb => fg b (memQ Q B hB b hb))
  have GF : ∀ P, G (F P) = P := fun P => MultisetPartition.ext (back P)
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := GF
    right_inv := FG
    map_rel_iff' := ?_ }⟩
  intro P Q
  constructor
  · intro h
    have := prefines_map g h
    show PRefines P.blocks Q.blocks
    have e1 := back P
    have e2 := back Q
    change PRefines ((P.blocks.map (Multiset.map f)).map (Multiset.map g))
      ((Q.blocks.map (Multiset.map f)).map (Multiset.map g)) at this
    rw [e1, e2] at this
    exact this
  · intro h
    exact prefines_map f h

end partitions

/-! ## Intervals (ANS-257)

New material: upper intervals `[x, 1̂]` (theorem 1 of ANS-257), lower intervals of two-block
elements (the two-block case of the corollary of theorem 2), and an interval of `V_(2,2,1)` that is
not isomorphic to any lower interval (proposition 3). -/

section intervals

variable {α : Type*}

theorem sum_ne_zero_of_ne_zero {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0) (hne : P ≠ 0) :
    P.sum ≠ 0 := by
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hne
  intro h
  apply hP B hB
  apply Multiset.le_zero.mp
  rw [← h]
  exact Multiset.le_sum_of_mem hB

theorem eq_zero_of_sum_eq_zero {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0)
    (h : P.sum = 0) : P = 0 := by
  by_contra hne
  exact sum_ne_zero_of_ne_zero hP hne h

theorem le_of_mem_blocks {s : Multiset α} (P : MultisetPartition s) {B : Multiset α}
    (hB : B ∈ P.blocks) : B ≤ s := by
  rw [← P.sum_blocks]
  exact Multiset.le_sum_of_mem hB

theorem card_le_card_sum {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0) :
    P.card ≤ P.sum.card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    have h1 : 0 < B.card := Multiset.card_pos.mpr (hP B (by simp))
    have h2 := ih (fun C hC => hP C (by simp [hC]))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
    omega

/-- `V_s` is finite. -/
instance multisetPartition_finite (s : Multiset α) : Finite (MultisetPartition s) := by
  classical
  let M : Multiset (Multiset α) := s.card • s.powerset
  have hle : ∀ P : MultisetPartition s, P.blocks ∈ M.powerset := by
    intro P
    rw [Multiset.mem_powerset, Multiset.le_iff_count]
    intro B
    by_cases hB : B ∈ P.blocks
    · have h1 : P.blocks.count B ≤ P.blocks.card := Multiset.count_le_card B P.blocks
      have h2 : P.blocks.card ≤ s.card := by
        have := card_le_card_sum P.blocks_ne_zero
        rwa [P.sum_blocks] at this
      have h3 : 0 < s.powerset.count B :=
        Multiset.count_pos.mpr (Multiset.mem_powerset.mpr (le_of_mem_blocks P hB))
      simp only [M, Multiset.count_nsmul]
      nlinarith
    · rw [Multiset.count_eq_zero.mpr hB]
      exact Nat.zero_le _
  have hfin : Finite {b : Multiset (Multiset α) | b ∈ M.powerset} :=
    (Multiset.finite_toSet _).to_subtype
  exact Finite.of_injective
    (fun P : MultisetPartition s =>
      (⟨P.blocks, hle P⟩ : {b : Multiset (Multiset α) | b ∈ M.powerset}))
    (fun P Q h => MultisetPartition.ext (congrArg Subtype.val h))

/-! ### (I1) The standard map onto an upper interval -/

/-- The standard map `V(x.blocks) → [x, 1̂]`: a partition of the blocks of `x` (the blocks are the
colours) is sent to the partition whose blocks are the unions of the groups. -/
def upFun {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    MultisetPartition s where
  blocks := P.blocks.map Multiset.sum
  sum_blocks := by rw [← sum_sum_gen, P.sum_blocks, x.sum_blocks]
  blocks_ne_zero := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
    refine sum_ne_zero_of_ne_zero (fun D hD => x.blocks_ne_zero D ?_) (P.blocks_ne_zero C hC)
    rw [← P.sum_blocks]
    exact mem_sum_of_mem hC hD

theorem le_upFun {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    x ≤ upFun x P :=
  ⟨P.blocks, P.sum_blocks, rfl⟩

/-- (I1) The standard map `V(x.blocks) →o [x, 1̂]`. -/
def upMap {s : Multiset α} (x : MultisetPartition s) : MultisetPartition x.blocks →o Set.Ici x where
  toFun P := ⟨upFun x P, le_upFun x P⟩
  monotone' := by
    intro P Q h
    obtain ⟨b, hb, hb'⟩ := h
    show PRefines (P.blocks.map Multiset.sum) (Q.blocks.map Multiset.sum)
    refine ⟨b.map (Multiset.map Multiset.sum), ?_, ?_⟩
    · rw [psum_map_map, hb]
    · rw [← hb', Multiset.map_map, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro D _
      exact (sum_sum_gen D).symm

theorem upMap_blocks {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    (upMap x P).1.blocks = P.blocks.map Multiset.sum := rfl

/-- (I1) The standard map is surjective. -/
theorem upMap_surjective {s : Multiset α} (x : MultisetPartition s) :
    Function.Surjective (upMap x) := by
  rintro ⟨z, hz⟩
  have hz' : PRefines x.blocks z.blocks := hz
  obtain ⟨b, hb, hb'⟩ := hz'
  refine ⟨⟨b, hb, ?_⟩, ?_⟩
  · intro D hD h0
    apply z.blocks_ne_zero D.sum
    · rw [← hb']
      exact Multiset.mem_map_of_mem _ hD
    · rw [h0]
      simp
  · apply Subtype.ext
    apply MultisetPartition.ext
    exact hb'

theorem lift_grouping {β γ : Type*} (f : β → γ) (c : Multiset (Multiset γ)) :
    ∀ (P : Multiset β), P.map f = c.sum →
      ∃ d : Multiset (Multiset β), d.sum = P ∧ d.map (Multiset.map f) = c := by
  induction c using Multiset.induction_on with
  | empty =>
    intro P h
    simp only [Multiset.sum_zero, Multiset.map_eq_zero] at h
    exact ⟨0, by simp [h], by simp⟩
  | cons a c ih =>
    intro P h
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen f P a c.sum (by simpa using h)
    obtain ⟨d, hd, hd'⟩ := ih v hv
    exact ⟨u ::ₘ d, by simp [hd], by simp [hd', hu]⟩

/-- If the standard map is injective, it reflects the order. -/
theorem upMap_le_of_injective {s : Multiset α} (x : MultisetPartition s)
    (hinj : Function.Injective (upMap x)) {P Q : MultisetPartition x.blocks}
    (h : upMap x P ≤ upMap x Q) : P ≤ Q := by
  have h' : PRefines (P.blocks.map Multiset.sum) (Q.blocks.map Multiset.sum) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨d, hd, hd'⟩ := lift_grouping Multiset.sum c P.blocks hc.symm
  have hne : ∀ D ∈ d.map Multiset.sum, D ≠ 0 := by
    intro D hD h0
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
    apply (upMap x Q).1.blocks_ne_zero (E.map Multiset.sum).sum
    · rw [upMap_blocks, ← hc', ← hd']
      exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hE)
    · rw [← sum_sum_gen, h0]
      simp
  let P' : MultisetPartition x.blocks :=
    ⟨d.map Multiset.sum, by rw [← sum_sum_gen, hd, P.sum_blocks], hne⟩
  have hPP' : P ≤ P' := ⟨d, hd, rfl⟩
  have hP'Q : upMap x P' = upMap x Q := by
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [upMap_blocks, upMap_blocks, ← hc', ← hd', Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro D _
    exact sum_sum_gen D
  rw [← hinj hP'Q]
  exact hPP'

/-- If the standard map is injective, it is an order isomorphism `V(x.blocks) ≃o [x, 1̂]`. -/
noncomputable def upIsoOfInjective {s : Multiset α} (x : MultisetPartition s)
    (hinj : Function.Injective (upMap x)) : MultisetPartition x.blocks ≃o Set.Ici x :=
  { Equiv.ofBijective (upMap x) ⟨hinj, upMap_surjective x⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨upMap_le_of_injective x hinj, fun h => (upMap x).monotone h⟩ }

/-! ### (I2) Theorem 1: free ⇔ injective ⇔ order isomorphic -/

/-- ANS-257 §1: the multiset `W` of blocks is *free* if there are no nonempty sub-multisets
`S, T ≤ W` without a common element, with equal sums, and with `S + T ≠ W`. -/
def Free (W : Multiset (Multiset α)) : Prop :=
  ∀ S T : Multiset (Multiset α), S ≤ W → T ≤ W → (∀ B ∈ S, B ∉ T) → S ≠ 0 → T ≠ 0 →
    S.sum = T.sum → S + T = W

theorem add_le_of_disjoint {β : Type*} {S T W : Multiset β} (hS : S ≤ W) (hT : T ≤ W)
    (hd : ∀ B ∈ S, B ∉ T) : S + T ≤ W := by
  classical
  rw [Multiset.le_iff_count] at hS hT ⊢
  intro B
  rw [Multiset.count_add]
  by_cases hB : B ∈ S
  · rw [Multiset.count_eq_zero.mpr (hd B hB), add_zero]
    exact hS B
  · rw [Multiset.count_eq_zero.mpr hB, zero_add]
    exact hT B

/-- `¬ free ⇒` the standard map is not injective. -/
theorem not_injective_of_not_free {s : Multiset α} (x : MultisetPartition s)
    (h : ¬ Free x.blocks) : ¬ Function.Injective (upMap x) := by
  classical
  intro hinj
  apply h
  intro S T hS hT hd hS0 hT0 hsum
  by_contra hne
  have hST := add_le_of_disjoint hS hT hd
  obtain ⟨R, hW⟩ := Multiset.le_iff_exists_add.mp hST
  have hR0 : R ≠ 0 := by
    intro h0
    apply hne
    rw [hW, h0, add_zero]
  let P1 : MultisetPartition x.blocks :=
    ⟨{S, T + R}, by rw [hW]; simp [add_assoc], by
      intro B hB
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact hS0
      · simp [hT0]⟩
  let P2 : MultisetPartition x.blocks :=
    ⟨{S + R, T}, by rw [hW]; simp only [Multiset.insert_eq_cons, Multiset.sum_cons,
        Multiset.sum_singleton]; abel, by
      intro B hB
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · simp [hS0]
      · exact hT0⟩
  have heq : upMap x P1 = upMap x P2 := by
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [upMap_blocks, upMap_blocks]
    show Multiset.map Multiset.sum {S, T + R} = Multiset.map Multiset.sum {S + R, T}
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_add, hsum]
    exact Multiset.cons_swap _ _ _
  have h12 := congrArg MultisetPartition.blocks (hinj heq)
  have hmem : S ∈ P2.blocks := by
    rw [← h12]
    simp [P1]
  simp only [P2, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h1
  · apply hR0
    have := congrArg Multiset.card h1
    simp only [Multiset.card_add] at this
    exact Multiset.card_eq_zero.mp (by omega)
  · obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hS0
    exact hd B hB (h1 ▸ hB)

theorem eq_of_map_eq_of_pairs {β γ : Type*} (f : β → γ) (P : Multiset β) :
    ∀ Q : Multiset β, (∀ a ∈ P, ∀ b ∈ Q, f a = f b → a = b) → P.map f = Q.map f → P = Q := by
  classical
  induction P using Multiset.induction_on with
  | empty =>
    intro Q _ h
    exact (Multiset.map_eq_zero.mp h.symm).symm
  | cons a P ih =>
    intro Q hp h
    have ha : f a ∈ Q.map f := by rw [← h]; simp
    obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp ha
    have hab : a = b := hp a (by simp) b hb hfb.symm
    subst hab
    rw [← Multiset.cons_erase hb] at h ⊢
    simp only [Multiset.map_cons, Multiset.cons_inj_right] at h
    rw [ih (Q.erase a) (fun a' ha' b' hb' => hp a' (by simp [ha']) b'
      (Multiset.mem_of_mem_erase hb')) h]

/-- The key step of theorem 1: in a free `W` of nonzero blocks, two different sub-multisets with
equal sums are complementary and have no common element. -/
theorem free_pair {W A B : Multiset (Multiset α)} (hW : Free W) (hW0 : ∀ D ∈ W, D ≠ 0)
    (hA : A ≤ W) (hB : B ≤ W) (hAB : A ≠ B) (hs : A.sum = B.sum) :
    W = A + B ∧ ∀ D ∈ A, D ∉ B := by
  classical
  set C := A ∩ B with hC
  have hCA : C ≤ A := Multiset.inter_le_left
  have hCB : C ≤ B := Multiset.inter_le_right
  obtain ⟨S, hAS⟩ := Multiset.le_iff_exists_add.mp hCA
  obtain ⟨T, hBT⟩ := Multiset.le_iff_exists_add.mp hCB
  -- `A = C + S`, `B = C + T`
  have hdisj : ∀ D ∈ S, D ∉ T := by
    intro D hDS hDT
    have h1 := Multiset.count_pos.mpr hDS
    have h2 := Multiset.count_pos.mpr hDT
    have e1 := congrArg (Multiset.count D) hAS
    have e2 := congrArg (Multiset.count D) hBT
    have e3 := Multiset.count_inter D A B
    rw [← hC] at e3
    rw [Multiset.count_add] at e1 e2
    omega
  have memW : ∀ {X : Multiset (Multiset α)} {D : Multiset α}, X ≤ W → D ∈ X → D ≠ 0 :=
    fun hX hD => hW0 _ (Multiset.mem_of_le hX hD)
  have hS0 : S ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hAS
    apply hAB
    have hsT : T.sum = 0 := by
      have := congrArg Multiset.sum hBT
      rw [Multiset.sum_add, ← hAS, ← hs] at this
      exact (add_eq_left.mp this.symm)
    have hT0 : T = 0 := eq_zero_of_sum_eq_zero
      (fun D hD => memW hB (by rw [hBT]; exact Multiset.mem_add.mpr (Or.inr hD))) hsT
    rw [hBT, hT0, add_zero, hAS]
  have hT0 : T ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hBT
    apply hAB
    have hsS : S.sum = 0 := by
      have := congrArg Multiset.sum hAS
      rw [Multiset.sum_add, ← hBT, hs] at this
      exact (add_eq_left.mp this.symm)
    have hS0' : S = 0 := eq_zero_of_sum_eq_zero
      (fun D hD => memW hA (by rw [hAS]; exact Multiset.mem_add.mpr (Or.inr hD))) hsS
    rw [hAS, hS0', add_zero, hBT]
  have hsST : S.sum = T.sum := by
    have := hs
    rw [hAS, hBT, Multiset.sum_add, Multiset.sum_add] at this
    exact add_left_cancel this
  have hSW : S ≤ W := le_trans (by rw [hAS]; exact Multiset.le_add_left _ _) hA
  have hTW : T ≤ W := le_trans (by rw [hBT]; exact Multiset.le_add_left _ _) hB
  have hfree := hW S T hSW hTW hdisj hS0 hT0 hsST
  have hCT : C ≤ T := by
    have h1 : C + S ≤ T + S := by rw [← hAS, add_comm T, hfree]; exact hA
    exact (add_le_add_iff_right S).mp h1
  have hCS : C ≤ S := by
    have h1 : C + T ≤ S + T := by rw [← hBT, hfree]; exact hB
    exact (add_le_add_iff_right T).mp h1
  have hC0 : C = 0 := by
    by_contra hne
    obtain ⟨D, hD⟩ := Multiset.exists_mem_of_ne_zero hne
    exact hdisj D (Multiset.mem_of_le hCS hD) (Multiset.mem_of_le hCT hD)
  rw [hC0, zero_add] at hAS hBT
  subst hAS hBT
  exact ⟨hfree.symm, hdisj⟩

/-- Free `⇒` the standard map is injective. -/
theorem upMap_injective_of_free {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks) :
    Function.Injective (upMap x) := by
  classical
  intro P Q hPQ
  have hmap : P.blocks.map Multiset.sum = Q.blocks.map Multiset.sum := by
    have := congrArg (fun z : Set.Ici x => z.1.blocks) hPQ
    simpa only [upMap_blocks] using this
  by_contra hne
  have hne' : P.blocks ≠ Q.blocks := fun h => hne (MultisetPartition.ext h)
  -- two different blocks with the same sum
  obtain ⟨A, hA, B, hB, hsAB, hAB⟩ : ∃ A ∈ P.blocks, ∃ B ∈ Q.blocks, A.sum = B.sum ∧ A ≠ B := by
    by_contra hcon
    push Not at hcon
    exact hne' (eq_of_map_eq_of_pairs Multiset.sum P.blocks Q.blocks hcon hmap)
  have hW0 : ∀ D ∈ x.blocks, D ≠ 0 := x.blocks_ne_zero
  have hAW : A ≤ x.blocks := le_of_mem_blocks P hA
  have hBW : B ≤ x.blocks := le_of_mem_blocks Q hB
  obtain ⟨hWAB, hdAB⟩ := free_pair hx hW0 hAW hBW hAB hsAB
  -- the rests
  set P' := P.blocks.erase A with hP'
  set Q' := Q.blocks.erase B with hQ'
  have ePA : P.blocks = A ::ₘ P' := (Multiset.cons_erase hA).symm
  have eQB : Q.blocks = B ::ₘ Q' := (Multiset.cons_erase hB).symm
  have hP'sum : P'.sum = B := by
    have h1 := P.sum_blocks
    rw [ePA, Multiset.sum_cons, hWAB] at h1
    exact add_left_cancel h1
  have hQ'sum : Q'.sum = A := by
    have h1 := Q.sum_blocks
    rw [eQB, Multiset.sum_cons, hWAB, add_comm A B] at h1
    exact add_left_cancel h1
  have hmap' : P'.map Multiset.sum = Q'.map Multiset.sum := by
    rw [ePA, eQB, Multiset.map_cons, Multiset.map_cons, hsAB] at hmap
    exact (Multiset.cons_inj_right _).mp hmap
  have hP'0 : ∀ D ∈ P', D ≠ 0 := fun D hD => P.blocks_ne_zero D (Multiset.mem_of_mem_erase hD)
  have hQ'0 : ∀ D ∈ Q', D ≠ 0 := fun D hD => Q.blocks_ne_zero D (Multiset.mem_of_mem_erase hD)
  have hB0 : B ≠ 0 := Q.blocks_ne_zero B hB
  have hA0 : A ≠ 0 := P.blocks_ne_zero A hA
  have hP'ne : P' ≠ 0 := by
    intro h0
    rw [h0, Multiset.sum_zero] at hP'sum
    exact hB0 hP'sum.symm
  obtain ⟨A', hA'⟩ := Multiset.exists_mem_of_ne_zero hP'ne
  have hA's : A'.sum ∈ Q'.map Multiset.sum := by
    rw [← hmap']
    exact Multiset.mem_map_of_mem _ hA'
  obtain ⟨B', hB', hsB'⟩ := Multiset.mem_map.mp hA's
  have hA'B : A' ≤ B := by rw [← hP'sum]; exact Multiset.le_sum_of_mem hA'
  have hB'A : B' ≤ A := by rw [← hQ'sum]; exact Multiset.le_sum_of_mem hB'
  have hdisj : ∀ D ∈ A', D ∉ B' := by
    intro D hD hD'
    exact hdAB D (Multiset.mem_of_le hB'A hD') (Multiset.mem_of_le hA'B hD)
  have hA'0 : A' ≠ 0 := hP'0 A' hA'
  have hB'0 : B' ≠ 0 := hQ'0 B' hB'
  have hW' := hx A' B' (le_trans hA'B (by rw [hWAB]; exact Multiset.le_add_left _ _))
    (le_trans hB'A (by rw [hWAB]; exact Multiset.le_add_right _ _)) hdisj hA'0 hB'0 hsB'.symm
  have hcard := congrArg Multiset.card hW'
  rw [hWAB, Multiset.card_add, Multiset.card_add] at hcard
  have c1 := Multiset.card_le_card hA'B
  have c2 := Multiset.card_le_card hB'A
  have eA' : A' = B := Multiset.eq_of_le_of_card_le hA'B (by omega)
  have eB' : B' = A := Multiset.eq_of_le_of_card_le hB'A (by omega)
  -- the rests are single blocks
  have hP'one : P' = {B} := by
    have e := (Multiset.cons_erase hA').symm
    rw [eA'] at e
    have hs := congrArg Multiset.sum e
    rw [Multiset.sum_cons, hP'sum] at hs
    have h0 : (P'.erase B).sum = 0 := (add_eq_left.mp hs.symm)
    have h00 := eq_zero_of_sum_eq_zero
      (fun D hD => hP'0 D (Multiset.mem_of_mem_erase hD)) h0
    rw [e, h00]
    rfl
  have hQ'one : Q' = {A} := by
    have e := (Multiset.cons_erase hB').symm
    rw [eB'] at e
    have hs := congrArg Multiset.sum e
    rw [Multiset.sum_cons, hQ'sum] at hs
    have h0 : (Q'.erase A).sum = 0 := (add_eq_left.mp hs.symm)
    have h00 := eq_zero_of_sum_eq_zero
      (fun D hD => hQ'0 D (Multiset.mem_of_mem_erase hD)) h0
    rw [e, h00]
    rfl
  apply hne'
  rw [ePA, eQB, hP'one, hQ'one]
  exact Multiset.cons_swap _ _ _

/-- (I2) Theorem 1 of ANS-257: for `x ∈ V_s`, the following are equivalent:
the blocks of `x` are free; the standard map `V(x.blocks) → [x, 1̂]` is injective;
`V(x.blocks)` and `[x, 1̂]` are (abstractly) order isomorphic. -/
theorem upper_interval_tfae {s : Multiset α} (x : MultisetPartition s) :
    List.TFAE [Free x.blocks, Function.Injective (upMap x),
      Nonempty (MultisetPartition x.blocks ≃o Set.Ici x)] := by
  tfae_have 1 → 2 := upMap_injective_of_free x
  tfae_have 2 → 1 := fun h => by
    by_contra hf
    exact not_injective_of_not_free x hf h
  tfae_have 2 → 3 := fun h => ⟨upIsoOfInjective x h⟩
  tfae_have 3 → 2 := fun ⟨e⟩ =>
    (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr (upMap_surjective x)
  tfae_finish

/-- (I2) For free blocks, `V(x.blocks) ≃o [x, 1̂]` by the standard map. -/
noncomputable def upIso {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks) :
    MultisetPartition x.blocks ≃o Set.Ici x :=
  upIsoOfInjective x (upMap_injective_of_free x hx)

theorem upIso_apply {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks)
    (P : MultisetPartition x.blocks) : (upIso x hx P).1.blocks = P.blocks.map Multiset.sum := rfl

/-! ### Consequences of theorem 1: sizes and general intervals -/

theorem card_lt_of_surjective_not_injective {β γ : Type*} [Finite β] (f : β → γ)
    (hs : Function.Surjective f) (hi : ¬ Function.Injective f) : Nat.card γ < Nat.card β := by
  have : Finite γ := Finite.of_surjective f hs
  rcases lt_or_eq_of_le (Nat.card_le_card_of_surjective f hs) with h | h
  · exact h
  · exfalso
    obtain ⟨e⟩ := Finite.card_eq.mp h.symm
    exact hi ((Finite.injective_iff_surjective_of_equiv e).mpr hs)

/-- `|[x, 1̂]| ≤ |V(x.blocks)|`, with equality exactly when the blocks of `x` are free. -/
theorem card_Ici_le {s : Multiset α} (x : MultisetPartition s) :
    Nat.card (Set.Ici x) ≤ Nat.card (MultisetPartition x.blocks) ∧
      (Nat.card (Set.Ici x) = Nat.card (MultisetPartition x.blocks) ↔ Free x.blocks) := by
  refine ⟨Nat.card_le_card_of_surjective _ (upMap_surjective x), ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hf
    have := card_lt_of_surjective_not_injective _ (upMap_surjective x)
      (not_injective_of_not_free x hf)
    omega
  · exact (Nat.card_congr (upIso x h).toEquiv).symm

/-- For free blocks every interval `[x, y]` is a lower interval of `V(x.blocks)`:
`[x, y] ≃o [0̂, P]` with `P` the preimage of `y` under the standard map. -/
noncomputable def iccIsoOfFree {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks)
    (y : MultisetPartition s) (hy : y ∈ Set.Ici x) :
    Set.Icc x y ≃o Set.Iic ((upIso x hx).symm ⟨y, hy⟩) where
  toFun r := ⟨(upIso x hx).symm ⟨r.1, r.2.1⟩, (upIso x hx).symm.monotone r.2.2⟩
  invFun q := ⟨(upIso x hx q.1).1, (upIso x hx q.1).2, by
    have h := (upIso x hx).monotone q.2
    rw [OrderIso.apply_symm_apply] at h
    exact h⟩
  left_inv r := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    exact (congrArg (upIso x hx).symm (Subtype.coe_eta _ _)).trans
      ((upIso x hx).symm_apply_apply q.1)
  map_rel_iff' := by
    intro r r'
    change (upIso x hx).symm ⟨r.1, r.2.1⟩ ≤ (upIso x hx).symm ⟨r'.1, r'.2.1⟩ ↔ r ≤ r'
    rw [OrderIso.le_iff_le]
    rfl

/-! ### (I3) Lower intervals of two-block elements -/

/-- The standard map `V_A × V_B → [0̂, x]` for `x = {A, B}`: `(P, Q) ↦ P ⊎ Q`. -/
def downFun {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) : MultisetPartition s where
  blocks := p.1.blocks + p.2.blocks
  sum_blocks := by
    rw [Multiset.sum_add, p.1.sum_blocks, p.2.sum_blocks, ← x.sum_blocks, hx]
    simp
  blocks_ne_zero := by
    intro D hD
    rcases Multiset.mem_add.mp hD with h | h
    · exact p.1.blocks_ne_zero D h
    · exact p.2.blocks_ne_zero D h

theorem downFun_le {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) : downFun x hx p ≤ x := by
  show PRefines (p.1.blocks + p.2.blocks) x.blocks
  refine ⟨{p.1.blocks, p.2.blocks}, by simp, ?_⟩
  rw [hx]
  simp [p.1.sum_blocks, p.2.sum_blocks]

/-- (I3) The standard map `V_A × V_B →o [0̂, x]`. -/
def downMap {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    MultisetPartition A × MultisetPartition B →o Set.Iic x where
  toFun p := ⟨downFun x hx p, downFun_le x hx p⟩
  monotone' := by
    rintro ⟨P, Q⟩ ⟨P', Q'⟩ ⟨h1, h2⟩
    obtain ⟨b1, hb1, hb1'⟩ := h1
    obtain ⟨b2, hb2, hb2'⟩ := h2
    show PRefines (P.blocks + Q.blocks) (P'.blocks + Q'.blocks)
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2], by rw [Multiset.map_add, hb1', hb2']⟩

theorem downMap_blocks {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) :
    (downMap x hx p).1.blocks = p.1.blocks + p.2.blocks := rfl

/-- (I3) The standard map onto a lower interval is surjective (no condition on `A, B`). -/
theorem downMap_surjective {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    Function.Surjective (downMap x hx) := by
  rintro ⟨z, hz⟩
  have hz' : PRefines z.blocks x.blocks := hz
  obtain ⟨b, hb, hb'⟩ := hz'
  rw [hx, Multiset.insert_eq_cons, ← Multiset.singleton_add] at hb'
  obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen Multiset.sum b {A} {B} hb'
  obtain ⟨P0, rfl, hP0⟩ := Multiset.map_eq_singleton.mp hu
  obtain ⟨Q0, rfl, hQ0⟩ := Multiset.map_eq_singleton.mp hv
  have hz0 : ∀ D ∈ P0 + Q0, D ≠ 0 := by
    intro D hD
    apply z.blocks_ne_zero
    rw [← hb]
    simpa using hD
  refine ⟨(⟨P0, hP0, fun D hD => hz0 D (Multiset.mem_add.mpr (Or.inl hD))⟩,
    ⟨Q0, hQ0, fun D hD => hz0 D (Multiset.mem_add.mpr (Or.inr hD))⟩), ?_⟩
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [downMap_blocks, ← hb]
  simp

/-- The counting lemma behind (I3): if `|A ∩ B| ≤ 1`, the blocks inside `A` are determined by the
union `P + Q` together with their total. -/
theorem split_unique [DecidableEq α] {A B : Multiset α} (hAB : (A ∩ B).card ≤ 1)
    {P Q U V : Multiset (Multiset α)} (hP : ∀ E ∈ P, E ≤ A) (hU : ∀ E ∈ U, E ≤ A)
    (hQ : ∀ E ∈ Q, E ≤ B) (hV : ∀ E ∈ V, E ≤ B) (hP0 : ∀ E ∈ P, E ≠ 0)
    (hU0 : ∀ E ∈ U, E ≠ 0) (h : U + V = P + Q) (hs : U.sum = P.sum) : U = P := by
  set E0 := A ∩ B with hE0
  have hcount : ∀ E, E ≠ E0 → U.count E = P.count E := by
    intro E hE
    have hc := congrArg (Multiset.count E) h
    simp only [Multiset.count_add] at hc
    by_cases hEA : E ≤ A
    · by_cases hEB : E ≤ B
      · have hle : E ≤ E0 := Multiset.le_inter hEA hEB
        by_cases hE00 : E = 0
        · rw [Multiset.count_eq_zero.mpr (fun hm => hU0 E hm hE00),
            Multiset.count_eq_zero.mpr (fun hm => hP0 E hm hE00)]
        · exfalso
          apply hE
          apply Multiset.eq_of_le_of_card_le hle
          have := Multiset.card_pos.mpr hE00
          omega
      · rw [Multiset.count_eq_zero.mpr (fun hm => hEB (hV E hm)),
          Multiset.count_eq_zero.mpr (fun hm => hEB (hQ E hm))] at hc
        omega
    · rw [Multiset.count_eq_zero.mpr (fun hm => hEA (hU E hm)),
        Multiset.count_eq_zero.mpr (fun hm => hEA (hP E hm))]
  have hF : U.filter (fun E => ¬ E = E0) = P.filter (fun E => ¬ E = E0) := by
    ext E
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hE : E = E0
    · simp [hE]
    · simp [hE, hcount E hE]
  have dU := Multiset.filter_add_not (fun E => E = E0) U
  have dP := Multiset.filter_add_not (fun E => E = E0) P
  rw [Multiset.filter_eq'] at dU dP
  have hk : U.count E0 = P.count E0 := by
    have hs' := hs
    rw [← dU, ← dP, Multiset.sum_add, Multiset.sum_add, hF] at hs'
    have hc := congrArg Multiset.card hs'
    simp only [Multiset.card_add, Multiset.sum_replicate, Multiset.card_nsmul] at hc
    by_cases hE00 : E0 = 0
    · rw [Multiset.count_eq_zero.mpr (fun hm => hU0 E0 hm hE00),
        Multiset.count_eq_zero.mpr (fun hm => hP0 E0 hm hE00)]
    · have hpos := Multiset.card_pos.mpr hE00
      have : U.count E0 * E0.card = P.count E0 * E0.card := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [← dU, ← dP, hk, hF]

/-- (I3) If `|A ∩ B| ≤ 1`, the standard map is injective. -/
theorem downMap_injective [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1) : Function.Injective (downMap x hx) := by
  rintro ⟨P, Q⟩ ⟨P', Q'⟩ h
  have h' : P.blocks + Q.blocks = P'.blocks + Q'.blocks := by
    have := congrArg (fun z : Set.Iic x => z.1.blocks) h
    simpa only [downMap_blocks] using this
  have e1 : P'.blocks = P.blocks :=
    split_unique hAB (fun E hE => le_of_mem_blocks P hE) (fun E hE => le_of_mem_blocks P' hE)
      (fun E hE => le_of_mem_blocks Q hE) (fun E hE => le_of_mem_blocks Q' hE)
      P.blocks_ne_zero P'.blocks_ne_zero h'.symm (by rw [P.sum_blocks, P'.sum_blocks])
  have e2 : Q'.blocks = Q.blocks := by
    rw [e1] at h'
    exact (add_left_cancel h').symm
  rw [Prod.mk.injEq]
  exact ⟨(MultisetPartition.ext e1).symm, (MultisetPartition.ext e2).symm⟩

/-- (I3) If `|A ∩ B| ≤ 1`, the standard map reflects the order. -/
theorem downMap_le_of_inter [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1)
    {p p' : MultisetPartition A × MultisetPartition B} (h : downMap x hx p ≤ downMap x hx p') :
    p ≤ p' := by
  obtain ⟨P, Q⟩ := p
  obtain ⟨P', Q'⟩ := p'
  have h' : PRefines (P.blocks + Q.blocks) (P'.blocks + Q'.blocks) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨c1, c2, rfl, h1, h2⟩ := map_split_gen Multiset.sum c P'.blocks Q'.blocks hc'
  have hUV : c1.sum + c2.sum = P.blocks + Q.blocks := by rw [← Multiset.sum_add, hc]
  have hU : ∀ E ∈ c1.sum, E ≤ A := by
    intro E hE
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
    have hG' : G.sum ∈ P'.blocks := by rw [← h1]; exact Multiset.mem_map_of_mem _ hG
    exact le_trans (Multiset.le_sum_of_mem hEG) (le_of_mem_blocks P' hG')
  have hV : ∀ E ∈ c2.sum, E ≤ B := by
    intro E hE
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
    have hG' : G.sum ∈ Q'.blocks := by rw [← h2]; exact Multiset.mem_map_of_mem _ hG
    exact le_trans (Multiset.le_sum_of_mem hEG) (le_of_mem_blocks Q' hG')
  have hU0 : ∀ E ∈ c1.sum, E ≠ 0 := by
    intro E hE
    have : E ∈ P.blocks + Q.blocks := by rw [← hUV]; exact Multiset.mem_add.mpr (Or.inl hE)
    rcases Multiset.mem_add.mp this with h | h
    · exact P.blocks_ne_zero E h
    · exact Q.blocks_ne_zero E h
  have hs : c1.sum.sum = P.blocks.sum := by
    rw [sum_sum_gen, h1, P'.sum_blocks, P.sum_blocks]
  have e1 : c1.sum = P.blocks :=
    split_unique hAB (fun E hE => le_of_mem_blocks P hE) hU
      (fun E hE => le_of_mem_blocks Q hE) hV P.blocks_ne_zero hU0 hUV hs
  have e2 : c2.sum = Q.blocks := by
    rw [e1] at hUV
    exact add_left_cancel hUV
  exact ⟨⟨c1, e1, h1⟩, ⟨c2, e2, h2⟩⟩

/-- (I3) If `|A ∩ B| ≤ 1`, then `V_A × V_B ≃o [0̂, x]` by the standard map. -/
noncomputable def downIso [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1) :
    MultisetPartition A × MultisetPartition B ≃o Set.Iic x :=
  { Equiv.ofBijective (downMap x hx) ⟨downMap_injective x hx hAB, downMap_surjective x hx⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨downMap_le_of_inter x hx hAB, fun h => (downMap x hx).monotone h⟩ }

/-- The partition of a multiset into singletons. -/
def singletons {β : Type*} (M : Multiset β) : Multiset (Multiset β) := M.map (fun a => {a})

theorem sum_singletons {β : Type*} (M : Multiset β) : (singletons M).sum = M :=
  Multiset.sum_map_singleton M

theorem singletons_ne_zero {β : Type*} (M : Multiset β) : ∀ E ∈ singletons M, E ≠ 0 := by
  intro E hE
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hE
  exact Multiset.singleton_ne_zero a

/-- (I3, converse) If `|A ∩ B| ≥ 2`, the standard map is not injective. -/
theorem downMap_not_injective [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : 2 ≤ (A ∩ B).card) : ¬ Function.Injective (downMap x hx) := by
  intro hinj
  have hpos : 0 < (Multiset.powersetCard 2 (A ∩ B)).card := by
    rw [Multiset.card_powersetCard]
    exact Nat.choose_pos hAB
  obtain ⟨C, hC⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨hCle, hC2⟩ := Multiset.mem_powersetCard.mp hC
  have hCA : C ≤ A := le_trans hCle Multiset.inter_le_left
  have hCB : C ≤ B := le_trans hCle Multiset.inter_le_right
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0] at hC2
    simp at hC2
  have hnz : ∀ M : Multiset α, ∀ E ∈ C ::ₘ singletons M, E ≠ 0 := by
    intro M E hE
    rcases Multiset.mem_cons.mp hE with rfl | h
    · exact hC0
    · exact singletons_ne_zero M E h
  let P1 : MultisetPartition A := ⟨C ::ₘ singletons (A - C), by
    rw [Multiset.sum_cons, sum_singletons, add_tsub_cancel_of_le hCA], hnz _⟩
  let Q1 : MultisetPartition B := ⟨singletons B, sum_singletons B, singletons_ne_zero B⟩
  let P2 : MultisetPartition A := ⟨singletons A, sum_singletons A, singletons_ne_zero A⟩
  let Q2 : MultisetPartition B := ⟨C ::ₘ singletons (B - C), by
    rw [Multiset.sum_cons, sum_singletons, add_tsub_cancel_of_le hCB], hnz _⟩
  have hsA : singletons A = singletons (A - C) + singletons C := by
    conv_lhs => rw [← tsub_add_cancel_of_le hCA]
    exact Multiset.map_add _ _ _
  have hsB : singletons B = singletons (B - C) + singletons C := by
    conv_lhs => rw [← tsub_add_cancel_of_le hCB]
    exact Multiset.map_add _ _ _
  have heq : downMap x hx (P1, Q1) = downMap x hx (P2, Q2) := by
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [downMap_blocks, downMap_blocks]
    show C ::ₘ singletons (A - C) + singletons B = singletons A + C ::ₘ singletons (B - C)
    rw [hsA, hsB, ← Multiset.singleton_add, ← Multiset.singleton_add]
    abel
  have h1 := congrArg (fun p => p.1.blocks) (hinj heq)
  simp only at h1
  have hmem : C ∈ singletons A := by
    show C ∈ P2.blocks
    rw [← h1]
    exact Multiset.mem_cons_self C _
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hmem
  simp at hC2

/-- (I3) The two-block case of the corollary of theorem 2: for `x = {A, B}`, the following are
equivalent: `|A ∩ B| ≤ 1`; the standard map `V_A × V_B → [0̂, x]` is injective;
`V_A × V_B` and `[0̂, x]` are (abstractly) order isomorphic. -/
theorem two_block_lower_interval_tfae [DecidableEq α] {s A B : Multiset α}
    (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    List.TFAE [(A ∩ B).card ≤ 1, Function.Injective (downMap x hx),
      Nonempty (MultisetPartition A × MultisetPartition B ≃o Set.Iic x)] := by
  tfae_have 1 → 2 := downMap_injective x hx
  tfae_have 2 → 1 := fun h => by
    by_contra hc
    exact downMap_not_injective x hx (by omega) h
  tfae_have 1 → 3 := fun h => ⟨downIso x hx h⟩
  tfae_have 3 → 2 := fun ⟨e⟩ =>
    (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr (downMap_surjective x hx)
  tfae_finish

/-! ### (I4) Proposition 3: an interval of `V_(2,2,1)` that is not a lower interval -/

/-- The bottom element `0̂` of `V_t`: all blocks are singletons. -/
def botP (t : Multiset α) : MultisetPartition t :=
  ⟨singletons t, sum_singletons t, singletons_ne_zero t⟩

theorem botP_le {t : Multiset α} (y : MultisetPartition t) : botP t ≤ y := by
  show PRefines (singletons t) y.blocks
  refine ⟨y.blocks.map (Multiset.map (fun a => ({a} : Multiset α))), ?_, ?_⟩
  · rw [psum_map_map, y.sum_blocks]
    rfl
  · rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id y.blocks]
    apply Multiset.map_congr rfl
    intro B _
    exact sum_singletons B

theorem card_blocks_le {t : Multiset α} (y : MultisetPartition t) : y.blocks.card ≤ t.card := by
  have := card_le_card_sum y.blocks_ne_zero
  rwa [y.sum_blocks] at this

theorem card_le_of_le {t : Multiset α} {y y' : MultisetPartition t} (h : y ≤ y') :
    y'.blocks.card ≤ y.blocks.card := by
  have h' : PRefines y.blocks y'.blocks := h
  exact (prefines_card y'.blocks_ne_zero h').1

theorem card_lt_of_lt {t : Multiset α} {y y' : MultisetPartition t} (h : y < y') :
    y'.blocks.card < y.blocks.card := by
  have h' : PRefines y.blocks y'.blocks := h.le
  obtain ⟨h1, h2⟩ := prefines_card y'.blocks_ne_zero h'
  by_contra hc
  exact h.ne (MultisetPartition.ext (h2 (by omega)))

theorem eq_botP_of_card {t : Multiset α} (y : MultisetPartition t) (h : y.blocks.card = t.card) :
    y = botP t := by
  have h' : PRefines (botP t).blocks y.blocks := botP_le y
  have hb : (botP t).blocks.card = t.card := Multiset.card_map _ _
  exact (MultisetPartition.ext ((prefines_card y.blocks_ne_zero h').2 (by omega))).symm

theorem card_sum_of_card_one {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B.card = 1) :
    P.sum.card = P.card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    have h1 := h B (by simp)
    have h2 := ih (fun C hC => h C (by simp [hC]))
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons, h1, h2]
    omega

theorem eq_singletons_of_card_one {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B.card = 1) :
    P = singletons P.sum := by
  induction P using Multiset.induction_on with
  | empty => rfl
  | cons B P ih =>
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (h B (by simp))
    have h2 := ih (fun C hC => h C (by simp [hC]))
    rw [Multiset.sum_cons, singletons, Multiset.map_add, Multiset.map_singleton,
      Multiset.singleton_add, ← singletons, ← h2]

theorem sum_card_pred {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B ≠ 0) :
    (P.map (fun D => D.card - 1)).sum + P.card = P.sum.card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    have h1 := Multiset.card_pos.mpr (h B (by simp))
    have h2 := ih (fun C hC => h C (by simp [hC]))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.card_add]
    omega

/-- A non-bottom element has a block of size at least two. -/
theorem exists_big_block {t : Multiset α} (y : MultisetPartition t) (hy : y ≠ botP t) :
    ∃ D ∈ y.blocks, 2 ≤ D.card := by
  by_contra hcon
  push Not at hcon
  apply hy
  apply eq_botP_of_card
  have h1 : ∀ B ∈ y.blocks, B.card = 1 := by
    intro B hB
    have := hcon B hB
    have := Multiset.card_pos.mpr (y.blocks_ne_zero B hB)
    omega
  rw [← card_sum_of_card_one h1, y.sum_blocks]

/-- Splitting one element off a block: every non-bottom `y` covers some `y'` with one more block. -/
theorem exists_split {t : Multiset α} (y : MultisetPartition t) (hy : y ≠ botP t) :
    ∃ y' : MultisetPartition t, y' < y ∧ y'.blocks.card = y.blocks.card + 1 := by
  classical
  obtain ⟨D, hD, hD2⟩ := exists_big_block y hy
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < D.card)
  have hDD : D = d ::ₘ D.erase d := (Multiset.cons_erase hd).symm
  have hD'0 : D.erase d ≠ 0 := by
    intro h0
    have := congrArg Multiset.card hDD
    rw [h0] at this
    simp at this
    omega
  have hyR : y.blocks = D ::ₘ y.blocks.erase D := (Multiset.cons_erase hD).symm
  let y' : MultisetPartition t :=
    ⟨{d} ::ₘ D.erase d ::ₘ y.blocks.erase D, by
      have key : ({d} ::ₘ D.erase d ::ₘ y.blocks.erase D).sum = (D ::ₘ y.blocks.erase D).sum := by
        simp only [Multiset.sum_cons]
        rw [← add_assoc, Multiset.singleton_add, ← hDD]
      rw [key, ← hyR]
      exact y.sum_blocks, by
      intro B hB
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact Multiset.singleton_ne_zero d
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact hD'0
      · exact y.blocks_ne_zero B (Multiset.mem_of_mem_erase hB)⟩
  have hcard : y'.blocks.card = y.blocks.card + 1 := by
    show ({d} ::ₘ D.erase d ::ₘ y.blocks.erase D).card = y.blocks.card + 1
    conv_rhs => rw [hyR]
    simp
  have hle : y' ≤ y := by
    show PRefines ({d} ::ₘ D.erase d ::ₘ y.blocks.erase D) y.blocks
    refine ⟨{{d}, D.erase d} ::ₘ (y.blocks.erase D).map (fun B => {B}), ?_, ?_⟩
    · rw [Multiset.sum_cons, Multiset.sum_map_singleton]
      simp
    · rw [Multiset.map_cons, Multiset.map_map]
      have e1 : Multiset.map (Multiset.sum ∘ fun B : Multiset α => ({B} : Multiset (Multiset α)))
          (y.blocks.erase D) = y.blocks.erase D := by
        conv_rhs => rw [← Multiset.map_id (y.blocks.erase D)]
        exact Multiset.map_congr rfl (fun B _ => by simp)
      have e2 : ({{d}, D.erase d} : Multiset (Multiset α)).sum = D := by
        rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
          Multiset.singleton_add, ← hDD]
      rw [e1, e2, ← hyR]
  refine ⟨y', lt_of_le_of_ne hle ?_, hcard⟩
  intro h
  rw [h] at hcard
  omega

/-- An element with one block fewer than `0̂` has one block of size two and singletons. -/
theorem atom_form [DecidableEq α] {t : Multiset α} (w : MultisetPartition t) (hw : w.blocks.card + 1 = t.card) :
    ∃ E, E.card = 2 ∧ w.blocks = E ::ₘ singletons (t - E) := by
  have hne : w ≠ botP t := by
    intro h
    have : (botP t).blocks.card = t.card := Multiset.card_map _ _
    rw [h] at hw
    omega
  obtain ⟨D, hD, hD2⟩ := exists_big_block w hne
  set R := w.blocks.erase D with hR
  have hwR : w.blocks = D ::ₘ R := (Multiset.cons_erase hD).symm
  have hR0 : ∀ B ∈ R, B ≠ 0 := fun B hB => w.blocks_ne_zero B (Multiset.mem_of_mem_erase hB)
  have ht : t = D + R.sum := by rw [← w.sum_blocks, hwR, Multiset.sum_cons]
  have hcR := card_le_card_sum hR0
  have hct := congrArg Multiset.card ht
  rw [Multiset.card_add] at hct
  rw [hwR, Multiset.card_cons] at hw
  have hD2' : D.card = 2 := by omega
  have hone : ∀ B ∈ R, B.card = 1 := by
    intro B hB
    by_contra hc
    have hB1 := Multiset.card_pos.mpr (hR0 B hB)
    have eR : R = B ::ₘ R.erase B := (Multiset.cons_erase hB).symm
    have h3 := card_le_card_sum (fun C hC => hR0 C (Multiset.mem_of_mem_erase hC) :
      ∀ C ∈ R.erase B, C ≠ 0)
    have h4 := congrArg (fun X : Multiset (Multiset α) => X.sum.card) eR
    have h5 := congrArg Multiset.card eR
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons] at h4 h5
    omega
  refine ⟨D, hD2', ?_⟩
  have e : t - D = R.sum := by
    rw [ht]
    exact add_tsub_cancel_left D R.sum
  rw [hwR, e]
  congr 1
  exact eq_singletons_of_card_one hone

/-- The obstruction: a lower interval `[0̂, z]` without chains of length 3 has at most 3 elements
strictly between `0̂` and `z`. -/
theorem lower_interval_obstruction {t : Multiset α} (z : MultisetPartition t)
    (hchain : ∀ a b c d : MultisetPartition t, a < b → b < c → c < d → d ≤ z → False)
    (w : Fin 4 → MultisetPartition t) (hw : Function.Injective w)
    (hlo : ∀ i, botP t < w i) (hhi : ∀ i, w i < z) : False := by
  classical
  have hbot : (botP t).blocks.card = t.card := Multiset.card_map _ _
  have hz : z ≠ botP t := fun h => (lt_irrefl _ (lt_trans (hlo 0) (h ▸ hhi 0)))
  have hr : t.card ≤ z.blocks.card + 2 := by
    by_contra hc
    obtain ⟨z1, hz1, hc1⟩ := exists_split z hz
    have hz1b : z1 ≠ botP t := by
      intro h; rw [h] at hc1; omega
    obtain ⟨z2, hz2, hc2⟩ := exists_split z1 hz1b
    have hz2b : botP t < z2 := by
      refine lt_of_le_of_ne (botP_le z2) ?_
      intro h; rw [← h] at hc2; omega
    exact hchain _ _ _ _ hz2b hz2 hz1 le_rfl
  have hwc : ∀ i, (w i).blocks.card + 1 = t.card := by
    intro i
    have h1 := card_lt_of_lt (hlo i)
    have h2 := card_lt_of_lt (hhi i)
    omega
  have hzc : z.blocks.card + 2 = t.card := by
    have h1 := card_lt_of_lt (hlo 0)
    have h2 := card_lt_of_lt (hhi 0)
    omega
  choose E hE2 hEw using fun i => atom_form (w i) (hwc i)
  have hEinj : Function.Injective E := by
    intro i j h
    apply hw
    apply MultisetPartition.ext
    rw [hEw i, hEw j, h]
  let M : Multiset (Multiset α) := z.blocks.bind (fun D => D.powersetCard 2)
  have hEM : ∀ i, E i ∈ M := by
    intro i
    have h' : PRefines (w i).blocks z.blocks := (hhi i).le
    obtain ⟨c, hc, hc'⟩ := h'
    have hmem : E i ∈ c.sum := by rw [hc, hEw i]; exact Multiset.mem_cons_self _ _
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hmem
    have hGz : G.sum ∈ z.blocks := by rw [← hc']; exact Multiset.mem_map_of_mem _ hG
    exact Multiset.mem_bind.mpr ⟨G.sum, hGz,
      Multiset.mem_powersetCard.mpr ⟨Multiset.le_sum_of_mem hEG, hE2 i⟩⟩
  have hsum := sum_card_pred z.blocks_ne_zero
  rw [z.sum_blocks] at hsum
  have hsum2 : (z.blocks.map (fun D => D.card - 1)).sum = 2 := by omega
  have hM : 2 * M.card ≤ 6 := by
    have hcM : M.card = (z.blocks.map (fun D => D.card.choose 2)).sum := by
      show (z.blocks.bind (fun D => D.powersetCard 2)).card = _
      rw [Multiset.card_bind]
      congr 1
      apply Multiset.map_congr rfl
      intro D _
      simp [Multiset.card_powersetCard]
    rw [hcM, ← Multiset.sum_map_mul_left]
    calc (z.blocks.map (fun D => 2 * D.card.choose 2)).sum
        ≤ (z.blocks.map (fun D => 3 * (D.card - 1))).sum := by
          apply Multiset.sum_map_le_sum_map
          intro D hD
          have hle : D.card - 1 ≤ 2 := by
            rw [← hsum2]
            exact Multiset.le_sum_of_mem
              (Multiset.mem_map_of_mem (fun D : Multiset α => D.card - 1) hD)
          have h3 : D.card ≤ 3 := by omega
          generalize D.card = n at h3 ⊢
          interval_cases n <;> decide
      _ = 6 := by rw [Multiset.sum_map_mul_left, hsum2]; norm_num
  have h4 : (Finset.univ.image E).card = 4 := by
    rw [Finset.card_image_of_injective _ hEinj]
    rfl
  have h5 : (Finset.univ.image E).card ≤ M.toFinset.card := by
    apply Finset.card_le_card
    intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    exact Multiset.mem_toFinset.mpr (hEM i)
  have h6 := Multiset.toFinset_card_le M
  omega

/-! ### (I3, general) Lower intervals of elements with any number of blocks -/

theorem sum_fsum {M : Type*} [AddCommMonoid M] {k : ℕ} (G : Fin k → Multiset M) :
    (∑ i, G i).sum = ∑ i, (G i).sum :=
  map_sum Multiset.sumAddMonoidHom G Finset.univ

theorem map_fsum {β γ : Type*} (f : β → γ) {k : ℕ} (G : Fin k → Multiset β) :
    (∑ i, G i).map f = ∑ i, (G i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) G Finset.univ

/-- Splitting a multiset along a decomposition of its image as a sum of a family. -/
theorem exists_family {β γ : Type*} (f : β → γ) :
    ∀ {k : ℕ} (g : Multiset β) (Q : Fin k → Multiset γ), g.map f = ∑ i, Q i →
      ∃ G : Fin k → Multiset β, g = ∑ i, G i ∧ ∀ i, (G i).map f = Q i := by
  intro k
  induction k with
  | zero =>
    intro g Q h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Multiset.map_eq_zero] at h
    exact ⟨fun i => i.elim0, by simp [h], fun i => i.elim0⟩
  | succ k ih =>
    intro g Q h
    rw [Fin.sum_univ_succ] at h
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen f g (Q 0) _ h
    obtain ⟨G', hG', hG'Q⟩ := ih v (fun i => Q i.succ) hv
    refine ⟨Fin.cons u G', ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero, hG']
      simp only [Fin.cons_succ]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hu
      · simpa using hG'Q j

/-- If two multisets of blocks have the same blocks of size `≠ 1` and the same union, they are
equal (the singleton blocks are determined by the union). -/
theorem eq_of_big_eq_of_sum_eq [DecidableEq α] {U P : Multiset (Multiset α)}
    (h : ∀ E : Multiset α, E.card ≠ 1 → U.count E = P.count E) (hs : U.sum = P.sum) : U = P := by
  have hF : U.filter (fun E => ¬ E.card = 1) = P.filter (fun E => ¬ E.card = 1) := by
    ext E
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hE : E.card = 1
    · simp [hE]
    · simp [hE, h E hE]
  have dU := Multiset.filter_add_not (fun E => E.card = 1) U
  have dP := Multiset.filter_add_not (fun E => E.card = 1) P
  have h1U : ∀ B ∈ U.filter (fun E => E.card = 1), B.card = 1 :=
    fun B hB => (Multiset.mem_filter.mp hB).2
  have h1P : ∀ B ∈ P.filter (fun E => E.card = 1), B.card = 1 :=
    fun B hB => (Multiset.mem_filter.mp hB).2
  have hs1 : (U.filter (fun E => E.card = 1)).sum = (P.filter (fun E => E.card = 1)).sum := by
    have hs' := hs
    rw [← dU, ← dP, Multiset.sum_add, Multiset.sum_add, hF] at hs'
    exact add_right_cancel hs'
  have e1 : U.filter (fun E => E.card = 1) = P.filter (fun E => E.card = 1) := by
    rw [eq_singletons_of_card_one h1U, eq_singletons_of_card_one h1P, hs1]
  rw [← dU, ← dP, e1, hF]

/-- The counting lemma behind (I3, general): if the blocks `B i` pairwise share at most one
colour, a family of partitions `U i` of the `B i` is determined by the union of the family. -/
theorem family_unique [DecidableEq α] {k : ℕ} {B : Fin k → Multiset α}
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) {U P : Fin k → Multiset (Multiset α)}
    (hU : ∀ i, ∀ E ∈ U i, E ≤ B i) (hP : ∀ i, ∀ E ∈ P i, E ≤ B i)
    (hU0 : ∀ i, ∀ E ∈ U i, E ≠ 0) (hP0 : ∀ i, ∀ E ∈ P i, E ≠ 0)
    (h : ∑ i, U i = ∑ i, P i) (hs : ∀ i, (U i).sum = (P i).sum) : ∀ i, U i = P i := by
  intro i
  apply eq_of_big_eq_of_sum_eq _ (hs i)
  intro E hE
  have hc := congrArg (Multiset.count E) h
  rw [Multiset.count_sum', Multiset.count_sum'] at hc
  by_cases hE0 : E = 0
  · rw [Multiset.count_eq_zero.mpr (fun hm => hU0 i E hm hE0),
      Multiset.count_eq_zero.mpr (fun hm => hP0 i E hm hE0)]
  have hE2 : 2 ≤ E.card := by
    have := Multiset.card_pos.mpr hE0
    omega
  by_cases hEi : E ≤ B i
  · have hj : ∀ j, j ≠ i → ¬ E ≤ B j := by
      intro j hji hEj
      have h1 := Multiset.card_le_card (Multiset.le_inter hEi hEj)
      have h2 := hB i j (Ne.symm hji)
      omega
    rw [Finset.sum_eq_single i (fun j _ hji => Multiset.count_eq_zero.mpr
        (fun hm => hj j hji (hU j E hm))) (by simp),
      Finset.sum_eq_single i (fun j _ hji => Multiset.count_eq_zero.mpr
        (fun hm => hj j hji (hP j E hm))) (by simp)] at hc
    exact hc
  · rw [Multiset.count_eq_zero.mpr (fun hm => hEi (hU i E hm)),
      Multiset.count_eq_zero.mpr (fun hm => hEi (hP i E hm))]

/-- The standard map `∏ V_{B i} → [0̂, x]` for `x = {B 0, …, B (k-1)}`: `p ↦ ⊎ p i`. -/
def downFunN {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    MultisetPartition s where
  blocks := ∑ i, (p i).blocks
  sum_blocks := by
    rw [sum_fsum, ← x.sum_blocks, hx, sum_fsum]
    simp [MultisetPartition.sum_blocks]
  blocks_ne_zero := by
    intro D hD
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hD
    exact (p i).blocks_ne_zero D hi

theorem downFunN_le {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    downFunN x B hx p ≤ x := by
  show PRefines (∑ i, (p i).blocks) x.blocks
  refine ⟨∑ i, {(p i).blocks}, ?_, ?_⟩
  · rw [sum_fsum]
    simp
  · rw [map_fsum, hx]
    simp [MultisetPartition.sum_blocks]

/-- (I3, general) The standard map `∏ V_{B i} →o [0̂, x]`. -/
def downMapN {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) :
    ((i : Fin k) → MultisetPartition (B i)) →o Set.Iic x where
  toFun p := ⟨downFunN x B hx p, downFunN_le x B hx p⟩
  monotone' := by
    intro p q hpq
    have h' : ∀ i, PRefines (p i).blocks (q i).blocks := fun i => hpq i
    choose b hb hb' using h'
    show PRefines (∑ i, (p i).blocks) (∑ i, (q i).blocks)
    refine ⟨∑ i, b i, ?_, ?_⟩
    · rw [sum_fsum]
      exact Finset.sum_congr rfl (fun i _ => hb i)
    · rw [map_fsum]
      exact Finset.sum_congr rfl (fun i _ => hb' i)

theorem downMapN_blocks {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    (downMapN x B hx p).1.blocks = ∑ i, (p i).blocks := rfl

/-- (I3, general) The standard map onto a lower interval is surjective. -/
theorem downMapN_surjective {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) :
    Function.Surjective (downMapN x B hx) := by
  rintro ⟨z, hz⟩
  have hz' : PRefines z.blocks x.blocks := hz
  obtain ⟨b, hb, hb'⟩ := hz'
  rw [hx] at hb'
  obtain ⟨G, hG, hGB⟩ := exists_family Multiset.sum b (fun i => {B i}) hb'
  have hG1 : ∀ i, ∃ D, G i = {D} ∧ D.sum = B i := fun i => Multiset.map_eq_singleton.mp (hGB i)
  choose D hD hDB using hG1
  have hzD : z.blocks = ∑ i, D i := by
    rw [← hb, hG, sum_fsum]
    simp [hD]
  have hD0 : ∀ i, ∀ E ∈ D i, E ≠ 0 := by
    intro i E hE
    apply z.blocks_ne_zero
    rw [hzD]
    exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hE⟩
  refine ⟨fun i => ⟨D i, hDB i, hD0 i⟩, ?_⟩
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [downMapN_blocks, hzD]

/-- (I3, general) If the blocks pairwise share at most one colour, the standard map is
injective. -/
theorem downMapN_injective [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) : Function.Injective (downMapN x B hx) := by
  intro p q h
  have h' : ∑ i, (p i).blocks = ∑ i, (q i).blocks := by
    have := congrArg (fun z : Set.Iic x => z.1.blocks) h
    simpa only [downMapN_blocks] using this
  funext i
  apply MultisetPartition.ext
  exact family_unique hB (fun i E hE => le_of_mem_blocks (p i) hE)
    (fun i E hE => le_of_mem_blocks (q i) hE) (fun i => (p i).blocks_ne_zero)
    (fun i => (q i).blocks_ne_zero) h' (fun i => by rw [(p i).sum_blocks, (q i).sum_blocks]) i

/-- (I3, general) If the blocks pairwise share at most one colour, the standard map reflects the
order. -/
theorem downMapN_le_of_inter [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) {p q : (i : Fin k) → MultisetPartition (B i)}
    (h : downMapN x B hx p ≤ downMapN x B hx q) : p ≤ q := by
  have h' : PRefines (∑ i, (p i).blocks) (∑ i, (q i).blocks) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨G, hG, hGq⟩ := exists_family Multiset.sum c (fun i => (q i).blocks) hc'
  have hUsum : ∑ i, (G i).sum = ∑ i, (p i).blocks := by rw [← sum_fsum, ← hG, hc]
  have hU : ∀ i, ∀ E ∈ (G i).sum, E ≤ B i := by
    intro i E hE
    obtain ⟨H, hH, hEH⟩ := Multiset.mem_join.mp hE
    have hH' : H.sum ∈ (q i).blocks := by rw [← hGq i]; exact Multiset.mem_map_of_mem _ hH
    exact le_trans (Multiset.le_sum_of_mem hEH) (le_of_mem_blocks (q i) hH')
  have hU0 : ∀ i, ∀ E ∈ (G i).sum, E ≠ 0 := by
    intro i E hE
    have : E ∈ ∑ j, (p j).blocks := by
      rw [← hUsum]
      exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hE⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp this
    exact (p j).blocks_ne_zero E hj
  have hs : ∀ i, (G i).sum.sum = (p i).blocks.sum := by
    intro i
    rw [sum_sum_gen, hGq i, (q i).sum_blocks, (p i).sum_blocks]
  have e := family_unique hB hU (fun i E hE => le_of_mem_blocks (p i) hE) hU0
    (fun i => (p i).blocks_ne_zero) hUsum hs
  intro i
  exact ⟨G i, e i, hGq i⟩

/-- (I3, general) If the blocks pairwise share at most one colour, `∏ V_{B i} ≃o [0̂, x]`. -/
noncomputable def downIsoN [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ((i : Fin k) → MultisetPartition (B i)) ≃o Set.Iic x :=
  { Equiv.ofBijective (downMapN x B hx)
      ⟨downMapN_injective x B hx hB, downMapN_surjective x B hx⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨downMapN_le_of_inter x B hx hB, fun h => (downMapN x B hx).monotone h⟩ }

theorem fsum_update_add {M : Type*} [AddCommMonoid M] {k : ℕ} (g : Fin k → M) (i : Fin k)
    (X : M) : (∑ l, Function.update g i X l) + g i = (∑ l, g l) + X := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  abel

/-- (I3, general, converse) If two different blocks share at least two colours, the standard map
is not injective. -/
theorem downMapN_not_injective [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) {i j : Fin k} (hij : i ≠ j)
    (hB : 2 ≤ (B i ∩ B j).card) : ¬ Function.Injective (downMapN x B hx) := by
  intro hinj
  have hpos : 0 < (Multiset.powersetCard 2 (B i ∩ B j)).card := by
    rw [Multiset.card_powersetCard]
    exact Nat.choose_pos hB
  obtain ⟨C, hC⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨hCle, hC2⟩ := Multiset.mem_powersetCard.mp hC
  have hCi : C ≤ B i := le_trans hCle Multiset.inter_le_left
  have hCj : C ≤ B j := le_trans hCle Multiset.inter_le_right
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0] at hC2
    simp at hC2
  have hnz : ∀ M : Multiset α, ∀ E ∈ C ::ₘ singletons M, E ≠ 0 := by
    intro M E hE
    rcases Multiset.mem_cons.mp hE with rfl | h
    · exact hC0
    · exact singletons_ne_zero M E h
  let Xi : MultisetPartition (B i) := ⟨C ::ₘ singletons (B i - C), by
    rw [Multiset.sum_cons, sum_singletons, add_tsub_cancel_of_le hCi], hnz _⟩
  let Xj : MultisetPartition (B j) := ⟨C ::ₘ singletons (B j - C), by
    rw [Multiset.sum_cons, sum_singletons, add_tsub_cancel_of_le hCj], hnz _⟩
  let p1 := Function.update (fun l => botP (B l)) i Xi
  let p2 := Function.update (fun l => botP (B l)) j Xj
  have hsing : ∀ l (h : C ≤ B l), singletons (B l) = singletons (B l - C) + singletons C := by
    intro l h
    conv_lhs => rw [← tsub_add_cancel_of_le h]
    exact Multiset.map_add _ _ _
  have key : ∀ l (h : C ≤ B l) (X : MultisetPartition (B l)),
      X.blocks = C ::ₘ singletons (B l - C) →
      ∑ m, (Function.update (fun l => botP (B l)) l X m).blocks + singletons C =
        ∑ m, (botP (B m)).blocks + {C} := by
    intro l h X hX
    have e1 : ∀ m, (Function.update (fun l => botP (B l)) l X m).blocks =
        Function.update (fun m => (botP (B m)).blocks) l X.blocks m := by
      intro m
      by_cases hm : m = l
      · subst hm
        simp
      · simp [Function.update_of_ne hm]
    simp only [e1]
    have e2 := fsum_update_add (fun m => (botP (B m)).blocks) l X.blocks
    have e3 : (botP (B l)).blocks = singletons (B l - C) + singletons C := hsing l h
    simp only [e3] at e2
    apply add_right_cancel (b := singletons (B l - C))
    calc ∑ m, Function.update (fun m => (botP (B m)).blocks) l X.blocks m + singletons C +
          singletons (B l - C)
        = ∑ m, Function.update (fun m => (botP (B m)).blocks) l X.blocks m +
          (singletons (B l - C) + singletons C) := by abel
      _ = ∑ m, (botP (B m)).blocks + X.blocks := e2
      _ = ∑ m, (botP (B m)).blocks + {C} + singletons (B l - C) := by
          rw [hX, ← Multiset.singleton_add]
          abel
  have h12 : downMapN x B hx p1 = downMapN x B hx p2 := by
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [downMapN_blocks, downMapN_blocks]
    apply add_right_cancel (b := singletons C)
    rw [key i hCi Xi rfl, key j hCj Xj rfl]
  have h := congrFun (hinj h12) i
  have hmem : C ∈ (p2 i).blocks := by
    rw [← h]
    show C ∈ (Function.update (fun l => botP (B l)) i Xi i).blocks
    rw [Function.update_self]
    exact Multiset.mem_cons_self C _
  have hp2 : p2 i = botP (B i) := Function.update_of_ne hij _ _
  rw [hp2] at hmem
  have hmem' : C ∈ singletons (B i) := hmem
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hmem'
  simp at hC2

/-- (I3, general) The corollary of theorem 2: for `x = {B 0, …, B (k-1)}`, the following are
equivalent: any two different blocks share at most one colour (`|B i ∩ B j| ≤ 1`); the standard
map `∏ V_{B i} → [0̂, x]` is injective; `∏ V_{B i}` and `[0̂, x]` are order isomorphic. -/
theorem lower_interval_tfae [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) :
    List.TFAE [∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1, Function.Injective (downMapN x B hx),
      Nonempty (((i : Fin k) → MultisetPartition (B i)) ≃o Set.Iic x)] := by
  tfae_have 1 → 2 := downMapN_injective x B hx
  tfae_have 2 → 1 := fun h i j hij => by
    by_contra hc
    exact downMapN_not_injective x B hx hij (by omega) h
  tfae_have 1 → 3 := fun h => ⟨downIsoN x B hx h⟩
  tfae_have 3 → 2 := fun ⟨e⟩ =>
    (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr (downMapN_surjective x B hx)
  tfae_finish

/-! ### (I3, splitting) Theorem 2 of ANS-257 in the form of one splitting step

If the blocks of `x` are split into two groups `xX, xY` such that a block of the first group and a
block of the second share at most one colour, then `[0̂, x] ≃o [0̂, xX] × [0̂, xY]`. Applied
repeatedly along the connected components of the graph "share ≥ 2 colours" this is the component
decomposition of theorem 2 (the iteration over components is not formalized). -/

theorem split_unique_pred [DecidableEq α] (PX PY : Multiset α → Prop)
    (hXY : ∀ E : Multiset α, 2 ≤ E.card → PX E → PY E → False)
    {U V P Q : Multiset (Multiset α)} (hU : ∀ E ∈ U, PX E) (hP : ∀ E ∈ P, PX E)
    (hV : ∀ E ∈ V, PY E) (hQ : ∀ E ∈ Q, PY E) (hU0 : ∀ E ∈ U, E ≠ 0) (hP0 : ∀ E ∈ P, E ≠ 0)
    (h : U + V = P + Q) (hs : U.sum = P.sum) : U = P := by
  apply eq_of_big_eq_of_sum_eq _ hs
  intro E hE
  by_cases hE0 : E = 0
  · rw [Multiset.count_eq_zero.mpr (fun hm => hU0 E hm hE0),
      Multiset.count_eq_zero.mpr (fun hm => hP0 E hm hE0)]
  have hE2 : 2 ≤ E.card := by
    have := Multiset.card_pos.mpr hE0
    omega
  have hc := congrArg (Multiset.count E) h
  simp only [Multiset.count_add] at hc
  by_cases hX : PX E
  · rw [Multiset.count_eq_zero.mpr (fun hm => hXY E hE2 hX (hV E hm)),
      Multiset.count_eq_zero.mpr (fun hm => hXY E hE2 hX (hQ E hm))] at hc
    omega
  · rw [Multiset.count_eq_zero.mpr (fun hm => hX (hU E hm)),
      Multiset.count_eq_zero.mpr (fun hm => hX (hP E hm))]

theorem under_of_le {t : Multiset α} {u y : MultisetPartition t} (h : u ≤ y) :
    ∀ E ∈ u.blocks, ∃ A ∈ y.blocks, E ≤ A := by
  intro E hE
  have h' : PRefines u.blocks y.blocks := h
  obtain ⟨c, hc, hc'⟩ := h'
  rw [← hc] at hE
  obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
  exact ⟨G.sum, by rw [← hc']; exact Multiset.mem_map_of_mem _ hG, Multiset.le_sum_of_mem hEG⟩

/-- The map `[0̂, xX] × [0̂, xY] → [0̂, x]`, `(u, v) ↦ u ⊎ v`. -/
def splitFun {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks)
    (p : Set.Iic xX × Set.Iic xY) : MultisetPartition s where
  blocks := p.1.1.blocks + p.2.1.blocks
  sum_blocks := by
    rw [Multiset.sum_add, p.1.1.sum_blocks, p.2.1.sum_blocks, ← xX.sum_blocks, ← xY.sum_blocks,
      ← Multiset.sum_add, ← hxy, x.sum_blocks]
  blocks_ne_zero := by
    intro D hD
    rcases Multiset.mem_add.mp hD with h | h
    · exact p.1.1.blocks_ne_zero D h
    · exact p.2.1.blocks_ne_zero D h

/-- (I3, splitting) The map `[0̂, xX] × [0̂, xY] →o [0̂, x]`. -/
def splitMap {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks) :
    Set.Iic xX × Set.Iic xY →o Set.Iic x where
  toFun p := ⟨splitFun x xX xY hxy p, by
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
    have hu' : PRefines u.blocks xX.blocks := hu
    have hv' : PRefines v.blocks xY.blocks := hv
    obtain ⟨b1, hb1, hb1'⟩ := hu'
    obtain ⟨b2, hb2, hb2'⟩ := hv'
    show PRefines (u.blocks + v.blocks) x.blocks
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2],
      by rw [Multiset.map_add, hb1', hb2', hxy]⟩⟩
  monotone' := by
    rintro ⟨⟨u, _⟩, ⟨v, _⟩⟩ ⟨⟨u', _⟩, ⟨v', _⟩⟩ ⟨h1, h2⟩
    have h1' : PRefines u.blocks u'.blocks := h1
    have h2' : PRefines v.blocks v'.blocks := h2
    obtain ⟨b1, hb1, hb1'⟩ := h1'
    obtain ⟨b2, hb2, hb2'⟩ := h2'
    show PRefines (u.blocks + v.blocks) (u'.blocks + v'.blocks)
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2], by rw [Multiset.map_add, hb1', hb2']⟩

theorem splitMap_blocks {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks)
    (p : Set.Iic xX × Set.Iic xY) :
    (splitMap x xX xY hxy p).1.blocks = p.1.1.blocks + p.2.1.blocks := rfl

theorem splitMap_surjective {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks) : Function.Surjective (splitMap x xX xY hxy) := by
  rintro ⟨z, hz⟩
  have hz' : PRefines z.blocks x.blocks := hz
  obtain ⟨b, hb, hb'⟩ := hz'
  rw [hxy] at hb'
  obtain ⟨b1, b2, rfl, h1, h2⟩ := map_split_gen Multiset.sum b xX.blocks xY.blocks hb'
  have hz0 : ∀ D ∈ b1.sum + b2.sum, D ≠ 0 := by
    intro D hD
    apply z.blocks_ne_zero
    rw [← hb, Multiset.sum_add]
    exact hD
  let u : MultisetPartition sX := ⟨b1.sum, by rw [sum_sum_gen, h1, xX.sum_blocks],
    fun D hD => hz0 D (Multiset.mem_add.mpr (Or.inl hD))⟩
  let v : MultisetPartition sY := ⟨b2.sum, by rw [sum_sum_gen, h2, xY.sum_blocks],
    fun D hD => hz0 D (Multiset.mem_add.mpr (Or.inr hD))⟩
  refine ⟨(⟨u, ⟨b1, rfl, h1⟩⟩, ⟨v, ⟨b2, rfl, h2⟩⟩), ?_⟩
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [splitMap_blocks, ← hb, Multiset.sum_add]

theorem splitMap_le_of_inter [DecidableEq α] {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks)
    (hXY : ∀ A ∈ xX.blocks, ∀ B ∈ xY.blocks, (A ∩ B).card ≤ 1)
    {p q : Set.Iic xX × Set.Iic xY} (h : splitMap x xX xY hxy p ≤ splitMap x xX xY hxy q) :
    p ≤ q := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
  obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := q
  let PX : Multiset α → Prop := fun E => ∃ A ∈ xX.blocks, E ≤ A
  let PY : Multiset α → Prop := fun E => ∃ B ∈ xY.blocks, E ≤ B
  have hP : ∀ E : Multiset α, 2 ≤ E.card → PX E → PY E → False := by
    rintro E hE ⟨A, hA, hEA⟩ ⟨B, hB, hEB⟩
    have := Multiset.card_le_card (Multiset.le_inter hEA hEB)
    have := hXY A hA B hB
    omega
  have h' : PRefines (u.blocks + v.blocks) (u'.blocks + v'.blocks) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨c1, c2, rfl, h1, h2⟩ := map_split_gen Multiset.sum c u'.blocks v'.blocks hc'
  have hUV : c1.sum + c2.sum = u.blocks + v.blocks := by rw [← Multiset.sum_add, hc]
  have hU : ∀ E ∈ c1.sum, PX E := by
    intro E hE
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
    have hG' : G.sum ∈ u'.blocks := by rw [← h1]; exact Multiset.mem_map_of_mem _ hG
    obtain ⟨A, hA, hGA⟩ := under_of_le hu' G.sum hG'
    exact ⟨A, hA, le_trans (Multiset.le_sum_of_mem hEG) hGA⟩
  have hV : ∀ E ∈ c2.sum, PY E := by
    intro E hE
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
    have hG' : G.sum ∈ v'.blocks := by rw [← h2]; exact Multiset.mem_map_of_mem _ hG
    obtain ⟨B, hB, hGB⟩ := under_of_le hv' G.sum hG'
    exact ⟨B, hB, le_trans (Multiset.le_sum_of_mem hEG) hGB⟩
  have hU0 : ∀ E ∈ c1.sum, E ≠ 0 := by
    intro E hE
    have : E ∈ u.blocks + v.blocks := by rw [← hUV]; exact Multiset.mem_add.mpr (Or.inl hE)
    rcases Multiset.mem_add.mp this with h | h
    · exact u.blocks_ne_zero E h
    · exact v.blocks_ne_zero E h
  have hs : c1.sum.sum = u.blocks.sum := by rw [sum_sum_gen, h1, u'.sum_blocks, u.sum_blocks]
  have e1 : c1.sum = u.blocks :=
    split_unique_pred PX PY hP hU (under_of_le hu) hV (under_of_le hv) hU0 u.blocks_ne_zero hUV hs
  have e2 : c2.sum = v.blocks := by
    rw [e1] at hUV
    exact add_left_cancel hUV
  exact ⟨(⟨c1, e1, h1⟩ : PRefines u.blocks u'.blocks), (⟨c2, e2, h2⟩ : PRefines v.blocks v'.blocks)⟩

/-- (I3, splitting) One step of theorem 2: if every block of `xX` shares at most one colour with
every block of `xY` and `x = xX ⊎ xY`, then `[0̂, xX] × [0̂, xY] ≃o [0̂, x]`. -/
noncomputable def splitIso [DecidableEq α] {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks)
    (hXY : ∀ A ∈ xX.blocks, ∀ B ∈ xY.blocks, (A ∩ B).card ≤ 1) :
    Set.Iic xX × Set.Iic xY ≃o Set.Iic x :=
  { Equiv.ofBijective (splitMap x xX xY hxy)
      ⟨fun _ _ h => le_antisymm (splitMap_le_of_inter x xX xY hxy hXY h.le)
        (splitMap_le_of_inter x xX xY hxy hXY h.ge), splitMap_surjective x xX xY hxy⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨splitMap_le_of_inter x xX xY hxy hXY, fun h => (splitMap x xX xY hxy).monotone h⟩ }

/-! ### Consequences of theorem 1 for renamed blocks -/

/-- The bottom element has free blocks. -/
theorem free_botP (t : Multiset α) : Free (botP t).blocks := by
  intro S T hS _ hd hS0 _ hsum
  exfalso
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hS0
  have hB' : B ∈ singletons t := Multiset.mem_of_le hS hB
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB'
  have ha : a ∈ T.sum := by
    rw [← hsum]
    exact mem_sum_of_mem hB (Multiset.mem_singleton_self a)
  obtain ⟨C, hC, haC⟩ := Multiset.mem_join.mp ha
  have hC' : C ∈ singletons t := Multiset.mem_of_le (by assumption) hC
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hC'
  rw [Multiset.mem_singleton] at haC
  subst haC
  exact hd _ hB hC

/-- Corollary of theorem 1 (the easy direction): if `x` and `y` have free blocks and the blocks of
`y` are those of `x` renamed by a map injective on them (same multiplicity type), then
`[x, 1̂] ≃o [y, 1̂]`. -/
theorem upper_interval_iso_of_free_of_rename {β : Type*} {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (hx : Free x.blocks) (hy : Free y.blocks)
    (f : Multiset α → Multiset β) (hf : Set.InjOn f {B | B ∈ x.blocks})
    (hxy : x.blocks.map f = y.blocks) : Nonempty (Set.Ici x ≃o Set.Ici y) := by
  obtain ⟨g⟩ := multisetPartition_map_iso x.blocks f hf
  rw [hxy] at g
  exact ⟨((upIso x hx).symm.trans g).trans (upIso y hy)⟩

/-- Upper intervals are not determined by the multiplicity type: if the blocks of `y` are those of
`x` renamed by a map injective on them, `x` has free blocks and `y` does not, then
`[x, 1̂]` and `[y, 1̂]` are not order isomorphic. -/
theorem upper_interval_not_iso_of_rename {β : Type*} {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (hx : Free x.blocks)
    (hy : ¬ Free y.blocks) (f : Multiset α → Multiset β) (hf : Set.InjOn f {B | B ∈ x.blocks})
    (hxy : x.blocks.map f = y.blocks) : IsEmpty (Set.Ici x ≃o Set.Ici y) := by
  constructor
  intro e
  obtain ⟨g⟩ := multisetPartition_map_iso x.blocks f hf
  rw [hxy] at g
  have h3 : Nonempty (MultisetPartition y.blocks ≃o Set.Ici y) :=
    ⟨(g.symm.trans (upIso x hx)).trans e⟩
  exact hy (((upper_interval_tfae y).out 0 2).mpr h3)

end intervals

/-! #### The interval `[a|b|c|ab, ab|abc]` of `V_(2,2,1)` (colours `a, b, c = 0, 1, 2`) -/

/-- `a²b²c`. -/
def s221 : Multiset (Fin 3) := {0, 0, 1, 1, 2}

/-- `a|b|c|ab`. -/
def lo221 : MultisetPartition s221 := ⟨{{0}, {1}, {2}, {0, 1}}, by decide, by decide⟩

/-- `ab|abc`. -/
def hi221 : MultisetPartition s221 := ⟨{{0, 1}, {0, 1, 2}}, by decide, by decide⟩

/-- The blocks of the four middle elements `ab|ab|c`, `ac|b|ab`, `a|bc|ab`, `a|b|abc`. -/
def midBlocks221 : Fin 4 → Multiset (Multiset (Fin 3)) :=
  ![{{0, 1}, {0, 1}, {2}}, {{0, 2}, {1}, {0, 1}}, {{0}, {1, 2}, {0, 1}}, {{0}, {1}, {0, 1, 2}}]

theorem midBlocks221_sum : ∀ i, (midBlocks221 i).sum = s221 := by decide

theorem midBlocks221_ne_zero : ∀ i, ∀ B ∈ midBlocks221 i, B ≠ 0 := by decide

/-- The four middle elements. -/
def mid221 (i : Fin 4) : MultisetPartition s221 :=
  ⟨midBlocks221 i, midBlocks221_sum i, midBlocks221_ne_zero i⟩

theorem midBlocks221_injective : Function.Injective midBlocks221 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem mid221_injective : Function.Injective mid221 :=
  fun _ _ h => midBlocks221_injective (congrArg MultisetPartition.blocks h)

theorem lo221_le_mid221 : ∀ i, lo221 ≤ mid221 i := by
  intro i
  fin_cases i
  · exact ⟨{{{0}, {1}}, {{0, 1}}, {{2}}}, by decide, by decide⟩
  · exact ⟨{{{0}, {2}}, {{1}}, {{0, 1}}}, by decide, by decide⟩
  · exact ⟨{{{0}}, {{1}, {2}}, {{0, 1}}}, by decide, by decide⟩
  · exact ⟨{{{0}}, {{1}}, {{2}, {0, 1}}}, by decide, by decide⟩

theorem mid221_le_hi221 : ∀ i, mid221 i ≤ hi221 := by
  intro i
  fin_cases i
  · exact ⟨{{{0, 1}}, {{0, 1}, {2}}}, by decide, by decide⟩
  · exact ⟨{{{0, 1}}, {{0, 2}, {1}}}, by decide, by decide⟩
  · exact ⟨{{{0, 1}}, {{0}, {1, 2}}}, by decide, by decide⟩
  · exact ⟨{{{0}, {1}}, {{0, 1, 2}}}, by decide, by decide⟩

theorem lo221_lt_mid221 (i : Fin 4) : lo221 < mid221 i := by
  refine lt_of_le_of_ne (lo221_le_mid221 i) ?_
  intro h
  have h' := congrArg (fun y : MultisetPartition s221 => y.blocks.card) h
  revert h'
  show (lo221.blocks.card = (midBlocks221 i).card) → False
  fin_cases i <;> decide

theorem mid221_lt_hi221 (i : Fin 4) : mid221 i < hi221 := by
  refine lt_of_le_of_ne (mid221_le_hi221 i) ?_
  intro h
  have h' := congrArg (fun y : MultisetPartition s221 => y.blocks.card) h
  revert h'
  show ((midBlocks221 i).card = hi221.blocks.card) → False
  fin_cases i <;> decide

/-- `[a|b|c|ab, ab|abc]` has no chain of length 3. -/
theorem icc221_no_chain3 (a b c d : MultisetPartition s221) (ha : lo221 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d ≤ hi221) : False := by
  have h1 := card_le_of_le ha
  have h2 := card_lt_of_lt hab
  have h3 := card_lt_of_lt hbc
  have h4 := card_lt_of_lt hcd
  have h5 := card_le_of_le hd
  have e1 : lo221.blocks.card = 4 := by decide
  have e2 : hi221.blocks.card = 2 := by decide
  omega

/-- (I4) Proposition 3 of ANS-257: the interval `[a|b|c|ab, ab|abc]` of `V_(2,2,1)` has rank 2
(no chain of length 3, and the chains `a|b|c|ab < m < ab|abc`) with the four distinct middle
elements `mid221 i`. -/
theorem icc221_facts :
    (∀ i, lo221 < mid221 i ∧ mid221 i < hi221) ∧ Function.Injective mid221 ∧
      ∀ a b c d : MultisetPartition s221, lo221 ≤ a → a < b → b < c → c < d → d ≤ hi221 → False :=
  ⟨fun i => ⟨lo221_lt_mid221 i, mid221_lt_hi221 i⟩, mid221_injective, icc221_no_chain3⟩

/-- (I4) The interval `[a|b|c|ab, ab|abc]` consists of its ends and the four middle elements. -/
theorem icc221_cases (w : MultisetPartition s221) (h1 : lo221 ≤ w) (h2 : w ≤ hi221) :
    w = lo221 ∨ w = hi221 ∨ ∃ i, w = mid221 i := by
  obtain ⟨P, hP⟩ := upMap_surjective lo221 ⟨w, h1⟩
  have hw : w.blocks = P.blocks.map Multiset.sum := by
    rw [← upMap_blocks, hP]
  have hlo : lo221.blocks.card = 4 := by decide
  have hhi : hi221.blocks.card = 2 := by decide
  have h1' : PRefines lo221.blocks w.blocks := h1
  have h2' : PRefines w.blocks hi221.blocks := h2
  obtain ⟨c1, e1⟩ := prefines_card w.blocks_ne_zero h1'
  obtain ⟨c2, e2⟩ := prefines_card hi221.blocks_ne_zero h2'
  have hPw : P.blocks.card = w.blocks.card := by rw [hw, Multiset.card_map]
  rcases (by omega : w.blocks.card = 4 ∨ w.blocks.card = 2 ∨ w.blocks.card = 3) with h | h | h
  · exact Or.inl (MultisetPartition.ext (e1 (by omega)).symm)
  · exact Or.inr (Or.inl (MultisetPartition.ext (e2 (by omega))))
  · right; right
    obtain ⟨E, hE2, hPE⟩ := atom_form P (by omega)
    have hEle : E ≤ lo221.blocks := le_of_mem_blocks P (by rw [hPE]; exact Multiset.mem_cons_self _ _)
    have hEmem : E ∈ Multiset.powersetCard 2 lo221.blocks :=
      Multiset.mem_powersetCard.mpr ⟨hEle, hE2⟩
    have hunder := under_of_le h2
    rw [hw, hPE] at hunder
    have key : ∀ E ∈ Multiset.powersetCard 2 lo221.blocks,
        (∀ D ∈ (E ::ₘ singletons (lo221.blocks - E)).map Multiset.sum,
          hi221.blocks.filter (fun A => D ≤ A) ≠ 0) →
          ∃ i, (E ::ₘ singletons (lo221.blocks - E)).map Multiset.sum = midBlocks221 i := by
      decide
    have hunder' : ∀ D ∈ (E ::ₘ singletons (lo221.blocks - E)).map Multiset.sum,
        hi221.blocks.filter (fun A => D ≤ A) ≠ 0 := by
      intro D hD h0
      obtain ⟨A, hA, hDA⟩ := hunder D hD
      have : A ∈ hi221.blocks.filter (fun A => D ≤ A) := Multiset.mem_filter.mpr ⟨hA, hDA⟩
      rw [h0] at this
      simp at this
    obtain ⟨i, hi⟩ := key E hEmem hunder'
    exact ⟨i, MultisetPartition.ext (by rw [hw, hPE, hi]; rfl)⟩

/-- (I4) `[a|b|c|ab, ab|abc]` has exactly six elements. -/
theorem icc221_card : Nat.card (Set.Icc lo221 hi221) = 6 := by
  have hlo : lo221 ∈ Set.Icc lo221 hi221 :=
    ⟨le_rfl, le_trans (lo221_le_mid221 0) (mid221_le_hi221 0)⟩
  have hhi : hi221 ∈ Set.Icc lo221 hi221 :=
    ⟨le_trans (lo221_le_mid221 0) (mid221_le_hi221 0), le_rfl⟩
  let f : Option (Option (Fin 4)) → Set.Icc lo221 hi221 := fun o =>
    match o with
    | none => ⟨lo221, hlo⟩
    | some none => ⟨hi221, hhi⟩
    | some (some i) => ⟨mid221 i, lo221_le_mid221 i, mid221_le_hi221 i⟩
  have hf : Function.Bijective f := by
    constructor
    · have hl : ∀ i, lo221 ≠ mid221 i := fun i => (lo221_lt_mid221 i).ne
      have hh : ∀ i, hi221 ≠ mid221 i := fun i => (mid221_lt_hi221 i).ne'
      have hlh : lo221 ≠ hi221 := ((lo221_lt_mid221 0).trans (mid221_lt_hi221 0)).ne
      intro o o' h
      have h' := congrArg Subtype.val h
      rcases o with _ | _ | i <;> rcases o' with _ | _ | j <;> simp only [f] at h'
      · rfl
      · exact absurd h' hlh
      · exact absurd h' (hl j)
      · exact absurd h'.symm hlh
      · rfl
      · exact absurd h' (hh j)
      · exact absurd h'.symm (hl i)
      · exact absurd h'.symm (hh i)
      · rw [mid221_injective h']
    · rintro ⟨w, h1, h2⟩
      rcases icc221_cases w h1 h2 with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some none, rfl⟩
      · exact ⟨some (some i), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

/-- (I4) Proposition 3 of ANS-257: `[a|b|c|ab, ab|abc] ⊆ V_(2,2,1)` is not order isomorphic to any
lower interval `[0̂, z]` of any `V_t` (any colour type, any multiset `t`). -/
theorem icc221_not_iso_lower_interval {β : Type*} (t : Multiset β) (z : MultisetPartition t) :
    IsEmpty (Set.Iic z ≃o Set.Icc lo221 hi221) := by
  constructor
  intro e
  have hm : ∀ i, mid221 i ∈ Set.Icc lo221 hi221 :=
    fun i => ⟨lo221_le_mid221 i, mid221_le_hi221 i⟩
  have hlo : lo221 ∈ Set.Icc lo221 hi221 := ⟨le_rfl, le_trans (lo221_le_mid221 0) (mid221_le_hi221 0)⟩
  have hhi : hi221 ∈ Set.Icc lo221 hi221 := ⟨le_trans (lo221_le_mid221 0) (mid221_le_hi221 0), le_rfl⟩
  let w : Fin 4 → MultisetPartition t := fun i => (e.symm ⟨mid221 i, hm i⟩).1
  have hw : Function.Injective w := by
    intro i j h
    apply mid221_injective
    have := e.symm.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  have hlow : ∀ i, botP t < w i := by
    intro i
    have h1 : e.symm ⟨lo221, hlo⟩ < e.symm ⟨mid221 i, hm i⟩ :=
      e.symm.strictMono (show (⟨lo221, hlo⟩ : Set.Icc lo221 hi221) < ⟨mid221 i, hm i⟩ from
        lo221_lt_mid221 i)
    exact lt_of_le_of_lt (botP_le _) h1
  have hhigh : ∀ i, w i < z := by
    intro i
    have h1 : e.symm ⟨mid221 i, hm i⟩ < e.symm ⟨hi221, hhi⟩ :=
      e.symm.strictMono (show (⟨mid221 i, hm i⟩ : Set.Icc lo221 hi221) < ⟨hi221, hhi⟩ from
        mid221_lt_hi221 i)
    exact lt_of_lt_of_le h1 (e.symm ⟨hi221, hhi⟩).2
  refine lower_interval_obstruction z ?_ w hw hlow hhigh
  intro a b c d hab hbc hcd hdz
  have hcz : c ≤ z := le_trans hcd.le hdz
  have hbz : b ≤ z := le_trans hbc.le hcz
  have haz : a ≤ z := le_trans hab.le hbz
  have k1 : e ⟨a, haz⟩ < e ⟨b, hbz⟩ := e.strictMono (show (⟨a, haz⟩ : Set.Iic z) < ⟨b, hbz⟩ from hab)
  have k2 : e ⟨b, hbz⟩ < e ⟨c, hcz⟩ := e.strictMono (show (⟨b, hbz⟩ : Set.Iic z) < ⟨c, hcz⟩ from hbc)
  have k3 : e ⟨c, hcz⟩ < e ⟨d, hdz⟩ := e.strictMono (show (⟨c, hcz⟩ : Set.Iic z) < ⟨d, hdz⟩ from hcd)
  exact icc221_no_chain3 _ _ _ _ (e ⟨a, haz⟩).2.1 k1 k2 k3 (e ⟨d, hdz⟩).2.2

/-! ### (I5) The example of paper 1: same multiplicity type, different upper intervals

`x = a|b|c|ab ∈ V_(2,2,1)` (this is `lo221`) and `y = 0̂ ∈ V_(1,1,1,1)` both have four distinct
blocks. The blocks of `y` are free, those of `x` are not (`{a, b}` and `{ab}`), so `[x, 1̂]` is not
isomorphic to `[y, 1̂] ≅ Π_4` (by theorem 1; paper 1 counts 14 and 15 elements, the counts are not
formalized here). -/

/-- The colours `0, 1, 2, 3`. -/
def s1111 : Multiset (Fin 4) := {0, 1, 2, 3}

/-- The renaming `{0} ↦ a, {1} ↦ b, {2} ↦ c, {3} ↦ ab` of the blocks. -/
def rename1111 (B : Multiset (Fin 4)) : Multiset (Fin 3) :=
  if B = {0} then {0} else if B = {1} then {1} else if B = {2} then {2} else {0, 1}

theorem lo221_not_free : ¬ Free lo221.blocks := by
  intro h
  have := h {{0}, {1}} {{0, 1}} (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  revert this
  decide

theorem rename1111_injOn : Set.InjOn rename1111 {B | B ∈ (botP s1111).blocks} := by
  have key : ∀ B ∈ (botP s1111).blocks, ∀ C ∈ (botP s1111).blocks,
      rename1111 B = rename1111 C → B = C := by decide
  exact fun B hB C hC h => key B hB C hC h

theorem rename1111_map : (botP s1111).blocks.map rename1111 = lo221.blocks := by decide

/-- (I5) Same multiplicity type (four distinct blocks, `V(x.blocks) ≃o V(y.blocks)`), but
`[x, 1̂]` and `[y, 1̂]` are not order isomorphic. -/
theorem upper_interval_not_determined_by_type :
    lo221.blocks.Nodup ∧ (botP s1111).blocks.Nodup ∧
      Nonempty (MultisetPartition (botP s1111).blocks ≃o MultisetPartition lo221.blocks) ∧
      IsEmpty (Set.Ici (botP s1111) ≃o Set.Ici lo221) ∧
      IsEmpty (Set.Ici lo221 ≃o Set.Ici (botP s1111)) := by
  have hne := upper_interval_not_iso_of_rename (botP s1111) lo221 (free_botP s1111)
    lo221_not_free rename1111 rename1111_injOn rename1111_map
  refine ⟨by decide, by decide, ?_, hne, ⟨fun e => hne.false e.symm⟩⟩
  obtain ⟨g⟩ := multisetPartition_map_iso (botP s1111).blocks rename1111 rename1111_injOn
  rw [rename1111_map] at g
  exact ⟨g⟩

/-- (I5, sizes) `|[x, 1̂]| < |[y, 1̂]|` for the example `x = a|b|c|ab ∈ V_(2,2,1)`,
`y = 0̂ ∈ V_(1,1,1,1)` (the counts 14 and 15 of paper 1 are not computed here). -/
theorem upper_interval_card_lt :
    Nat.card (Set.Ici lo221) < Nat.card (Set.Ici (botP s1111)) := by
  obtain ⟨g⟩ := multisetPartition_map_iso (botP s1111).blocks rename1111 rename1111_injOn
  rw [rename1111_map] at g
  have h1 := (card_Ici_le lo221).1
  have h2 : Nat.card (Set.Ici lo221) ≠ Nat.card (MultisetPartition lo221.blocks) :=
    fun h => lo221_not_free ((card_Ici_le lo221).2.mp h)
  have h3 : Nat.card (MultisetPartition lo221.blocks) =
      Nat.card (MultisetPartition (botP s1111).blocks) := (Nat.card_congr g.toEquiv).symm
  have h4 := ((card_Ici_le (botP s1111)).2.mpr (free_botP s1111))
  omega

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.multisetPartition_finite
#print axioms OMA.S_oeis_a369713.upMap
#print axioms OMA.S_oeis_a369713.upMap_surjective
#print axioms OMA.S_oeis_a369713.upper_interval_tfae
#print axioms OMA.S_oeis_a369713.upIso
#print axioms OMA.S_oeis_a369713.upIso_apply
#print axioms OMA.S_oeis_a369713.card_Ici_le
#print axioms OMA.S_oeis_a369713.iccIsoOfFree
#print axioms OMA.S_oeis_a369713.downMap_surjective
#print axioms OMA.S_oeis_a369713.downMap_injective
#print axioms OMA.S_oeis_a369713.downMap_not_injective
#print axioms OMA.S_oeis_a369713.two_block_lower_interval_tfae
#print axioms OMA.S_oeis_a369713.downIso
#print axioms OMA.S_oeis_a369713.downMapN_surjective
#print axioms OMA.S_oeis_a369713.downMapN_injective
#print axioms OMA.S_oeis_a369713.downMapN_not_injective
#print axioms OMA.S_oeis_a369713.lower_interval_tfae
#print axioms OMA.S_oeis_a369713.downIsoN
#print axioms OMA.S_oeis_a369713.splitIso
#print axioms OMA.S_oeis_a369713.lower_interval_obstruction
#print axioms OMA.S_oeis_a369713.icc221_facts
#print axioms OMA.S_oeis_a369713.icc221_cases
#print axioms OMA.S_oeis_a369713.icc221_card
#print axioms OMA.S_oeis_a369713.icc221_not_iso_lower_interval
#print axioms OMA.S_oeis_a369713.upper_interval_iso_of_free_of_rename
#print axioms OMA.S_oeis_a369713.upper_interval_not_iso_of_rename
#print axioms OMA.S_oeis_a369713.upper_interval_not_determined_by_type
#print axioms OMA.S_oeis_a369713.upper_interval_card_lt

/-! ## Interval rigidity (ANS-261): covers, lemma LC and rigidity of lower intervals

New material. A block is *non-unit* if it has at least two elements. An element of `V_s` is
*simple* if it has exactly one non-unit block. Lemma LC of ANS-261: two elements with at least two
non-unit blocks each and the same lower covers are equal. Consequence: an isomorphism of lower
intervals that fixes every simple element is the identity. -/

namespace OMA.S_oeis_a369713

section rigidity

variable {α : Type*}

/-- The non-unit blocks (blocks with at least two elements). -/
def nonunit (B : Multiset (Multiset α)) : Multiset (Multiset α) :=
  B.filter (fun D => 2 ≤ D.card)

/-- `w` is simple: it has exactly one non-unit block. -/
def IsSimple {s : Multiset α} (w : MultisetPartition s) : Prop :=
  (nonunit w.blocks).card = 1

/-- `w` has at least two non-unit blocks ("not simple" in lemma LC of ANS-261). -/
def IsMulti {s : Multiset α} (w : MultisetPartition s) : Prop :=
  2 ≤ (nonunit w.blocks).card

/-! ### Covers -/

/-- Splitting one block `P + Q` into `P` and `Q` refines. -/
theorem prefines_split (P Q : Multiset α) (R : Multiset (Multiset α)) :
    PRefines (P ::ₘ Q ::ₘ R) ((P + Q) ::ₘ R) := by
  refine ⟨{P, Q} ::ₘ R.map (fun B => {B}), ?_, ?_⟩
  · rw [Multiset.sum_cons, Multiset.sum_map_singleton]
    simp
  · rw [Multiset.map_cons, Multiset.map_map]
    congr 1
    · simp
    · conv_rhs => rw [← Multiset.map_id R]
      exact Multiset.map_congr rfl (fun B _ => by simp)

theorem card_sum_le_of_card_le_one (c : Multiset (Multiset (Multiset α)))
    (h : ∀ G ∈ c, G.card ≤ 1) : c.sum.card ≤ c.card := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons G c ih =>
    have h1 := h G (by simp)
    have h2 := ih (fun H hH => h H (by simp [hH]))
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons]
    omega

/-- If `Z` refines `W` with more blocks, two blocks of `Z` can be merged and the result still
refines `W`. -/
theorem prefines_merge {Z W : Multiset (Multiset α)} (h : PRefines Z W)
    (hc : W.card < Z.card) :
    ∃ P Q R, Z = P ::ₘ Q ::ₘ R ∧ PRefines ((P + Q) ::ₘ R) W := by
  obtain ⟨c, rfl, rfl⟩ := h
  have hG : ∃ G ∈ c, 2 ≤ G.card := by
    by_contra hcon
    push Not at hcon
    have := card_sum_le_of_card_le_one c (fun G hG => by have := hcon G hG; omega)
    simp only [Multiset.card_map] at hc
    omega
  obtain ⟨G, hGc, hG2⟩ := hG
  obtain ⟨c0, rfl⟩ := Multiset.exists_cons_of_mem hGc
  obtain ⟨P, hP⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < G.card)
  obtain ⟨G1, rfl⟩ := Multiset.exists_cons_of_mem hP
  obtain ⟨Q, hQ⟩ := Multiset.card_pos_iff_exists_mem.mp
    (by simp only [Multiset.card_cons] at hG2; omega : 0 < G1.card)
  obtain ⟨G0, rfl⟩ := Multiset.exists_cons_of_mem hQ
  refine ⟨P, Q, G0 + c0.sum, by simp, ((P + Q) ::ₘ G0) ::ₘ c0, by simp, ?_⟩
  simp [add_assoc]

/-- Characterisation of covers in `V_s`: `z ⋖ w` iff `w` arises from `z` by merging two blocks. -/
theorem covBy_iff_split {s : Multiset α} (z w : MultisetPartition s) :
    z ⋖ w ↔ ∃ P Q R, P ≠ 0 ∧ Q ≠ 0 ∧ z.blocks = P ::ₘ Q ::ₘ R ∧ w.blocks = (P + Q) ::ₘ R := by
  constructor
  · intro hcov
    have hlt := hcov.lt
    have hcard := card_lt_of_lt hlt
    obtain ⟨P, Q, R, hz, hw⟩ := prefines_merge (hlt.le : PRefines z.blocks w.blocks) hcard
    have hP : P ≠ 0 := z.blocks_ne_zero P (by rw [hz]; simp)
    have hQ : Q ≠ 0 := z.blocks_ne_zero Q (by rw [hz]; simp)
    let y : MultisetPartition s :=
      ⟨(P + Q) ::ₘ R, by
        rw [← z.sum_blocks, hz]
        simp [add_assoc], by
        intro B hB
        rcases Multiset.mem_cons.mp hB with rfl | hB
        · intro h0
          exact hP (by simpa using congrArg (fun X => X) (add_eq_zero.mp h0).1)
        · exact z.blocks_ne_zero B (by rw [hz]; simp [hB])⟩
    have hzy : z ≤ y := by
      show PRefines z.blocks ((P + Q) ::ₘ R)
      rw [hz]
      exact prefines_split P Q R
    have hyw : y ≤ w := hw
    have hzy' : z < y := by
      refine lt_of_le_of_ne hzy ?_
      intro he
      have := congrArg (fun t : MultisetPartition s => t.blocks.card) he
      simp only [y, hz, Multiset.card_cons] at this
      omega
    have hyw' : y = w := by
      by_contra hne
      exact hcov.2 hzy' (lt_of_le_of_ne hyw hne)
    exact ⟨P, Q, R, hP, hQ, hz, by rw [← hyw']⟩
  · rintro ⟨P, Q, R, hP, hQ, hz, hw⟩
    have hle : z ≤ w := by
      show PRefines z.blocks w.blocks
      rw [hz, hw]
      exact prefines_split P Q R
    have hcz : z.blocks.card = w.blocks.card + 1 := by rw [hz, hw]; simp
    refine ⟨lt_of_le_of_ne hle (fun h => by rw [h] at hcz; omega), ?_⟩
    intro y h1 h2
    have := card_lt_of_lt h1
    have := card_lt_of_lt h2
    omega

/-- Covers in `V_s` are exactly the relations `z ≤ w` with one block more. -/
theorem covBy_iff_card {s : Multiset α} (z w : MultisetPartition s) :
    z ⋖ w ↔ z ≤ w ∧ z.blocks.card = w.blocks.card + 1 := by
  constructor
  · intro h
    obtain ⟨P, Q, R, -, -, hz, hw⟩ := (covBy_iff_split z w).mp h
    exact ⟨h.le, by rw [hz, hw]; simp⟩
  · rintro ⟨hle, hc⟩
    refine ⟨lt_of_le_of_ne hle (fun h => by rw [h] at hc; omega), ?_⟩
    intro y h1 h2
    have := card_lt_of_lt h1
    have := card_lt_of_lt h2
    omega

/-- Every splitting of a block of `w` into two nonempty parts gives a lower cover. -/
theorem exists_cover_of_split {s : Multiset α} (w : MultisetPartition s) {P Q : Multiset α}
    {R : Multiset (Multiset α)} (hP : P ≠ 0) (hQ : Q ≠ 0) (hw : w.blocks = (P + Q) ::ₘ R) :
    ∃ z : MultisetPartition s, z.blocks = P ::ₘ Q ::ₘ R ∧ z ⋖ w := by
  let z : MultisetPartition s :=
    ⟨P ::ₘ Q ::ₘ R, by
      rw [← w.sum_blocks, hw]
      simp [add_assoc], by
      intro B hB
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact hP
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact hQ
      · exact w.blocks_ne_zero B (by rw [hw]; simp [hB])⟩
  exact ⟨z, rfl, (covBy_iff_split z w).mpr ⟨P, Q, R, hP, hQ, rfl, hw⟩⟩

/-- A block of a finer partition lies inside a block of a coarser one. -/
theorem exists_block_le_of_le {s : Multiset α} {z w : MultisetPartition s} (h : z ≤ w)
    {B : Multiset α} (hB : B ∈ z.blocks) : ∃ B' ∈ w.blocks, B ≤ B' := by
  obtain ⟨c, hc, hc'⟩ := (h : PRefines z.blocks w.blocks)
  rw [← hc] at hB
  obtain ⟨G, hG, hBG⟩ := Multiset.mem_join.mp hB
  exact ⟨G.sum, by rw [← hc']; exact Multiset.mem_map_of_mem _ hG, Multiset.le_sum_of_mem hBG⟩

/-! ### Lemma LC -/

/-- With two non-unit blocks, removing any one block leaves a non-unit block. -/
theorem exists_nonunit_erase [DecidableEq α] {B : Multiset (Multiset α)}
    (hB : 2 ≤ (nonunit B).card) {E : Multiset α} (hE : E ∈ B) :
    ∃ F ∈ B.erase E, 2 ≤ F.card := by
  have e : B = E ::ₘ B.erase E := (Multiset.cons_erase hE).symm
  have h1 : (nonunit B).card ≤ (nonunit (B.erase E)).card + 1 := by
    conv_lhs => rw [e]
    unfold nonunit
    rw [Multiset.filter_cons]
    split_ifs <;> simp
  obtain ⟨F, hF⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (nonunit (B.erase E)).card)
  exact ⟨F, Multiset.mem_of_mem_filter hF, (Multiset.mem_filter.mp hF).2⟩

/-- Step (1) of lemma LC: if every lower cover of `w` lies below `w'`, every block of `w` lies in
a block of `w'`. -/
theorem block_le_of_covers_le {s : Multiset α} {w w' : MultisetPartition s} (hw : IsMulti w)
    (h : ∀ z, z ⋖ w → z ≤ w') {E : Multiset α} (hE : E ∈ w.blocks) :
    ∃ E' ∈ w'.blocks, E ≤ E' := by
  classical
  obtain ⟨F, hF, hF2⟩ := exists_nonunit_erase hw hE
  obtain ⟨R0, hR0⟩ := Multiset.exists_cons_of_mem hF
  obtain ⟨f, hf⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < F.card)
  obtain ⟨F0, rfl⟩ := Multiset.exists_cons_of_mem hf
  have hF0 : F0 ≠ 0 := by
    intro h0
    simp [h0] at hF2
  have hwb : w.blocks = ({f} + F0) ::ₘ E ::ₘ R0 := by
    rw [← Multiset.cons_erase hE, hR0, Multiset.singleton_add, Multiset.cons_swap]
  obtain ⟨l, hl, hlw⟩ := exists_cover_of_split w (Multiset.singleton_ne_zero f) hF0 hwb
  exact exists_block_le_of_le (h l hlw) (by rw [hl]; simp)

/-- In a cover `z ⋖ w` written as a split, each block type loses at most one copy. -/
theorem count_le_of_split {P Q X : Multiset α} {R : Multiset (Multiset α)} [DecidableEq α] :
    Multiset.count X ((P + Q) ::ₘ R) ≤ Multiset.count X (P ::ₘ Q ::ₘ R) + 1 := by
  rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_cons]
  split_ifs <;> omega

theorem count_le_of_split_ne {P Q X : Multiset α} {R : Multiset (Multiset α)} [DecidableEq α]
    (hX : X ≠ P + Q) :
    Multiset.count X ((P + Q) ::ₘ R) ≤ Multiset.count X (P ::ₘ Q ::ₘ R) := by
  rw [Multiset.count_cons_of_ne hX, Multiset.count_cons, Multiset.count_cons]
  split_ifs <;> omega

/-- **Lemma LC** (ANS-261): two elements of `V_s` with at least two non-unit blocks each and the
same lower covers are equal. -/
theorem eq_of_lowerCovers_eq {s : Multiset α} {w w' : MultisetPartition s} (hw : IsMulti w)
    (hw' : IsMulti w') (h : ∀ z, z ⋖ w ↔ z ⋖ w') : w = w' := by
  classical
  have h1 : ∀ E ∈ w.blocks, ∃ E' ∈ w'.blocks, E ≤ E' :=
    fun E hE => block_le_of_covers_le hw (fun z hz => ((h z).mp hz).le) hE
  have h2 : ∀ E ∈ w'.blocks, ∃ E' ∈ w.blocks, E ≤ E' :=
    fun E hE => block_le_of_covers_le hw' (fun z hz => ((h z).mpr hz).le) hE
  have hne : w.blocks ≠ 0 := by
    intro h0
    unfold IsMulti nonunit at hw
    rw [h0] at hw
    simp at hw
  obtain ⟨E, hE, hEmax⟩ := Multiset.exists_max_image Multiset.card hne
  -- every block of `w'` has at most the size of `E`
  have hmax' : ∀ B ∈ w'.blocks, B.card ≤ E.card := by
    intro B hB
    obtain ⟨B', hB', hBB'⟩ := h2 B hB
    exact (Multiset.card_le_card hBB').trans (hEmax B' hB')
  obtain ⟨E', hE', hEE'⟩ := h1 E hE
  have hEE : E = E' := Multiset.eq_of_le_of_card_le hEE' (hmax' E' hE')
  subst hEE
  -- `E` has at least two elements
  have hE2 : 2 ≤ E.card := by
    obtain ⟨D, hD⟩ := Multiset.card_pos_iff_exists_mem.mp (by unfold IsMulti at hw; omega :
      0 < (nonunit w.blocks).card)
    exact (Multiset.mem_filter.mp hD).2.trans (hEmax D (Multiset.mem_of_mem_filter hD))
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < E.card)
  obtain ⟨E0, hE0⟩ := Multiset.exists_cons_of_mem he
  have hE0c : E0.card + 1 = E.card := by rw [hE0]; simp
  have hE0ne : E0 ≠ 0 := by
    intro h0
    rw [h0] at hE0c
    simp at hE0c
    omega
  have hEsplit : E = {e} + E0 := by rw [hE0, Multiset.singleton_add]
  set R := w.blocks.erase E with hR
  set R' := w'.blocks.erase E with hR'
  have hwR : w.blocks = E ::ₘ R := (Multiset.cons_erase hE).symm
  have hwR' : w'.blocks = E ::ₘ R' := (Multiset.cons_erase hE').symm
  have hwE : w.blocks = ({e} + E0) ::ₘ R := by rw [← hEsplit]; exact hwR
  have hwE' : w'.blocks = ({e} + E0) ::ₘ R' := by rw [← hEsplit]; exact hwR'
  obtain ⟨z0, hz0, hz0w⟩ := exists_cover_of_split w (Multiset.singleton_ne_zero e) hE0ne hwE
  obtain ⟨z0', hz0', hz0w'⟩ := exists_cover_of_split w' (Multiset.singleton_ne_zero e) hE0ne hwE'
  have hEne1 : E ≠ {e} := by
    intro h0
    rw [h0] at hE2
    simp at hE2
  have hEne0 : E ≠ E0 := by
    intro h0
    rw [← h0] at hE0c
    omega
  have hcz0 : Multiset.count E z0.blocks = Multiset.count E R := by
    rw [hz0, Multiset.count_cons_of_ne hEne1, Multiset.count_cons_of_ne hEne0]
  have hcz0' : Multiset.count E z0'.blocks = Multiset.count E R' := by
    rw [hz0', Multiset.count_cons_of_ne hEne1, Multiset.count_cons_of_ne hEne0]
  -- the other cover relation, written as a split
  obtain ⟨P, Q, T, hP, hQ, hzT, hwT⟩ := (covBy_iff_split z0 w').mp ((h z0).mp hz0w)
  obtain ⟨P', Q', T', hP', hQ', hzT', hwT'⟩ := (covBy_iff_split z0' w).mp ((h z0').mpr hz0w')
  -- the multiplicities of `E` agree
  have hmu1 : Multiset.count E R' ≤ Multiset.count E R := by
    have := @count_le_of_split _ P Q E T _
    rw [← hwT, ← hzT, hcz0, hwR', Multiset.count_cons_self] at this
    omega
  have hmu2 : Multiset.count E R ≤ Multiset.count E R' := by
    have := @count_le_of_split _ P' Q' E T' _
    rw [← hwT', ← hzT', hcz0', hwR, Multiset.count_cons_self] at this
    omega
  -- the split blocks are `E`
  have hPQ : P + Q = E := by
    by_contra hne
    have := @count_le_of_split_ne _ P Q E T _ (Ne.symm hne)
    rw [← hwT, ← hzT, hcz0, hwR', Multiset.count_cons_self] at this
    omega
  have hPQ' : P' + Q' = E := by
    by_contra hne
    have := @count_le_of_split_ne _ P' Q' E T' _ (Ne.symm hne)
    rw [← hwT', ← hzT', hcz0', hwR, Multiset.count_cons_self] at this
    omega
  have hTR : T = R' := by
    rw [hwR', hPQ] at hwT
    exact (Multiset.cons_inj_right E).mp hwT.symm
  have hTR' : T' = R := by
    rw [hwR, hPQ'] at hwT'
    exact (Multiset.cons_inj_right E).mp hwT'.symm
  rw [hz0, hTR] at hzT
  rw [hz0', hTR'] at hzT'
  -- adding the two relations and cancelling `R + R'`
  have key : ({e} ::ₘ E0 ::ₘ {e} ::ₘ {E0} : Multiset (Multiset α)) + (R + R') =
      (P' ::ₘ Q' ::ₘ P ::ₘ {Q}) + (R + R') := by
    have := congrArg₂ (· + ·) hzT hzT'
    simp only [Multiset.cons_add, Multiset.add_cons] at this
    rw [add_comm R' R] at this
    simp only [Multiset.cons_add, Multiset.singleton_add]
    exact this
  have key2 := add_right_cancel key
  have hPmem : P ∈ ({e} ::ₘ E0 ::ₘ {e} ::ₘ {E0} : Multiset (Multiset α)) := by rw [key2]; simp
  have hPcases : P = {e} ∨ P = E0 := by simp at hPmem; tauto
  apply MultisetPartition.ext
  rw [hwR, hwR']
  congr 1
  rcases hPcases with rfl | rfl
  · have hQ0 : Q = E0 := by
      have : {e} + Q = {e} + E0 := by rw [hPQ, hEsplit]
      exact add_left_cancel this
    subst hQ0
    exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hzT)
  · have hQ0 : Q = {e} := by
      have : P + Q = P + {e} := by rw [hPQ, hEsplit, add_comm]
      exact add_left_cancel this
    subst hQ0
    rw [Multiset.cons_swap] at hzT
    exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hzT)

/-- Lemma LC in terms of the sets of lower covers. -/
theorem eq_of_lowerCoverSet_eq {s : Multiset α} {w w' : MultisetPartition s} (hw : IsMulti w)
    (hw' : IsMulti w') (h : {z | z ⋖ w} = {z | z ⋖ w'}) : w = w' :=
  eq_of_lowerCovers_eq hw hw' (fun z => by
    have := congrArg (z ∈ ·) h
    simpa using this)

end rigidity

end OMA.S_oeis_a369713

/-! ### Rigidity of lower intervals (corollary of lemma LC) -/

namespace OMA.S_oeis_a369713

section rigidity2

variable {α : Type*}

/-- `0̂` is the only element without non-unit blocks. -/
theorem nonunit_card_eq_zero_iff {s : Multiset α} (z : MultisetPartition s) :
    (nonunit z.blocks).card = 0 ↔ z = botP s := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨D, hD, hD2⟩ := exists_big_block z hne
    have : D ∈ nonunit z.blocks := Multiset.mem_filter.mpr ⟨hD, hD2⟩
    rw [Multiset.card_eq_zero.mp h] at this
    simp at this
  · rintro rfl
    apply Multiset.card_eq_zero.mpr
    apply Multiset.filter_eq_nil.mpr
    intro D hD
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hD
    simp

/-- Covers in a lower interval are covers in `V_s`. -/
theorem iic_covBy_iff {s : Multiset α} {x : MultisetPartition s} (a b : Set.Iic x) :
    a ⋖ b ↔ (a : MultisetPartition s) ⋖ b := by
  constructor
  · intro h
    exact ⟨Subtype.coe_lt_coe.mpr h.lt, fun c h1 h2 => h.2 (c := ⟨c, h2.le.trans b.2⟩)
      (Subtype.coe_lt_coe.mp h1) (Subtype.coe_lt_coe.mp h2)⟩
  · intro h
    exact ⟨Subtype.coe_lt_coe.mp h.lt, fun c h1 h2 =>
      h.2 (Subtype.coe_lt_coe.mpr h1) (Subtype.coe_lt_coe.mpr h2)⟩

/-- An isomorphism of lower intervals maps `0̂` to `0̂`. -/
theorem iic_iso_botP {s : Multiset α} {x y : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic y)
    (z : Set.Iic x) (hz : z.1 = botP s) : (Θ z).1 = botP s := by
  apply le_antisymm _ (botP_le _)
  have h1 : z ≤ Θ.symm ⟨botP s, botP_le y⟩ := by
    show z.1 ≤ (Θ.symm _).1
    rw [hz]
    exact botP_le _
  have := Θ.monotone h1
  rw [Θ.apply_symm_apply] at this
  exact this

/-- **Rigidity** (from lemma LC): an isomorphism `[0̂,x] ≅ [0̂,y]` of lower intervals of `V_s` that
fixes every simple element, in both directions, fixes every element. -/
theorem iic_iso_val_eq {s : Multiset α} {x y : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → (Θ z).1 = z.1)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → (Θ.symm z).1 = z.1) :
    ∀ z : Set.Iic x, (Θ z).1 = z.1 := by
  intro z
  induction z using WellFoundedLT.induction with
  | _ z ih =>
  by_cases hz0 : (nonunit z.1.blocks).card = 0
  · rw [iic_iso_botP Θ z ((nonunit_card_eq_zero_iff z.1).mp hz0),
      (nonunit_card_eq_zero_iff z.1).mp hz0]
  by_cases hz1 : (nonunit z.1.blocks).card = 1
  · exact h1 z hz1
  have hzm : IsMulti z.1 := by unfold IsMulti; omega
  have hw0 : (nonunit (Θ z).1.blocks).card ≠ 0 := by
    intro h
    have := iic_iso_botP Θ.symm (Θ z) ((nonunit_card_eq_zero_iff _).mp h)
    rw [Θ.symm_apply_apply] at this
    exact hz0 ((nonunit_card_eq_zero_iff _).mpr this)
  have hw1 : (nonunit (Θ z).1.blocks).card ≠ 1 := by
    intro h
    have := h2 (Θ z) h
    rw [Θ.symm_apply_apply] at this
    rw [← this] at h
    exact hz1 h
  have hwm : IsMulti (Θ z).1 := by unfold IsMulti; omega
  apply eq_of_lowerCovers_eq hwm hzm
  intro u
  constructor
  · intro hu
    let V : Set.Iic y := ⟨u, hu.le.trans (Θ z).2⟩
    have hV : V ⋖ Θ z := (iic_covBy_iff V (Θ z)).mpr hu
    have hV' : Θ.symm V ⋖ z := by
      have := (apply_covBy_apply_iff Θ.symm).mpr hV
      rwa [Θ.symm_apply_apply] at this
    have e := ih (Θ.symm V) hV'.lt
    rw [Θ.apply_symm_apply] at e
    have := (iic_covBy_iff _ _).mp hV'
    rw [← e] at this
    exact this
  · intro hu
    let U : Set.Iic x := ⟨u, hu.le.trans z.2⟩
    have hU : U ⋖ z := (iic_covBy_iff U z).mpr hu
    have e := ih U hU.lt
    have := (iic_covBy_iff _ _).mp ((apply_covBy_apply_iff Θ).mpr hU)
    rw [e] at this
    exact this

/-- Under the hypotheses of `iic_iso_val_eq`, the two lower intervals coincide: `x = y`. -/
theorem eq_of_iic_iso_fix_simple {s : Multiset α} {x y : MultisetPartition s}
    (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → (Θ z).1 = z.1)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → (Θ.symm z).1 = z.1) : x = y := by
  have hv := iic_iso_val_eq Θ h1 h2
  have hv' := iic_iso_val_eq Θ.symm h2 (by simpa using h1)
  apply le_antisymm
  · have := (Θ ⟨x, Set.mem_Iic.mpr le_rfl⟩).2
    rwa [hv] at this
  · have := (Θ.symm ⟨y, Set.mem_Iic.mpr le_rfl⟩).2
    rwa [hv'] at this

/-- **Rigidity, automorphism form** (L2): an automorphism of a lower interval `[0̂,x]` of `V_s`
that fixes every simple element is the identity. -/
theorem iic_aut_eq_refl {s : Multiset α} {x : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic x)
    (h : ∀ z : Set.Iic x, IsSimple z.1 → Θ z = z) : Θ = OrderIso.refl _ := by
  have h2 : ∀ z : Set.Iic x, IsSimple z.1 → (Θ.symm z).1 = z.1 := by
    intro z hz
    rw [(Θ.symm_apply_eq).mpr (h z hz).symm]
  refine DFunLike.ext _ _ (fun z => Subtype.ext ?_)
  exact iic_iso_val_eq Θ (fun z hz => by rw [h z hz]) h2 z

/-- Two isomorphisms of lower intervals that agree on all simple elements are equal. -/
theorem iic_iso_ext_of_simple {s : Multiset α} {x y : MultisetPartition s}
    (Φ Ψ : Set.Iic x ≃o Set.Iic y) (h : ∀ z : Set.Iic x, IsSimple z.1 → Φ z = Ψ z) : Φ = Ψ := by
  have := iic_aut_eq_refl (Φ.trans Ψ.symm) (fun z hz => by
    simp [h z hz])
  refine DFunLike.ext _ _ (fun z => ?_)
  have e := congrArg (fun F => F z) this
  simp only [OrderIso.trans_apply, OrderIso.refl_apply] at e
  calc Φ z = Ψ (Ψ.symm (Φ z)) := (Ψ.apply_symm_apply _).symm
    _ = Ψ z := by rw [e]

end rigidity2

end OMA.S_oeis_a369713

/-! ### Simple lower covers of an element with two non-unit blocks (step of theorem C) -/

namespace OMA.S_oeis_a369713

section simplecovers

variable {α : Type*}

theorem nonunit_card_cons (B : Multiset α) (T : Multiset (Multiset α)) :
    (nonunit (B ::ₘ T)).card = (if 2 ≤ B.card then 1 else 0) + (nonunit T).card := by
  unfold nonunit
  rw [Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

/-- (L3) If `x` has at least two non-unit blocks and `z ⋖ x` is simple, then `x` has exactly two
non-unit blocks `D, G` with `|D| = 2`, and `z` is obtained by splitting `D` into singletons. -/
theorem simple_lowerCover_form {s : Multiset α} {x z : MultisetPartition s} (hx : IsMulti x)
    (hz : IsSimple z) (hzx : z ⋖ x) :
    ∃ D G R, D.card = 2 ∧ 2 ≤ G.card ∧ (∀ B ∈ R, B.card = 1) ∧
      x.blocks = D ::ₘ G ::ₘ R ∧ z.blocks = singletons D + G ::ₘ R := by
  obtain ⟨P, Q, T, hP, hQ, hzb, hxb⟩ := (covBy_iff_split z x).mp hzx
  unfold IsSimple at hz
  unfold IsMulti at hx
  rw [hzb, nonunit_card_cons, nonunit_card_cons] at hz
  rw [hxb, nonunit_card_cons] at hx
  have hP1 := Multiset.card_pos.mpr hP
  have hQ1 := Multiset.card_pos.mpr hQ
  have hPQ : 2 ≤ (P + Q).card := by rw [Multiset.card_add]; omega
  rw [if_pos hPQ] at hx
  have hP2 : P.card = 1 := by split_ifs at hz <;> omega
  have hQ2 : Q.card = 1 := by split_ifs at hz <;> omega
  have hT : (nonunit T).card = 1 := by split_ifs at hz <;> omega
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hP2
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hQ2
  obtain ⟨G, hG⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (nonunit T).card)
  have hGT := Multiset.mem_of_mem_filter hG
  have hG2 := (Multiset.mem_filter.mp hG).2
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hGT
  rw [nonunit_card_cons, if_pos hG2] at hT
  have hR : ∀ B ∈ R, B.card = 1 := by
    intro B hB
    have h0 := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp (by omega :
      (nonunit R).card = 0)) B hB
    have hB0 : B ≠ 0 := x.blocks_ne_zero B (by rw [hxb]; simp [hB])
    have := Multiset.card_pos.mpr hB0
    omega
  refine ⟨{a} + {b}, G, R, by simp, hG2, hR, hxb, ?_⟩
  rw [hzb, singletons, Multiset.singleton_add, Multiset.map_cons, Multiset.map_singleton,
    Multiset.cons_add, Multiset.singleton_add]

/-- (L3) Uniqueness: if a simple lower cover `z` of `x` (with at least two non-unit blocks) has a
block with at least three elements, it is the only simple lower cover of `x`. -/
theorem simple_lowerCover_unique {s : Multiset α} {x z z' : MultisetPartition s} (hx : IsMulti x)
    (hz : IsSimple z) (hz' : IsSimple z') (hzx : z ⋖ x) (hz'x : z' ⋖ x)
    (h3 : ∃ G ∈ z.blocks, 3 ≤ G.card) : z = z' := by
  obtain ⟨D, G, R, hD, hG, hR, hxb, hzb⟩ := simple_lowerCover_form hx hz hzx
  obtain ⟨D', G', R', hD', hG', hR', hxb', hzb'⟩ := simple_lowerCover_form hx hz' hz'x
  have hsing : ∀ B ∈ singletons D, B.card = 1 := by
    intro B hB
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB
    simp
  have hG3 : 3 ≤ G.card := by
    obtain ⟨B, hB, hB3⟩ := h3
    rw [hzb] at hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · rw [hsing B hB] at hB3; omega
    rcases Multiset.mem_cons.mp hB with rfl | hB
    · exact hB3
    · rw [hR B hB] at hB3; omega
  have hDD : D' = D := by
    have hmem : D' ∈ D ::ₘ G ::ₘ R := by rw [← hxb, hxb']; simp
    rcases Multiset.mem_cons.mp hmem with h | hmem
    · exact h
    rcases Multiset.mem_cons.mp hmem with h | hmem
    · rw [h] at hD'; omega
    · rw [hR D' hmem] at hD'; omega
  subst hDD
  have hGR : G ::ₘ R = G' ::ₘ R' := (Multiset.cons_inj_right D').mp (hxb.symm.trans hxb')
  apply MultisetPartition.ext
  rw [hzb, hzb', hGR]

end simplecovers

end OMA.S_oeis_a369713

/-! ### The non-unit model (lemma 1 of ANS-259) and theorem I

An element of `V_s` is determined by its non-unit blocks, and `z ≤ z'` holds iff the non-unit
blocks of `z` can be packed into those of `z'` (`Pack`). A map `ψ` on monomials satisfying the sum
condition (a) and the multiset condition (b) of theorem I induces an isomorphism of lower
intervals. -/

namespace OMA.S_oeis_a369713

section model

variable {α β : Type*}

/-- `Pack Z W`: the elements of `Z` can be distributed into the elements of `W`, each `E ∈ W`
receiving a (possibly empty) group with sum `≤ E`. -/
def Pack (Z W : Multiset (Multiset α)) : Prop :=
  ∃ c : Multiset (Multiset (Multiset α)), c.sum = Z ∧ Multiset.Rel (fun G E => G.sum ≤ E) c W

theorem rel_sum_le {c : Multiset (Multiset (Multiset α))} {W : Multiset (Multiset α)}
    (h : Multiset.Rel (fun G E => G.sum ≤ E) c W) : c.sum.sum ≤ W.sum := by
  induction h with
  | zero => simp
  | cons hGE _ ih =>
    simp only [Multiset.sum_cons, Multiset.sum_add]
    exact add_le_add hGE ih

theorem Pack.sum_le {Z W : Multiset (Multiset α)} (h : Pack Z W) : Z.sum ≤ W.sum := by
  obtain ⟨c, rfl, hr⟩ := h
  exact rel_sum_le hr

theorem sum_map_filter (p : Multiset α → Prop) [DecidablePred p]
    (c : Multiset (Multiset (Multiset α))) :
    (c.map (Multiset.filter p)).sum = Multiset.filter p c.sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons G c ih => simp [ih, Multiset.filter_add]

theorem singletons_add (A B : Multiset α) : singletons (A + B) = singletons A + singletons B :=
  Multiset.map_add _ _ _

theorem tsub_add_tsub_add [DecidableEq α] {a b c d : Multiset α} (h1 : b ≤ a) (h2 : d ≤ c) :
    (a - b) + (c - d) = (a + c) - (b + d) := by
  obtain ⟨a', rfl⟩ := Multiset.le_iff_exists_add.mp h1
  obtain ⟨c', rfl⟩ := Multiset.le_iff_exists_add.mp h2
  rw [add_tsub_cancel_left, add_tsub_cancel_left, add_add_add_comm, add_tsub_cancel_left]

/-- Filling each group with units of the colours missing from its target. -/
theorem fill_groups [DecidableEq α] {c : Multiset (Multiset (Multiset α))}
    {W : Multiset (Multiset α)} (h : Multiset.Rel (fun G E => G.sum ≤ E) c W) :
    ∃ d : Multiset (Multiset (Multiset α)),
      d.sum = c.sum + singletons (W.sum - c.sum.sum) ∧ d.map Multiset.sum = W := by
  induction h with
  | zero => exact ⟨0, by simp [singletons], by simp⟩
  | @cons G E c W hGE hr ih =>
    obtain ⟨d, hd1, hd2⟩ := ih
    refine ⟨(G + singletons (E - G.sum)) ::ₘ d, ?_, ?_⟩
    · rw [Multiset.sum_cons, hd1]
      simp only [Multiset.sum_cons, Multiset.sum_add]
      rw [← tsub_add_tsub_add hGE (rel_sum_le hr), singletons_add]
      abel
    · rw [Multiset.map_cons, hd2, Multiset.sum_add, sum_singletons, add_tsub_cancel_of_le hGE]

/-- An element of `V_s` is its non-unit blocks plus singletons. -/
theorem nonunit_add_units [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) :
    z.blocks = nonunit z.blocks + singletons (s - (nonunit z.blocks).sum) := by
  have h1 := (Multiset.filter_add_not (fun D : Multiset α => 2 ≤ D.card) z.blocks).symm
  have hone : ∀ B ∈ z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card), B.card = 1 := by
    intro B hB
    have h2 := (Multiset.mem_filter.mp hB).2
    have h3 := Multiset.card_pos.mpr (z.blocks_ne_zero B (Multiset.mem_of_mem_filter hB))
    omega
  have h2 := eq_singletons_of_card_one hone
  have hs : s = (nonunit z.blocks).sum +
      (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum := by
    have e : z.blocks.sum = (nonunit z.blocks).sum +
        (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum := by
      rw [nonunit, ← Multiset.sum_add, ← h1]
    rw [z.sum_blocks] at e
    exact e
  have hu : s - (nonunit z.blocks).sum =
      (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum := by
    have := add_tsub_cancel_left (nonunit z.blocks).sum
      (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum
    rwa [← hs] at this
  rw [hu, ← h2]
  exact h1

/-- Two elements of `V_s` with the same non-unit blocks are equal. -/
theorem eq_of_nonunit_eq [DecidableEq α] {s : Multiset α} {z z' : MultisetPartition s}
    (h : nonunit z.blocks = nonunit z'.blocks) : z = z' := by
  apply MultisetPartition.ext
  rw [nonunit_add_units z, nonunit_add_units z', h]

theorem nonunit_le (B : Multiset (Multiset α)) : nonunit B ≤ B := Multiset.filter_le _ _

theorem nonunit_sum_le {s : Multiset α} (z : MultisetPartition s) :
    (nonunit z.blocks).sum ≤ s := by
  have h1 := (Multiset.filter_add_not (fun D : Multiset α => 2 ≤ D.card) z.blocks)
  calc (nonunit z.blocks).sum ≤ (nonunit z.blocks).sum +
        (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum := le_add_right le_rfl
    _ = z.blocks.sum := by rw [nonunit, ← Multiset.sum_add, h1]
    _ = s := z.sum_blocks

/-- **Lemma 1 of ANS-259** (non-unit model): `z ≤ z'` iff the non-unit blocks of `z` pack into the
non-unit blocks of `z'`. -/
theorem le_iff_pack [DecidableEq α] {s : Multiset α} (z z' : MultisetPartition s) :
    z ≤ z' ↔ Pack (nonunit z.blocks) (nonunit z'.blocks) := by
  constructor
  · intro h
    obtain ⟨c, hc, hc'⟩ := (h : PRefines z.blocks z'.blocks)
    let p : Multiset α → Prop := fun D => 2 ≤ D.card
    let q : Multiset (Multiset α) → Prop := fun G => 2 ≤ G.sum.card
    refine ⟨(c.filter q).map (Multiset.filter p), ?_, ?_⟩
    · have hsplit := Multiset.filter_add_not q c
      have hzero : ((c.filter (fun G => ¬ q G)).map (Multiset.filter p)).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro X hX
        obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hX
        have hGq := (Multiset.mem_filter.mp hG).2
        apply Multiset.filter_eq_nil.mpr
        intro D hD
        have := Multiset.card_le_card (Multiset.le_sum_of_mem hD)
        simp only [q, p] at hGq ⊢
        omega
      have := sum_map_filter p c
      rw [← hsplit, Multiset.map_add, Multiset.sum_add, hzero, add_zero, hsplit, hc] at this
      exact this
    · rw [nonunit, ← hc', Multiset.filter_map, Multiset.rel_map]
      apply Multiset.rel_refl_of_refl_on
      intro G _
      have h2 := Multiset.filter_add_not p G
      conv_rhs => rw [← h2]
      rw [Multiset.sum_add]
      exact le_add_right le_rfl
  · rintro ⟨c, hc, hr⟩
    obtain ⟨d, hd1, hd2⟩ := fill_groups hr
    show PRefines z.blocks z'.blocks
    set N := nonunit z.blocks
    set N' := nonunit z'.blocks
    have hNN : N.sum ≤ N'.sum := Pack.sum_le ⟨c, hc, hr⟩
    have hN's : N'.sum ≤ s := nonunit_sum_le z'
    refine ⟨d + singletons (singletons (s - N'.sum)), ?_, ?_⟩
    · rw [Multiset.sum_add, sum_singletons, hd1, hc, add_assoc, ← singletons_add, add_comm
        (N'.sum - N.sum), tsub_add_tsub_cancel hN's hNN]
      exact (nonunit_add_units z).symm
    · rw [Multiset.map_add, hd2, singletons, Multiset.map_map]
      conv_rhs => rw [nonunit_add_units z']
      congr 1
      simp [singletons, N']

/-- `D ∈ M(x)`: a non-unit multiset contained in a block of `x`. -/
def InM {s : Multiset α} (x : MultisetPartition s) (D : Multiset α) : Prop :=
  2 ≤ D.card ∧ ∃ B ∈ x.blocks, D ≤ B

theorem inM_of_le {s : Multiset α} {x z : MultisetPartition s} (h : z ≤ x) {D : Multiset α}
    (hD : D ∈ nonunit z.blocks) : InM x D := by
  obtain ⟨B, hB, hDB⟩ := exists_block_le_of_le h (Multiset.mem_of_mem_filter hD)
  exact ⟨(Multiset.mem_filter.mp hD).2, B, hB, hDB⟩

/-- A partition of `s'` with prescribed non-unit blocks. -/
def ofNonunit [DecidableEq β] (s' : Multiset β) (N : Multiset (Multiset β))
    (hN : ∀ E ∈ N, 2 ≤ E.card) (hs : N.sum ≤ s') : MultisetPartition s' :=
  ⟨N + singletons (s' - N.sum), by rw [Multiset.sum_add, sum_singletons, add_tsub_cancel_of_le hs],
    by
      intro B hB
      rcases Multiset.mem_add.mp hB with h | h
      · intro h0
        have := hN B h
        rw [h0] at this
        simp at this
      · exact singletons_ne_zero _ B h⟩

theorem nonunit_ofNonunit [DecidableEq β] (s' : Multiset β) (N : Multiset (Multiset β))
    (hN : ∀ E ∈ N, 2 ≤ E.card) (hs : N.sum ≤ s') :
    nonunit (ofNonunit s' N hN hs).blocks = N := by
  show Multiset.filter _ (N + singletons (s' - N.sum)) = N
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hN]
  rw [Multiset.filter_eq_nil.mpr, add_zero]
  intro B hB
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB
  simp

/-- Transport of packings along a map with the sum condition. -/
theorem pack_map (ψ : Multiset α → Multiset β) (P : Multiset α → Prop)
    {Z W : Multiset (Multiset α)} (hZ : ∀ D ∈ Z, P D) (hW : ∀ E ∈ W, P E)
    (ha : ∀ T, P T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, P D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (h : Pack Z W) : Pack (Z.map ψ) (W.map ψ) := by
  obtain ⟨c, rfl, hr⟩ := h
  refine ⟨c.map (Multiset.map ψ), psum_map_map ψ c, ?_⟩
  rw [Multiset.rel_map]
  refine hr.mono ?_
  intro G hG E hE hGE
  exact ha E (hW E hE) G (fun D hD => hZ D (mem_sum_of_mem hG hD)) hGE

theorem monoMap_pack [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (_hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) :
    Pack ((nonunit z.1.blocks).map ψ) (nonunit y.blocks) := by
  rw [← hb]
  exact pack_map ψ (InM x) (fun D hD => inM_of_le z.2 hD)
    (fun D hD => inM_of_le (le_refl x) hD) ha ((le_iff_pack z.1 x).mp z.2)

theorem monoMap_card [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (_ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (_hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) :
    ∀ E ∈ (nonunit z.1.blocks).map ψ, 2 ≤ E.card := by
  intro E hE
  obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
  exact (hψ D (inM_of_le z.2 hD)).1

theorem monoMap_sum [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) :
    ((nonunit z.1.blocks).map ψ).sum ≤ s' :=
  (monoMap_pack x y ψ hψ ha hb z).sum_le.trans (nonunit_sum_le y)

/-- The map on lower intervals induced by a map `ψ` on monomials (one direction of theorem I). -/
noncomputable def monoMap [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) : Set.Iic y :=
  ⟨ofNonunit s' ((nonunit z.1.blocks).map ψ) (monoMap_card x y ψ hψ ha hb z)
      (monoMap_sum x y ψ hψ ha hb z), by
    show ofNonunit s' _ (monoMap_card x y ψ hψ ha hb z) (monoMap_sum x y ψ hψ ha hb z) ≤ y
    rw [le_iff_pack, nonunit_ofNonunit]
    exact monoMap_pack x y ψ hψ ha hb z⟩

theorem nonunit_monoMap [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) :
    nonunit (monoMap x y ψ hψ ha hb z).1.blocks = (nonunit z.1.blocks).map ψ :=
  nonunit_ofNonunit s' ((nonunit z.1.blocks).map ψ) (monoMap_card x y ψ hψ ha hb z)
    (monoMap_sum x y ψ hψ ha hb z)

theorem monoMap_mono [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) {z z' : Set.Iic x} (h : z ≤ z') :
    monoMap x y ψ hψ ha hb z ≤ monoMap x y ψ hψ ha hb z' := by
  show (monoMap x y ψ hψ ha hb z).1 ≤ (monoMap x y ψ hψ ha hb z').1
  rw [le_iff_pack, nonunit_monoMap, nonunit_monoMap]
  exact pack_map ψ (InM x) (fun D hD => inM_of_le z.2 hD) (fun D hD => inM_of_le z'.2 hD) ha
    ((le_iff_pack z.1 z'.1).mp h)

/-- **Theorem I of ANS-259** (sufficiency): a bijection `ψ : M(x) → M(y)` (with inverse `φ`)
satisfying the sum condition (a) and mapping the non-unit blocks of `x` onto those of `y` (b)
induces an isomorphism `[0̂,x] ≅ [0̂,y]`, acting on non-unit blocks by `ψ`. -/
theorem theoremI [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T))
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ := by
  have ha1 : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T := fun T hT G hG => (ha T hT G hG).mp
  have ha2 : ∀ T, InM y T → ∀ G : Multiset (Multiset β), (∀ D ∈ G, InM y D) → G.sum ≤ T →
      (G.map φ).sum ≤ φ T := by
    intro T hT G hG hle
    have hGm : (G.map φ).map ψ = G := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id G]
      exact Multiset.map_congr rfl (fun D hD => hψφ D (hG D hD))
    apply (ha (φ T) (hφ T hT) (G.map φ) (fun D hD => by
      obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
      exact hφ E (hG E hE))).mpr
    rw [hGm, hψφ T hT]
    exact hle
  have hb2 : (nonunit y.blocks).map φ = nonunit x.blocks := by
    rw [← hb, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (nonunit x.blocks)]
    exact Multiset.map_congr rfl (fun D hD => hφψ D (inM_of_le (le_refl x) hD))
  let F := monoMap x y ψ hψ ha1 hb
  let G := monoMap y x φ hφ ha2 hb2
  have GF : ∀ z, G (F z) = z := by
    intro z
    apply Subtype.ext
    apply eq_of_nonunit_eq
    rw [nonunit_monoMap, nonunit_monoMap, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (nonunit z.1.blocks)]
    exact Multiset.map_congr rfl (fun D hD => hφψ D (inM_of_le z.2 hD))
  have FG : ∀ z, F (G z) = z := by
    intro z
    apply Subtype.ext
    apply eq_of_nonunit_eq
    rw [nonunit_monoMap, nonunit_monoMap, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (nonunit z.1.blocks)]
    exact Multiset.map_congr rfl (fun D hD => hψφ D (inM_of_le z.2 hD))
  have hrel : ∀ {a b : Set.Iic x}, F a ≤ F b ↔ a ≤ b := by
    intro a b
    constructor
    · intro h
      have := monoMap_mono y x φ hφ ha2 hb2 h
      change G (F a) ≤ G (F b) at this
      rwa [GF, GF] at this
    · intro h
      exact monoMap_mono x y ψ hψ ha1 hb h
  let Θ : Set.Iic x ≃o Set.Iic y :=
    { toFun := F
      invFun := G
      left_inv := GF
      right_inv := FG
      map_rel_iff' := hrel }
  exact ⟨Θ, fun z => nonunit_monoMap x y ψ hψ ha1 hb z⟩

/-- **Corollary I₃ of ANS-259**: when all blocks of `x` and `y` have at most three elements, the
sum condition (a) reduces to `D ≤ T ↔ ψ D ≤ ψ T`. -/
theorem condA_of_card_le_three {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (hx3 : ∀ T, InM x T → T.card ≤ 3) (hy3 : ∀ T, InM y T → T.card ≤ 3)
    (hle : ∀ D T, InM x D → InM x T → (D ≤ T ↔ ψ D ≤ ψ T)) :
    ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T) := by
  intro T hT G hG
  induction G using Multiset.induction_on with
  | empty => simp
  | cons D G _ =>
    induction G using Multiset.induction_on with
    | empty => simpa using hle D T (hG D (by simp)) hT
    | cons D' G _ =>
      have hD := hG D (by simp)
      have hD' := hG D' (by simp)
      have hT3 := hx3 T hT
      have hψT3 := hy3 (ψ T) (hψ T hT)
      have h1 := (hψ D hD).1
      have h2 := (hψ D' hD').1
      constructor
      · intro h
        have := Multiset.card_le_card h
        simp only [Multiset.sum_cons, Multiset.card_add] at this
        have := hD.1
        have := hD'.1
        omega
      · intro h
        have := Multiset.card_le_card h
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_add] at this
        omega

end model

end OMA.S_oeis_a369713

/-! ### Family 3 of ANS-259 for all exponents (an application of theorem I and I₃)

Colours `a = 0`, `b = 1`. For all `j, k` and `l ≥ 1`,
`{b²}^j + {ab}^k + {ab²}^l ≅ {ab}^j + {b²}^k + {ab²}^l` (lower intervals), induced by the swap
`b² ↔ ab`. In particular `{b²}^k + {ab²} ≅ {ab}^k + {ab²}` for every `k`. -/

namespace OMA.S_oeis_a369713

section family3

/-- The monomial `b²`. -/
def mbb : Multiset (Fin 2) := {1, 1}
/-- The monomial `ab`. -/
def mab : Multiset (Fin 2) := {0, 1}
/-- The monomial `ab²`. -/
def mabb : Multiset (Fin 2) := {0, 1, 1}

/-- The three monomials `b², ab, ab²`. -/
def S3 : Multiset (Multiset (Fin 2)) := {mbb, mab, mabb}

/-- The swap `b² ↔ ab` (identity on other monomials). -/
def swap3 (D : Multiset (Fin 2)) : Multiset (Fin 2) :=
  if D = mbb then mab else if D = mab then mbb else D

/-- The partition of `B.sum` with blocks `B`. -/
def ofBlocks {α : Type*} (B : Multiset (Multiset α)) (h : ∀ D ∈ B, D ≠ 0) :
    MultisetPartition B.sum :=
  ⟨B, rfl, h⟩

/-- Blocks `{b²}^j + {ab}^k + {ab²}^l`. -/
def fam3Blocks (j k l : ℕ) : Multiset (Multiset (Fin 2)) :=
  Multiset.replicate j mbb + Multiset.replicate k mab + Multiset.replicate l mabb

/-- Blocks `{ab}^j + {b²}^k + {ab²}^l`. -/
def fam3Blocks' (j k l : ℕ) : Multiset (Multiset (Fin 2)) :=
  Multiset.replicate j mab + Multiset.replicate k mbb + Multiset.replicate l mabb

theorem mem_fam3Blocks {j k l : ℕ} {D : Multiset (Fin 2)} (h : D ∈ fam3Blocks j k l) : D ∈ S3 := by
  simp only [fam3Blocks, Multiset.mem_add, Multiset.mem_replicate] at h
  rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide

theorem mem_fam3Blocks' {j k l : ℕ} {D : Multiset (Fin 2)} (h : D ∈ fam3Blocks' j k l) :
    D ∈ S3 := by
  simp only [fam3Blocks', Multiset.mem_add, Multiset.mem_replicate] at h
  rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide

theorem S3_ne_zero : ∀ D ∈ S3, D ≠ 0 := by decide

theorem S3_le_mabb : ∀ D ∈ S3, D ≤ mabb := by decide

theorem S3_card : ∀ D ∈ S3, 2 ≤ D.card ∧ D.card ≤ 3 := by decide

theorem sub_mabb : ∀ D ∈ Multiset.powerset mabb, 2 ≤ D.card → D ∈ S3 := by decide

theorem swap3_S3 : ∀ D ∈ S3, swap3 D ∈ S3 ∧ swap3 (swap3 D) = D := by decide

theorem swap3_le : ∀ D ∈ S3, ∀ T ∈ S3, (D ≤ T ↔ swap3 D ≤ swap3 T) := by decide

theorem swap3_mbb : swap3 mbb = mab := by decide
theorem swap3_mab : swap3 mab = mbb := by decide
theorem swap3_mabb : swap3 mabb = mabb := by decide

/-- `{b²}^j + {ab}^k + {ab²}^l` as an element of `V_s`. -/
def fam3x (j k l : ℕ) : MultisetPartition (fam3Blocks j k l).sum :=
  ofBlocks _ (fun D hD => S3_ne_zero D (mem_fam3Blocks hD))

/-- `{ab}^j + {b²}^k + {ab²}^l` as an element of `V_s`. -/
def fam3y (j k l : ℕ) : MultisetPartition (fam3Blocks' j k l).sum :=
  ofBlocks _ (fun D hD => S3_ne_zero D (mem_fam3Blocks' hD))

theorem inM_fam3x_iff {j k l : ℕ} (hl : 1 ≤ l) (D : Multiset (Fin 2)) :
    InM (fam3x j k l) D ↔ D ∈ S3 := by
  constructor
  · rintro ⟨h2, B, hB, hDB⟩
    exact sub_mabb D (Multiset.mem_powerset.mpr (hDB.trans (S3_le_mabb B (mem_fam3Blocks hB)))) h2
  · intro hD
    refine ⟨(S3_card D hD).1, mabb, ?_, S3_le_mabb D hD⟩
    show mabb ∈ fam3Blocks j k l
    simp only [fam3Blocks, Multiset.mem_add, Multiset.mem_replicate]
    right
    exact ⟨by omega, trivial⟩

theorem inM_fam3y_iff {j k l : ℕ} (hl : 1 ≤ l) (D : Multiset (Fin 2)) :
    InM (fam3y j k l) D ↔ D ∈ S3 := by
  constructor
  · rintro ⟨h2, B, hB, hDB⟩
    exact sub_mabb D (Multiset.mem_powerset.mpr (hDB.trans (S3_le_mabb B (mem_fam3Blocks' hB)))) h2
  · intro hD
    refine ⟨(S3_card D hD).1, mabb, ?_, S3_le_mabb D hD⟩
    show mabb ∈ fam3Blocks' j k l
    simp only [fam3Blocks', Multiset.mem_add, Multiset.mem_replicate]
    right
    exact ⟨by omega, trivial⟩

/-- **Family 3** (ANS-259, all exponents): for `l ≥ 1`,
`[0̂, {b²}^j + {ab}^k + {ab²}^l] ≅ [0̂, {ab}^j + {b²}^k + {ab²}^l]`. -/
theorem family3_iso (j k l : ℕ) (hl : 1 ≤ l) :
    Nonempty (Set.Iic (fam3x j k l) ≃o Set.Iic (fam3y j k l)) := by
  have hx := inM_fam3x_iff (j := j) (k := k) hl
  have hy := inM_fam3y_iff (j := j) (k := k) hl
  have hψ : ∀ D, InM (fam3x j k l) D → InM (fam3y j k l) (swap3 D) := fun D hD =>
    (hy _).mpr (swap3_S3 D ((hx D).mp hD)).1
  have ha := condA_of_card_le_three (fam3x j k l) (fam3y j k l) swap3 hψ
    (fun T hT => (S3_card T ((hx T).mp hT)).2) (fun T hT => (S3_card T ((hy T).mp hT)).2)
    (fun D T hD hT => swap3_le D ((hx D).mp hD) T ((hx T).mp hT))
  have hnx : nonunit (fam3x j k l).blocks = fam3Blocks j k l :=
    Multiset.filter_eq_self.mpr (fun D hD => (S3_card D (mem_fam3Blocks hD)).1)
  have hny : nonunit (fam3y j k l).blocks = fam3Blocks' j k l :=
    Multiset.filter_eq_self.mpr (fun D hD => (S3_card D (mem_fam3Blocks' hD)).1)
  have hb : (nonunit (fam3x j k l).blocks).map swap3 = nonunit (fam3y j k l).blocks := by
    rw [hnx, hny, fam3Blocks, fam3Blocks', Multiset.map_add, Multiset.map_add,
      Multiset.map_replicate, Multiset.map_replicate, Multiset.map_replicate, swap3_mbb, swap3_mab,
      swap3_mabb]
  obtain ⟨Θ, -⟩ := theoremI (fam3x j k l) (fam3y j k l) swap3 swap3 hψ
    (fun E hE => (hx _).mpr (swap3_S3 E ((hy E).mp hE)).1)
    (fun D hD => (swap3_S3 D ((hx D).mp hD)).2)
    (fun E hE => (swap3_S3 E ((hy E).mp hE)).2) ha hb
  exact ⟨Θ⟩

/-- **Family 3, the case of the request** (L4): `{b²}^k + {ab²} ≅ {ab}^k + {ab²}` for every `k`. -/
theorem family3_iso_k (k : ℕ) : Nonempty (Set.Iic (fam3x k 0 1) ≃o Set.Iic (fam3y k 0 1)) :=
  family3_iso k 0 1 le_rfl

end family3

end OMA.S_oeis_a369713

/-! ### Corollaries: I₃, independence of the units, and rigidity across different `s`

The rigidity theorem in the form used in step 3 of the proof of theorem W (ANS-261): there the two
lower intervals live in the universal model, so they may come from different multisets `s, s'`
and "fixing a simple element" means keeping its non-unit blocks. -/

namespace OMA.S_oeis_a369713

section crossrigidity

variable {α β : Type*}

/-- **Corollary I₃ of ANS-259**: when all blocks of `x` and `y` have at most three elements, an
isomorphism of the labelled divisibility posets `M(x) → M(y)` (a bijection preserving and
reflecting `≤`, mapping the non-unit blocks of `x` onto those of `y`) induces `[0̂,x] ≅ [0̂,y]`. -/
theorem theoremI3 [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (hx3 : ∀ T, InM x T → T.card ≤ 3) (hy3 : ∀ T, InM y T → T.card ≤ 3)
    (hle : ∀ D T, InM x D → InM x T → (D ≤ T ↔ ψ D ≤ ψ T))
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ :=
  theoremI x y ψ φ hψ hφ hφψ hψφ (condA_of_card_le_three x y ψ hψ hx3 hy3 hle) hb

theorem inM_of_nonunit_eq {s s' : Multiset α} {x : MultisetPartition s}
    {y : MultisetPartition s'} (h : nonunit x.blocks = nonunit y.blocks) (D : Multiset α) :
    InM x D → InM y D := by
  rintro ⟨h2, B, hB, hDB⟩
  have hB2 : 2 ≤ B.card := h2.trans (Multiset.card_le_card hDB)
  have : B ∈ nonunit y.blocks := by rw [← h]; exact Multiset.mem_filter.mpr ⟨hB, hB2⟩
  exact ⟨h2, B, Multiset.mem_of_mem_filter this, hDB⟩

/-- The lower interval depends only on the non-unit blocks (lemma 1 of ANS-259): elements of
`V_s`, `V_{s'}` with the same non-unit blocks have isomorphic lower intervals, by an isomorphism
keeping the non-unit blocks. -/
theorem iic_iso_of_nonunit_eq [DecidableEq α] {s s' : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition s') (h : nonunit x.blocks = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = nonunit z.1.blocks := by
  obtain ⟨Θ, hΘ⟩ := theoremI x y id id (inM_of_nonunit_eq h) (inM_of_nonunit_eq h.symm)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun T _ G _ => by simp) (by simp [h])
  exact ⟨Θ, fun z => by simpa using hΘ z⟩

/-- **Rigidity across different `s`** (step 3 of theorem W, ANS-261): an isomorphism
`[0̂,x] ≅ [0̂,y]` (`x ∈ V_s`, `y ∈ V_{s'}`) that keeps the non-unit blocks of every simple element,
in both directions, keeps the non-unit blocks of every element; and `x̄ = ȳ`. -/
theorem iic_iso_nonunit_eq [DecidableEq α] {s s' : Multiset α} {x : MultisetPartition s}
    {y : MultisetPartition s'} (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → nonunit (Θ z).1.blocks = nonunit z.1.blocks)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → nonunit (Θ.symm z).1.blocks = nonunit z.1.blocks) :
    (∀ z, nonunit (Θ z).1.blocks = nonunit z.1.blocks) ∧ nonunit x.blocks = nonunit y.blocks := by
  have hNx : ∀ E ∈ nonunit x.blocks, 2 ≤ E.card := fun E hE => (Multiset.mem_filter.mp hE).2
  have hNy : ∀ E ∈ nonunit y.blocks, 2 ≤ E.card := fun E hE => (Multiset.mem_filter.mp hE).2
  have hxs : (nonunit x.blocks).sum ≤ s + s' := (nonunit_sum_le x).trans (le_add_right le_rfl)
  have hys : (nonunit y.blocks).sum ≤ s + s' := (nonunit_sum_le y).trans (le_add_left le_rfl)
  let x' := ofNonunit (s + s') _ hNx hxs
  let y' := ofNonunit (s + s') _ hNy hys
  obtain ⟨A, hA⟩ := iic_iso_of_nonunit_eq x x' (nonunit_ofNonunit _ _ hNx hxs).symm
  obtain ⟨B, hB⟩ := iic_iso_of_nonunit_eq y y' (nonunit_ofNonunit _ _ hNy hys).symm
  have hA' : ∀ w, nonunit (A.symm w).1.blocks = nonunit w.1.blocks := by
    intro w
    have := hA (A.symm w)
    rw [A.apply_symm_apply] at this
    exact this.symm
  have hB' : ∀ w, nonunit (B.symm w).1.blocks = nonunit w.1.blocks := by
    intro w
    have := hB (B.symm w)
    rw [B.apply_symm_apply] at this
    exact this.symm
  let Θ' : Set.Iic x' ≃o Set.Iic y' := (A.symm.trans Θ).trans B
  have k1 : ∀ w : Set.Iic x', IsSimple w.1 → (Θ' w).1 = w.1 := by
    intro w hw
    apply eq_of_nonunit_eq
    have hs : IsSimple (A.symm w).1 := by unfold IsSimple at hw ⊢; rw [hA']; exact hw
    show nonunit (B (Θ (A.symm w))).1.blocks = _
    rw [hB, h1 _ hs, hA']
  have k2 : ∀ w : Set.Iic y', IsSimple w.1 → (Θ'.symm w).1 = w.1 := by
    intro w hw
    apply eq_of_nonunit_eq
    have hs : IsSimple (B.symm w).1 := by unfold IsSimple at hw ⊢; rw [hB']; exact hw
    show nonunit (A (Θ.symm (B.symm w))).1.blocks = _
    rw [hA, h2 _ hs, hB']
  have hval := iic_iso_val_eq Θ' k1 k2
  have hxy := eq_of_iic_iso_fix_simple Θ' k1 k2
  refine ⟨fun z => ?_, ?_⟩
  · have e := congrArg (fun w : MultisetPartition (s + s') => nonunit w.blocks) (hval (A z))
    simp only [Θ', OrderIso.trans_apply, OrderIso.symm_apply_apply] at e
    rw [hB, hA] at e
    exact e
  · have e := congrArg (fun w : MultisetPartition (s + s') => nonunit w.blocks) hxy
    simp only [x', y', nonunit_ofNonunit] at e
    exact e

end crossrigidity

end OMA.S_oeis_a369713

/-! ### Sharpness of lemma LC: the hypothesis "not simple" is needed

In `V_{a⁴}`: the simple element `a³|a` and the element `a²|a²` (two non-unit blocks) have the same
unique lower cover `a²|a|a` (the pair `{u³}`, `{u²,u²}` of ANS-261). -/

namespace OMA.S_oeis_a369713

section sharpLC

/-- The multiset `a⁴` (one colour). -/
def s4 : Multiset (Fin 1) := {0, 0, 0, 0}

/-- `a³|a`. -/
def w31 : MultisetPartition s4 := ⟨{{0, 0, 0}, {0}}, by decide, by decide⟩

/-- `a²|a²`. -/
def w22 : MultisetPartition s4 := ⟨{{0, 0}, {0, 0}}, by decide, by decide⟩

theorem s4_three_blocks (z : MultisetPartition s4) (hc : z.blocks.card = 3) :
    z.blocks = {{0, 0}, {0}, {0}} := by
  obtain ⟨B1, B2, B3, h⟩ := Multiset.card_eq_three.mp hc
  have hrep : ∀ B : Multiset (Fin 1), ∃ n, B = Multiset.replicate n 0 :=
    fun B => ⟨_, Multiset.eq_replicate_card.mpr (fun b _ => Subsingleton.elim b 0)⟩
  have hne := z.blocks_ne_zero
  have hsum := z.sum_blocks
  rw [h] at hne hsum
  obtain ⟨n1, rfl⟩ := hrep B1
  obtain ⟨n2, rfl⟩ := hrep B2
  obtain ⟨n3, rfl⟩ := hrep B3
  have h1 : n1 ≠ 0 := fun h0 => hne (Multiset.replicate n1 0) (by simp) (by simp [h0])
  have h2 : n2 ≠ 0 := fun h0 => hne (Multiset.replicate n2 0) (by simp) (by simp [h0])
  have h3 : n3 ≠ 0 := fun h0 => hne (Multiset.replicate n3 0) (by simp) (by simp [h0])
  have hs : n1 + n2 + n3 = 4 := by
    have := congrArg Multiset.card hsum
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.card_add, Multiset.card_replicate] at this
    rw [show s4.card = 4 from rfl] at this
    omega
  rw [h]
  have b1 : n1 ≤ 4 := by omega
  have b2 : n2 ≤ 4 := by omega
  have b3 : n3 ≤ 4 := by omega
  interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;> first | omega | decide

/-- **Lemma LC needs both elements to be non-simple**: in `V_{a⁴}`, the simple element `a³|a` and
the element `a²|a²` are different but have the same lower covers. -/
theorem lowerCovers_eq_simple_counterexample :
    IsSimple w31 ∧ IsMulti w22 ∧ w31 ≠ w22 ∧ ∀ z, z ⋖ w31 ↔ z ⋖ w22 := by
  refine ⟨by unfold IsSimple; decide, by unfold IsMulti; decide, fun h => by
    have := congrArg MultisetPartition.blocks h
    revert this
    decide, fun z => ?_⟩
  rw [covBy_iff_card, covBy_iff_card]
  have c1 : w31.blocks.card = 2 := rfl
  have c2 : w22.blocks.card = 2 := rfl
  rw [c1, c2]
  constructor
  · rintro ⟨-, hc⟩
    refine ⟨?_, hc⟩
    show PRefines z.blocks w22.blocks
    rw [s4_three_blocks z hc]
    exact ⟨{{{0, 0}}, {{0}, {0}}}, by decide, by decide⟩
  · rintro ⟨-, hc⟩
    refine ⟨?_, hc⟩
    show PRefines z.blocks w31.blocks
    rw [s4_three_blocks z hc]
    exact ⟨{{{0, 0}, {0}}, {{0}}}, by decide, by decide⟩

end sharpLC

end OMA.S_oeis_a369713

/-! ### Rule R3 of ANS-259 (swapping two colours inside one block) as a corollary of theorem I -/

namespace OMA.S_oeis_a369713

section ruleR3

variable {α : Type*} [DecidableEq α]

/-- Swapping the colours `u` and `v` in a monomial. -/
def sw (u v : α) (D : Multiset α) : Multiset α := D.map (Equiv.swap u v)

theorem sw_sw (u v : α) (D : Multiset α) : sw u v (sw u v D) = D := by
  unfold sw
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id D]
  exact Multiset.map_congr rfl (fun a _ => Equiv.swap_apply_self u v a)

theorem sw_le_sw (u v : α) {D E : Multiset α} : sw u v D ≤ sw u v E ↔ D ≤ E :=
  Multiset.map_le_map_iff (Equiv.injective _)

theorem card_sw (u v : α) (D : Multiset α) : (sw u v D).card = D.card := Multiset.card_map _ _

theorem sum_map_sw (u v : α) (G : Multiset (Multiset α)) :
    (G.map (sw u v)).sum = sw u v G.sum := psum_map_map _ G

omit [DecidableEq α] in
theorem nonunit_cons (B : Multiset α) (R : Multiset (Multiset α)) :
    nonunit (B ::ₘ R) = if 2 ≤ B.card then B ::ₘ nonunit R else nonunit R := by
  unfold nonunit
  rw [Multiset.filter_cons]
  split_ifs <;> simp

omit [DecidableEq α] in
theorem inM_cons_iff {s : Multiset α} {x : MultisetPartition s} {T : Multiset α}
    {R : Multiset (Multiset α)} (hx : x.blocks = T ::ₘ R) (D : Multiset α) :
    InM x D ↔ 2 ≤ D.card ∧ (D ≤ T ∨ ∃ C ∈ R, D ≤ C) := by
  unfold InM
  rw [hx]
  simp only [Multiset.mem_cons, exists_eq_or_imp]

/-- **Rule R3 of ANS-259**: `x = {T} + R`, `y = {sw T} + R` with `sw` the swap of the colours
`u, v` inside `T`. If the non-unit monomials dividing both `T` and a block of `R` are the same as
for `sw T` (`hS`) and are invariant under the swap (`hinv`), then `[0̂,x] ≅ [0̂,y]`. -/
theorem ruleR3 {s s' : Multiset α} (x : MultisetPartition s) (y : MultisetPartition s') (u v : α)
    (T : Multiset α) (R : Multiset (Multiset α))
    (hx : x.blocks = T ::ₘ R) (hy : y.blocks = sw u v T ::ₘ R)
    (hS : ∀ D, 2 ≤ D.card → (∃ C ∈ R, D ≤ C) → (D ≤ T ↔ D ≤ sw u v T))
    (hinv : ∀ D, 2 ≤ D.card → (∃ C ∈ R, D ≤ C) → D ≤ T → sw u v D = D) :
    Nonempty (Set.Iic x ≃o Set.Iic y) := by
  classical
  let ψ : Multiset α → Multiset α := fun D => if D ≤ T then sw u v D else D
  let φ : Multiset α → Multiset α := fun E => if E ≤ sw u v T then sw u v E else E
  have hX := inM_cons_iff hx
  have hY := inM_cons_iff hy
  have hTT : sw u v (sw u v T) = T := sw_sw u v T
  -- a monomial of `M(x)` outside `M(T)` lies in `M(R)` and outside `M(sw T)`
  have F1 : ∀ D, InM x D → ¬ D ≤ T → (∃ C ∈ R, D ≤ C) ∧ ¬ D ≤ sw u v T := by
    intro D hD hDT
    obtain ⟨h2, h | h⟩ := (hX D).mp hD
    · exact absurd h hDT
    · exact ⟨h, fun h' => hDT ((hS D h2 h).mpr h')⟩
  have F2 : ∀ E, InM y E → ¬ E ≤ sw u v T → (∃ C ∈ R, E ≤ C) ∧ ¬ E ≤ T := by
    intro E hE hET
    obtain ⟨h2, h | h⟩ := (hY E).mp hE
    · exact absurd h hET
    · exact ⟨h, fun h' => hET ((hS E h2 h).mp h')⟩
  have hψ : ∀ D, InM x D → InM y (ψ D) := by
    intro D hD
    by_cases hDT : D ≤ T
    · simp only [ψ, if_pos hDT]
      exact (hY _).mpr ⟨by rw [card_sw]; exact ((hX D).mp hD).1, Or.inl ((sw_le_sw u v).mpr hDT)⟩
    · simp only [ψ, if_neg hDT]
      exact (hY _).mpr ⟨((hX D).mp hD).1, Or.inr (F1 D hD hDT).1⟩
  have hφ : ∀ E, InM y E → InM x (φ E) := by
    intro E hE
    by_cases hET : E ≤ sw u v T
    · simp only [φ, if_pos hET]
      refine (hX _).mpr ⟨by rw [card_sw]; exact ((hY E).mp hE).1, Or.inl ?_⟩
      rw [← hTT]
      exact (sw_le_sw u v).mpr hET
    · simp only [φ, if_neg hET]
      exact (hX _).mpr ⟨((hY E).mp hE).1, Or.inr (F2 E hE hET).1⟩
  have hφψ : ∀ D, InM x D → φ (ψ D) = D := by
    intro D hD
    by_cases hDT : D ≤ T
    · have : sw u v D ≤ sw u v T := (sw_le_sw u v).mpr hDT
      simp only [ψ, φ, if_pos hDT, if_pos this, sw_sw]
    · simp only [ψ, φ, if_neg hDT, if_neg (F1 D hD hDT).2]
  have hψφ : ∀ E, InM y E → ψ (φ E) = E := by
    intro E hE
    by_cases hET : E ≤ sw u v T
    · have : sw u v E ≤ T := by rw [← hTT]; exact (sw_le_sw u v).mpr hET
      simp only [ψ, φ, if_pos hET, if_pos this, sw_sw]
    · simp only [ψ, φ, if_neg hET, if_neg (F2 E hE hET).2]
  -- on monomials of `M(R)`, `ψ` is the identity
  have hR : ∀ D, 2 ≤ D.card → (∃ C ∈ R, D ≤ C) → ψ D = D := by
    intro D h2 hC
    by_cases hDT : D ≤ T
    · simp only [ψ, if_pos hDT]
      exact hinv D h2 hC hDT
    · simp only [ψ, if_neg hDT]
  have ha : ∀ T', InM x T' → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T' ↔ (G.map ψ).sum ≤ ψ T') := by
    intro T' hT' G hG
    by_cases hT'T : T' ≤ T
    · have hψT' : ψ T' = sw u v T' := by simp only [ψ, if_pos hT'T]
      rw [hψT']
      constructor
      · intro h
        have e : G.map ψ = G.map (sw u v) := Multiset.map_congr rfl (fun D hD => by
          have : D ≤ T := ((Multiset.le_sum_of_mem hD).trans h).trans hT'T
          simp only [ψ, if_pos this])
        rw [e, sum_map_sw]
        exact (sw_le_sw u v).mpr h
      · intro h
        have hall : ∀ D ∈ G, D ≤ T := by
          intro D hD
          by_contra hDT
          have h1 : ψ D ≤ sw u v T :=
            ((Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ψ hD)).trans h).trans
              ((sw_le_sw u v).mpr hT'T)
          simp only [ψ, if_neg hDT] at h1
          exact (F1 D (hG D hD) hDT).2 h1
        have e : G.map ψ = G.map (sw u v) := Multiset.map_congr rfl (fun D hD => by
          simp only [ψ, if_pos (hall D hD)])
        rw [e, sum_map_sw] at h
        exact (sw_le_sw u v).mp h
    · obtain ⟨hC, -⟩ := F1 T' hT' hT'T
      obtain ⟨C, hCR, hT'C⟩ := hC
      have hψT' : ψ T' = T' := by simp only [ψ, if_neg hT'T]
      rw [hψT']
      constructor
      · intro h
        have e : G.map ψ = G := by
          conv_rhs => rw [← Multiset.map_id G]
          exact Multiset.map_congr rfl (fun D hD => hR D ((hX D).mp (hG D hD)).1
            ⟨C, hCR, ((Multiset.le_sum_of_mem hD).trans h).trans hT'C⟩)
        rw [e]
        exact h
      · intro h
        have e : G.map ψ = G := by
          conv_rhs => rw [← Multiset.map_id G]
          refine Multiset.map_congr rfl (fun D hD => ?_)
          have hle : ψ D ≤ C :=
            ((Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ψ hD)).trans h).trans hT'C
          have h2 := ((hX D).mp (hG D hD)).1
          by_cases hDT : D ≤ T
          · simp only [ψ, if_pos hDT] at hle ⊢
            have h2' : 2 ≤ (sw u v D).card := by rw [card_sw]; exact h2
            have hsT : sw u v D ≤ T :=
              (hS _ h2' ⟨C, hCR, hle⟩).mpr ((sw_le_sw u v).mpr hDT)
            have := hinv _ h2' ⟨C, hCR, hle⟩ hsT
            rw [sw_sw] at this
            exact this.symm
          · simp only [ψ, if_neg hDT, id]
        rw [e] at h
        exact h
  have hb : (nonunit x.blocks).map ψ = nonunit y.blocks := by
    have hRn : (nonunit R).map ψ = nonunit R := by
      conv_rhs => rw [← Multiset.map_id (nonunit R)]
      exact Multiset.map_congr rfl (fun B hB => hR B (Multiset.mem_filter.mp hB).2
        ⟨B, Multiset.mem_of_mem_filter hB, le_rfl⟩)
    have hψT : ψ T = sw u v T := by simp only [ψ, if_pos le_rfl]
    rw [hx, hy, nonunit_cons, nonunit_cons, card_sw]
    split_ifs
    · rw [Multiset.map_cons, hRn, hψT]
    · exact hRn
  obtain ⟨Θ, -⟩ := theoremI x y ψ φ hψ hφ hφψ hψφ ha hb
  exact ⟨Θ⟩

end ruleR3

end OMA.S_oeis_a369713

/-! ### Theorem I, necessity: an isomorphism acting on non-unit blocks by `ψ` forces (a) and (b) -/

namespace OMA.S_oeis_a369713

section theoremIconverse

variable {α β : Type*}

theorem pack_singleton_iff (G : Multiset (Multiset α)) (T : Multiset α) :
    Pack G {T} ↔ G.sum ≤ T := by
  constructor
  · intro h
    simpa using h.sum_le
  · intro h
    exact ⟨{G}, by simp, by
      rw [← Multiset.cons_zero, ← Multiset.cons_zero]
      exact Multiset.Rel.cons h Multiset.Rel.zero⟩

/-- A monomial of `M(x)` alone is an element of `[0̂,x]`. -/
theorem exists_single_le [DecidableEq α] {s : Multiset α} (x : MultisetPartition s)
    {T : Multiset α} (hT : InM x T) :
    ∃ z : MultisetPartition s, z ≤ x ∧ nonunit z.blocks = {T} := by
  obtain ⟨h2, B, hB, hTB⟩ := hT
  have hB2 : 2 ≤ B.card := h2.trans (Multiset.card_le_card hTB)
  have hBn : B ∈ nonunit x.blocks := Multiset.mem_filter.mpr ⟨hB, hB2⟩
  have hN : ∀ E ∈ ({T} : Multiset (Multiset α)), 2 ≤ E.card := by simpa using h2
  have hs : ({T} : Multiset (Multiset α)).sum ≤ s := by
    simpa using hTB.trans (le_of_mem_blocks x hB)
  refine ⟨ofNonunit s {T} hN hs, ?_, nonunit_ofNonunit _ _ _ _⟩
  rw [le_iff_pack, nonunit_ofNonunit]
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hBn
  refine ⟨{T} ::ₘ rest.map (fun _ => 0), by simp, ?_⟩
  rw [hrest]
  refine Multiset.Rel.cons (by simpa using hTB) ?_
  rw [Multiset.rel_map_left]
  exact Multiset.rel_refl_of_refl_on (fun E _ => by simp)

/-- Under `G.sum ≤ T` with `T ∈ M(x)`, the multiset `G` (of non-unit monomials) is an element of
`[0̂,x]` below the element `{T}`. -/
theorem exists_group_le [DecidableEq α] {s : Multiset α} (x : MultisetPartition s)
    {T : Multiset α} (hT : InM x T) {G : Multiset (Multiset α)} (hG2 : ∀ D ∈ G, 2 ≤ D.card)
    (hGT : G.sum ≤ T) :
    ∃ zG zT : MultisetPartition s, zG ≤ zT ∧ zT ≤ x ∧ nonunit zG.blocks = G ∧
      nonunit zT.blocks = {T} := by
  obtain ⟨zT, hzT, hnT⟩ := exists_single_le x hT
  have hs : G.sum ≤ s := hGT.trans (by
    have := nonunit_sum_le zT
    rwa [hnT, Multiset.sum_singleton] at this)
  refine ⟨ofNonunit s G hG2 hs, zT, ?_, hzT, nonunit_ofNonunit _ _ _ _, hnT⟩
  rw [le_iff_pack, nonunit_ofNonunit, hnT, pack_singleton_iff]
  exact hGT

/-- **Theorem I, necessity** (ANS-259): if an isomorphism `[0̂,x] ≅ [0̂,y]` acts on non-unit blocks
by a map `ψ` that is injective on `M(x)`, then `ψ` satisfies the sum condition (a) and (b). -/
theorem theoremI_converse [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hinj : Set.InjOn ψ {D | InM x D})
    (Θ : Set.Iic x ≃o Set.Iic y)
    (hΘ : ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ) :
    (∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) ∧ (nonunit x.blocks).map ψ = nonunit y.blocks := by
  classical
  have hΘ' : ∀ w, (nonunit (Θ.symm w).1.blocks).map ψ = nonunit w.1.blocks := by
    intro w
    have := hΘ (Θ.symm w)
    rw [Θ.apply_symm_apply] at this
    exact this.symm
  let g := Function.invFunOn ψ {D | InM x D}
  have hg : ∀ D, InM x D → g (ψ D) = D := fun D hD => hinj.leftInvOn_invFunOn hD
  -- multisets of monomials of `M(x)` are determined by their images
  have hmapinj : ∀ G G' : Multiset (Multiset α), (∀ D ∈ G, InM x D) → (∀ D ∈ G', InM x D) →
      G.map ψ = G'.map ψ → G = G' := by
    intro G G' hG hG' h
    have e1 : (G.map ψ).map g = G := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id G]
      exact Multiset.map_congr rfl (fun D hD => hg D (hG D hD))
    have e2 : (G'.map ψ).map g = G' := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id G']
      exact Multiset.map_congr rfl (fun D hD => hg D (hG' D hD))
    rw [← e1, ← e2, h]
  refine ⟨fun T hT G hG => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨zG, zT, hGT, hTx, hnG, hnT⟩ := exists_group_le x hT (fun D hD => (hG D hD).1) h
    have hle : Θ ⟨zG, hGT.trans hTx⟩ ≤ Θ ⟨zT, hTx⟩ := Θ.monotone hGT
    have := (le_iff_pack _ _).mp (show (Θ ⟨zG, hGT.trans hTx⟩).1 ≤ (Θ ⟨zT, hTx⟩).1 from hle)
    rw [hΘ, hΘ] at this
    simp only [hnG, hnT, Multiset.map_singleton] at this
    exact (pack_singleton_iff _ _).mp this
  · have hψT := hψ T hT
    obtain ⟨wG, wT, hGT, hTy, hnG, hnT⟩ := exists_group_le y hψT (fun E hE => by
      obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
      exact (hψ D (hG D hD)).1) h
    have hle : Θ.symm ⟨wG, hGT.trans hTy⟩ ≤ Θ.symm ⟨wT, hTy⟩ := Θ.symm.monotone hGT
    have eT := hΘ' ⟨wT, hTy⟩
    have eG := hΘ' ⟨wG, hGT.trans hTy⟩
    simp only [hnT, hnG] at eT eG
    have hinM : ∀ (z : Set.Iic x), ∀ D ∈ nonunit z.1.blocks, InM x D :=
      fun z D hD => inM_of_le z.2 hD
    have nT : nonunit (Θ.symm ⟨wT, hTy⟩).1.blocks = {T} :=
      hmapinj _ _ (hinM _) (fun D hD => by simp at hD; rw [hD]; exact hT)
        (by rw [eT, Multiset.map_singleton])
    have nG : nonunit (Θ.symm ⟨wG, hGT.trans hTy⟩).1.blocks = G :=
      hmapinj _ _ (hinM _) hG eG
    have := (le_iff_pack _ _).mp
      (show (Θ.symm ⟨wG, hGT.trans hTy⟩).1 ≤ (Θ.symm ⟨wT, hTy⟩).1 from hle)
    rw [nT, nG] at this
    exact (pack_singleton_iff _ _).mp this
  · have htop : Θ ⟨x, Set.mem_Iic.mpr le_rfl⟩ = ⟨y, Set.mem_Iic.mpr le_rfl⟩ := by
      apply le_antisymm (Θ ⟨x, _⟩).2
      have : Θ.symm ⟨y, Set.mem_Iic.mpr le_rfl⟩ ≤ ⟨x, Set.mem_Iic.mpr le_rfl⟩ :=
        (Θ.symm ⟨y, _⟩).2
      have := Θ.monotone this
      rwa [Θ.apply_symm_apply] at this
    have := hΘ ⟨x, Set.mem_Iic.mpr le_rfl⟩
    rw [htop] at this
    exact this.symm

end theoremIconverse

end OMA.S_oeis_a369713

/-! ### The lower interval of a single coatom `{q, B/q}` of `V_B` is `V_{B/q}` (step of theorem C) -/

namespace OMA.S_oeis_a369713

section coatom

variable {α : Type*}

/-- The one-block element `1̂` of `V_t`. -/
def oneBlock (t : Multiset α) (ht : t ≠ 0) : MultisetPartition t :=
  ⟨{t}, by simp, by simpa using ht⟩

theorem le_oneBlock {t : Multiset α} (ht : t ≠ 0) (P : MultisetPartition t) :
    P ≤ oneBlock t ht :=
  ⟨{P.blocks}, by simp, by simp [oneBlock, P.sum_blocks]⟩

/-- `[0̂, 1̂] = V_t`. -/
def iicOneBlockIso (t : Multiset α) (ht : t ≠ 0) :
    Set.Iic (oneBlock t ht) ≃o MultisetPartition t :=
  (OrderIso.setCongr (Set.Iic (oneBlock t ht)) Set.univ
    (Set.eq_univ_of_forall (fun P => le_oneBlock ht P))).trans (OrderIso.Set.univ)

/-- The coatom `{q, B/q}` of `V_B` that splits off one element `q`. -/
def coatomSplit [DecidableEq α] (B : Multiset α) (q : α) (hq : q ∈ B) (h2 : 2 ≤ B.card) :
    MultisetPartition B :=
  ⟨{{q}, B.erase q}, by simp [Multiset.singleton_add, Multiset.cons_erase hq], by
    intro D hD
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact Multiset.singleton_ne_zero q
    · intro h0
      have := Multiset.card_erase_of_mem hq
      rw [h0] at this
      simp at this
      omega⟩

/-- (Step of theorem C, ANS-261) `↓{q, B/q} ≅ V_{B/q}` when `|B| ≥ 3`. -/
theorem coatomSplit_lower_interval [DecidableEq α] (B : Multiset α) (q : α) (hq : q ∈ B)
    (h3 : 3 ≤ B.card) :
    Nonempty (Set.Iic (coatomSplit B q hq (by omega)) ≃o
      MultisetPartition (B.erase q)) := by
  have hc : (B.erase q).card + 1 = B.card := by
    rw [Multiset.card_erase_of_mem hq]
    exact Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.mpr ⟨q, hq⟩)
  have hne : B.erase q ≠ 0 := by
    intro h0
    rw [h0] at hc
    simp at hc
    omega
  have hnu : nonunit (coatomSplit B q hq (by omega)).blocks = nonunit (oneBlock _ hne).blocks := by
    show Multiset.filter _ ({{q}, B.erase q} : Multiset (Multiset α)) =
      Multiset.filter _ ({B.erase q} : Multiset (Multiset α))
    rw [Multiset.insert_eq_cons,
      Multiset.filter_cons_of_neg (p := fun D : Multiset α => 2 ≤ D.card) _
        (show ¬ 2 ≤ ({q} : Multiset α).card by simp)]
  obtain ⟨Θ, -⟩ := iic_iso_of_nonunit_eq _ _ hnu
  exact ⟨Θ.trans (iicOneBlockIso _ hne)⟩

end coatom

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.covBy_iff_split
#print axioms OMA.S_oeis_a369713.covBy_iff_card
#print axioms OMA.S_oeis_a369713.eq_of_lowerCovers_eq
#print axioms OMA.S_oeis_a369713.eq_of_lowerCoverSet_eq
#print axioms OMA.S_oeis_a369713.iic_iso_val_eq
#print axioms OMA.S_oeis_a369713.eq_of_iic_iso_fix_simple
#print axioms OMA.S_oeis_a369713.iic_aut_eq_refl
#print axioms OMA.S_oeis_a369713.iic_iso_ext_of_simple
#print axioms OMA.S_oeis_a369713.simple_lowerCover_form
#print axioms OMA.S_oeis_a369713.simple_lowerCover_unique
#print axioms OMA.S_oeis_a369713.le_iff_pack
#print axioms OMA.S_oeis_a369713.eq_of_nonunit_eq
#print axioms OMA.S_oeis_a369713.theoremI
#print axioms OMA.S_oeis_a369713.condA_of_card_le_three
#print axioms OMA.S_oeis_a369713.theoremI3
#print axioms OMA.S_oeis_a369713.family3_iso
#print axioms OMA.S_oeis_a369713.family3_iso_k
#print axioms OMA.S_oeis_a369713.iic_iso_of_nonunit_eq
#print axioms OMA.S_oeis_a369713.iic_iso_nonunit_eq
#print axioms OMA.S_oeis_a369713.lowerCovers_eq_simple_counterexample
#print axioms OMA.S_oeis_a369713.ruleR3
#print axioms OMA.S_oeis_a369713.theoremI_converse
#print axioms OMA.S_oeis_a369713.coatomSplit_lower_interval

/-! ## Gluing (ANS-263): the group swap R3G, the counterexample to conjecture A′, theorem G

New material after `IntervalRigidity.lean`. -/

namespace OMA.S_oeis_a369713

section ruleR3G

variable {α : Type*} [DecidableEq α]

/-- `D` divides some block of `S`. -/
def DivSome (S : Multiset (Multiset α)) (D : Multiset α) : Prop := ∃ B ∈ S, D ≤ B

instance (S : Multiset (Multiset α)) : DecidablePred (DivSome S) :=
  fun _ => Multiset.decidableExistsMultiset

omit [DecidableEq α] in
theorem inM_add_iff {s : Multiset α} {x : MultisetPartition s} {S R : Multiset (Multiset α)}
    (hx : x.blocks = S + R) (D : Multiset α) :
    InM x D ↔ 2 ≤ D.card ∧ (DivSome S D ∨ DivSome R D) := by
  unfold InM DivSome
  rw [hx]
  simp only [Multiset.mem_add]
  constructor
  · rintro ⟨h2, B, hB | hB, hDB⟩
    · exact ⟨h2, Or.inl ⟨B, hB, hDB⟩⟩
    · exact ⟨h2, Or.inr ⟨B, hB, hDB⟩⟩
  · rintro ⟨h2, ⟨B, hB, hDB⟩ | ⟨B, hB, hDB⟩⟩
    · exact ⟨h2, B, Or.inl hB, hDB⟩
    · exact ⟨h2, B, Or.inr hB, hDB⟩

theorem divSome_map_sw (u v : α) (S : Multiset (Multiset α)) (D : Multiset α) :
    DivSome (S.map (sw u v)) D ↔ DivSome S (sw u v D) := by
  unfold DivSome
  constructor
  · rintro ⟨B, hB, hDB⟩
    obtain ⟨B0, hB0, rfl⟩ := Multiset.mem_map.mp hB
    refine ⟨B0, hB0, ?_⟩
    rw [← sw_sw u v B0]
    exact (sw_le_sw u v).mpr hDB
  · rintro ⟨B, hB, hDB⟩
    refine ⟨sw u v B, Multiset.mem_map_of_mem _ hB, ?_⟩
    rw [← sw_sw u v D]
    exact (sw_le_sw u v).mpr hDB

/-- **Rule R3G of ANS-263** (group swap): `x = S + R`, `y = sw(S) + R`, where the colours `u, v` are
swapped in every block of `S` simultaneously. If the non-unit monomials dividing a block of `S` and a
block of `R` are the same before and after the swap (`hS`) and are invariant under the swap
(`hinv`), then `[0̂,x] ≅ [0̂,y]`, induced by `ψ` = swap on `M(S)`, identity on `M(R)`. -/
theorem ruleR3G {s s' : Multiset α} (x : MultisetPartition s) (y : MultisetPartition s')
    (u v : α) (S R : Multiset (Multiset α))
    (hx : x.blocks = S + R) (hy : y.blocks = S.map (sw u v) + R)
    (hS : ∀ D, 2 ≤ D.card → DivSome R D → (DivSome S D ↔ DivSome (S.map (sw u v)) D))
    (hinv : ∀ D, 2 ≤ D.card → DivSome R D → DivSome S D → sw u v D = D) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks =
      (nonunit z.1.blocks).map (fun D => if DivSome S D then sw u v D else D) := by
  classical
  set S' := S.map (sw u v) with hS'
  let ψ : Multiset α → Multiset α := fun D => if DivSome S D then sw u v D else D
  let φ : Multiset α → Multiset α := fun E => if DivSome S' E then sw u v E else E
  have hX := inM_add_iff hx
  have hY := inM_add_iff hy
  -- `sw` exchanges `M(S)` and `M(S')`
  have k1 : ∀ D, DivSome S D → DivSome S' (sw u v D) := fun D h => by
    rw [hS', divSome_map_sw, sw_sw]; exact h
  have k2 : ∀ E, DivSome S' E → DivSome S (sw u v E) := fun E h => by
    rw [hS', divSome_map_sw] at h; exact h
  have F1 : ∀ D, InM x D → ¬ DivSome S D → DivSome R D ∧ ¬ DivSome S' D := by
    intro D hD hDT
    obtain ⟨h2, h | h⟩ := (hX D).mp hD
    · exact absurd h hDT
    · exact ⟨h, fun h' => hDT ((hS D h2 h).mpr h')⟩
  have F2 : ∀ E, InM y E → ¬ DivSome S' E → DivSome R E ∧ ¬ DivSome S E := by
    intro E hE hET
    obtain ⟨h2, h | h⟩ := (hY E).mp hE
    · exact absurd h hET
    · exact ⟨h, fun h' => hET ((hS E h2 h).mp h')⟩
  have hψ : ∀ D, InM x D → InM y (ψ D) := by
    intro D hD
    by_cases hDT : DivSome S D
    · simp only [ψ, if_pos hDT]
      exact (hY _).mpr ⟨by rw [card_sw]; exact ((hX D).mp hD).1, Or.inl (k1 D hDT)⟩
    · simp only [ψ, if_neg hDT]
      exact (hY _).mpr ⟨((hX D).mp hD).1, Or.inr (F1 D hD hDT).1⟩
  have hφ : ∀ E, InM y E → InM x (φ E) := by
    intro E hE
    by_cases hET : DivSome S' E
    · simp only [φ, if_pos hET]
      exact (hX _).mpr ⟨by rw [card_sw]; exact ((hY E).mp hE).1, Or.inl (k2 E hET)⟩
    · simp only [φ, if_neg hET]
      exact (hX _).mpr ⟨((hY E).mp hE).1, Or.inr (F2 E hE hET).1⟩
  have hφψ : ∀ D, InM x D → φ (ψ D) = D := by
    intro D hD
    by_cases hDT : DivSome S D
    · simp only [ψ, φ, if_pos hDT, if_pos (k1 D hDT), sw_sw]
    · simp only [ψ, φ, if_neg hDT, if_neg (F1 D hD hDT).2]
  have hψφ : ∀ E, InM y E → ψ (φ E) = E := by
    intro E hE
    by_cases hET : DivSome S' E
    · simp only [ψ, φ, if_pos hET, if_pos (k2 E hET), sw_sw]
    · simp only [ψ, φ, if_neg hET, if_neg (F2 E hE hET).2]
  have hR : ∀ D, 2 ≤ D.card → DivSome R D → ψ D = D := by
    intro D h2 hC
    by_cases hDT : DivSome S D
    · simp only [ψ, if_pos hDT]
      exact hinv D h2 hC hDT
    · simp only [ψ, if_neg hDT]
  have ha : ∀ T', InM x T' → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T' ↔ (G.map ψ).sum ≤ ψ T') := by
    intro T' hT' G hG
    by_cases hT'T : DivSome S T'
    · obtain ⟨B, hBS, hT'B⟩ := hT'T
      have hψT' : ψ T' = sw u v T' := if_pos (⟨B, hBS, hT'B⟩ : DivSome S T')
      rw [hψT']
      constructor
      · intro h
        have e : G.map ψ = G.map (sw u v) := Multiset.map_congr rfl (fun D hD => by
          have : DivSome S D := ⟨B, hBS, ((Multiset.le_sum_of_mem hD).trans h).trans hT'B⟩
          simp only [ψ, if_pos this])
        rw [e, sum_map_sw]
        exact (sw_le_sw u v).mpr h
      · intro h
        have hall : ∀ D ∈ G, DivSome S D := by
          intro D hD
          by_contra hDT
          have h1 : ψ D ≤ sw u v B :=
            ((Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ψ hD)).trans h).trans
              ((sw_le_sw u v).mpr hT'B)
          simp only [ψ, if_neg hDT] at h1
          exact (F1 D (hG D hD) hDT).2 ⟨sw u v B, Multiset.mem_map_of_mem _ hBS, h1⟩
        have e : G.map ψ = G.map (sw u v) := Multiset.map_congr rfl (fun D hD => by
          simp only [ψ, if_pos (hall D hD)])
        rw [e, sum_map_sw] at h
        exact (sw_le_sw u v).mp h
    · obtain ⟨⟨C, hCR, hT'C⟩, -⟩ := F1 T' hT' hT'T
      have hψT' : ψ T' = T' := by simp only [ψ, if_neg hT'T]
      rw [hψT']
      constructor
      · intro h
        have e : G.map ψ = G := by
          conv_rhs => rw [← Multiset.map_id G]
          exact Multiset.map_congr rfl (fun D hD => hR D ((hX D).mp (hG D hD)).1
            ⟨C, hCR, ((Multiset.le_sum_of_mem hD).trans h).trans hT'C⟩)
        rw [e]
        exact h
      · intro h
        have e : G.map ψ = G := by
          conv_rhs => rw [← Multiset.map_id G]
          refine Multiset.map_congr rfl (fun D hD => ?_)
          have hle : ψ D ≤ C :=
            ((Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ψ hD)).trans h).trans hT'C
          have h2 := ((hX D).mp (hG D hD)).1
          by_cases hDT : DivSome S D
          · simp only [ψ, if_pos hDT] at hle ⊢
            have h2' : 2 ≤ (sw u v D).card := by rw [card_sw]; exact h2
            have hsT : DivSome S (sw u v D) :=
              (hS _ h2' ⟨C, hCR, hle⟩).mpr (k1 D hDT)
            have := hinv _ h2' ⟨C, hCR, hle⟩ hsT
            rw [sw_sw] at this
            exact this.symm
          · simp only [ψ, if_neg hDT, id]
        rw [e] at h
        exact h
  have hb : (nonunit x.blocks).map ψ = nonunit y.blocks := by
    have hRn : (nonunit R).map ψ = nonunit R := by
      conv_rhs => rw [← Multiset.map_id (nonunit R)]
      exact Multiset.map_congr rfl (fun B hB => hR B (Multiset.mem_filter.mp hB).2
        ⟨B, Multiset.mem_of_mem_filter hB, le_rfl⟩)
    have hSn : (nonunit S).map ψ = nonunit S' := by
      have e1 : (nonunit S).map ψ = (nonunit S).map (sw u v) :=
        Multiset.map_congr rfl (fun B hB =>
          if_pos (⟨B, Multiset.mem_of_mem_filter hB, le_rfl⟩ : DivSome S B))
      rw [e1, hS']
      unfold nonunit
      rw [Multiset.filter_map]
      congr 1
      apply Multiset.filter_congr
      intro B _
      simp [card_sw]
    rw [hx, hy]
    unfold nonunit at hRn hSn ⊢
    rw [Multiset.filter_add, Multiset.filter_add, Multiset.map_add, hRn, hSn]
  exact theoremI x y ψ φ hψ hφ hφψ hψφ ha hb

end ruleR3G

/-! ### The counterexample of ANS-263, proposition 1 (i): `{c², b²c², ac, abc} ≅ {c², b²c², ab, abc}`

Colours `a, b, c = 0, 1, 2`. The isomorphism is R3G with `S = {ac, abc}` and the swap `b ↔ c`. -/

section cex

/-- `x = {c², b²c², ac, abc}`. -/
def cexXBlocks : Multiset (Multiset (Fin 3)) := {{2, 2}, {1, 1, 2, 2}, {0, 2}, {0, 1, 2}}
/-- `y = {c², b²c², ab, abc}`. -/
def cexYBlocks : Multiset (Multiset (Fin 3)) := {{2, 2}, {1, 1, 2, 2}, {0, 1}, {0, 1, 2}}

/-- The swapped group `S = {ac, abc}`. -/
def cexS : Multiset (Multiset (Fin 3)) := {{0, 2}, {0, 1, 2}}
/-- The rest `R = {c², b²c²}`. -/
def cexR : Multiset (Multiset (Fin 3)) := {{2, 2}, {1, 1, 2, 2}}

theorem cexX_ne_zero : ∀ D ∈ cexXBlocks, D ≠ 0 := by decide
theorem cexY_ne_zero : ∀ D ∈ cexYBlocks, D ≠ 0 := by decide

/-- `x` as an element of `V_s`, `s` the sum of its blocks. -/
def cexX : MultisetPartition cexXBlocks.sum := ofBlocks _ cexX_ne_zero
/-- `y` as an element of `V_{s'}`, `s'` the sum of its blocks. -/
def cexY : MultisetPartition cexYBlocks.sum := ofBlocks _ cexY_ne_zero

theorem cexX_split : cexXBlocks = cexS + cexR := by decide
theorem cexY_split : cexYBlocks = cexS.map (sw 1 2) + cexR := by decide

/-- A monomial dividing a block of `R` divides `b²c²`. -/
theorem cexR_div {D : Multiset (Fin 3)} (h : DivSome cexR D) :
    D ∈ Multiset.powerset ({1, 1, 2, 2} : Multiset (Fin 3)) := by
  obtain ⟨B, hB, hDB⟩ := h
  have hB' : B ≤ {1, 1, 2, 2} :=
    (show ∀ B ∈ cexR, B ≤ ({1, 1, 2, 2} : Multiset (Fin 3)) by decide) B hB
  exact Multiset.mem_powerset.mpr (hDB.trans hB')

theorem cex_hS : ∀ D ∈ Multiset.powerset ({1, 1, 2, 2} : Multiset (Fin 3)), 2 ≤ D.card →
    (DivSome cexS D ↔ DivSome (cexS.map (sw 1 2)) D) := by
  decide

theorem cex_hinv : ∀ D ∈ Multiset.powerset ({1, 1, 2, 2} : Multiset (Fin 3)), 2 ≤ D.card →
    DivSome cexS D → sw 1 2 D = D := by
  decide

/-- **ANS-263, proposition 1 (i)** (from R3G and theorem I, not by enumeration):
`[0̂, {c², b²c², ac, abc}] ≅ [0̂, {c², b²c², ab, abc}]`. -/
theorem cex_iso : Nonempty (Set.Iic cexX ≃o Set.Iic cexY) := by
  obtain ⟨Θ, -⟩ := ruleR3G cexX cexY 1 2 cexS cexR cexX_split cexY_split
    (fun D h2 hR => cex_hS D (cexR_div hR) h2)
    (fun D h2 hR hS => cex_hinv D (cexR_div hR) h2 hS)
  exact ⟨Θ⟩

end cex

end OMA.S_oeis_a369713

/-! ### ANS-263, proposition 1 (ii): the four rules do not connect `x` and `y`

The rules act on multisets of non-unit monomials (`x̄`), colours in `ℕ` (so that new colours are
available). `RuleStep` lists the rules of ANS-259 §2.7 as stated there: renaming of colours,
I₃, R3 (the second colour may be new), R2 (`u^k v^ε → {u², u^{k-1} v^ε}`, `k = 3, 4`), the product
rule `u²v ↔ {u², uv}` for an isolated `u²v`, and application of a rule to a union of connected
components. The generated equivalence relation is `Relation.EqvGen RuleStep`, so R2 and the product
rule are used in both directions. -/

namespace OMA.S_oeis_a369713

section fourRules

/-- `D` is a non-unit monomial dividing a block of `Z` (the set `M(Z)`). -/
def MZ (Z : Multiset (Multiset ℕ)) (D : Multiset ℕ) : Prop := 2 ≤ D.card ∧ DivSome Z D

/-- `Z` and `W` have no common non-unit divisor (different connected components). -/
def NoShare (Z W : Multiset (Multiset ℕ)) : Prop :=
  ∀ D : Multiset ℕ, 2 ≤ D.card → DivSome Z D → ¬ DivSome W D

/-- One application of a rule of ANS-259 §2.7 to `x̄`. -/
inductive RuleStep : Multiset (Multiset ℕ) → Multiset (Multiset ℕ) → Prop
  /-- Renaming of colours. -/
  | relabel (Z : Multiset (Multiset ℕ)) (g : Equiv.Perm ℕ) :
      RuleStep Z (Z.map (Multiset.map g))
  /-- I₃: all blocks of degree `≤ 3`, isomorphic labelled divisibility posets. -/
  | i3 (Z W : Multiset (Multiset ℕ)) (ψ φ : Multiset ℕ → Multiset ℕ)
      (hZ : ∀ B ∈ Z, B.card ≤ 3) (hW : ∀ B ∈ W, B.card ≤ 3)
      (hψ : ∀ D, MZ Z D → MZ W (ψ D)) (hφ : ∀ E, MZ W E → MZ Z (φ E))
      (hφψ : ∀ D, MZ Z D → φ (ψ D) = D) (hψφ : ∀ E, MZ W E → ψ (φ E) = E)
      (hle : ∀ D T, MZ Z D → MZ Z T → (D ≤ T ↔ ψ D ≤ ψ T)) (hb : Z.map ψ = W) :
      RuleStep Z W
  /-- R3: swap `u ↔ v` inside one block `T`. -/
  | r3 (T : Multiset ℕ) (R : Multiset (Multiset ℕ)) (u v : ℕ)
      (hS : ∀ D, 2 ≤ D.card → DivSome R D → (D ≤ T ↔ D ≤ sw u v T))
      (hinv : ∀ D, 2 ≤ D.card → DivSome R D → D ≤ T → sw u v D = D) :
      RuleStep (T ::ₘ R) (sw u v T ::ₘ R)
  /-- R2: `u^k v^ε → {u², u^{k-1} v^ε}` (`k = 3, 4`, `ε ≤ 1`), all other blocks with `C_u ≤ 1`. -/
  | r2 (u v k e : ℕ) (R : Multiset (Multiset ℕ)) (hk : k = 3 ∨ k = 4) (he : e ≤ 1) (huv : u ≠ v)
      (hR : ∀ C ∈ R, C.count u ≤ 1) :
      RuleStep ((Multiset.replicate k u + Multiset.replicate e v) ::ₘ R)
        ({u, u} ::ₘ (Multiset.replicate (k - 1) u + Multiset.replicate e v) ::ₘ R)
  /-- The product rule `V(u²v) ≅ V(u²) × V(uv)` for a block `u²v` forming its own component. -/
  | prod (u v : ℕ) (R : Multiset (Multiset ℕ)) (huv : u ≠ v) (hiso : NoShare {{u, u, v}} R) :
      RuleStep ({u, u, v} ::ₘ R) ({u, u} ::ₘ {u, v} ::ₘ R)
  /-- Applying a rule to a union of components. -/
  | comp (Z1 W1 Z2 : Multiset (Multiset ℕ)) (h : RuleStep Z1 W1) (hZ : NoShare Z1 Z2)
      (hW : NoShare W1 Z2) : RuleStep (Z1 + Z2) (W1 + Z2)

/-- The relabellings of `x = {c², b²c², ac, abc}` (`p, q, r` play the roles of `c, b, a`). -/
def cexPat (p q r : ℕ) : Multiset (Multiset ℕ) :=
  {p, p} ::ₘ {q, q, p, p} ::ₘ {r, p} ::ₘ {{r, q, p}}

/-- `Z` is a renaming of `x`. -/
def CexOrb (Z : Multiset (Multiset ℕ)) : Prop :=
  ∃ p q r : ℕ, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Z = cexPat p q r

/-- `x = {c², b²c², ac, abc}` with `a, b, c = 0, 1, 2`. -/
def cexx : Multiset (Multiset ℕ) := {{2, 2}, {1, 1, 2, 2}, {0, 2}, {0, 1, 2}}
/-- `y = {c², b²c², ab, abc}` with `a, b, c = 0, 1, 2`. -/
def cexy : Multiset (Multiset ℕ) := {{2, 2}, {1, 1, 2, 2}, {0, 1}, {0, 1, 2}}

macro "cnt" : tactic => `(tactic| (simp only [Multiset.insert_eq_cons, Multiset.count_cons,
  Multiset.count_singleton, Multiset.count_zero, Multiset.count_add, Multiset.count_replicate,
  Multiset.card_cons, Multiset.card_singleton]
  <;> split_ifs <;> omega))

theorem count_sw (u v : ℕ) (D : Multiset ℕ) : (sw u v D).count u = D.count v := by
  have := Multiset.count_map_eq_count' (Equiv.swap u v) D (Equiv.injective _) v
  rw [Equiv.swap_apply_right] at this
  exact this

theorem sw_eq_self {u v : ℕ} {T : Multiset ℕ} (h : T.count u = T.count v) : sw u v T = T := by
  ext a
  have e : (sw u v T).count a = T.count (Equiv.swap u v a) := by
    have := Multiset.count_map_eq_count' (Equiv.swap u v) T (Equiv.injective _)
      (Equiv.swap u v a)
    rw [Equiv.swap_apply_self] at this
    exact this
  rw [e]
  by_cases hu : a = u
  · subst hu; rw [Equiv.swap_apply_left]; exact h.symm
  by_cases hv : a = v
  · subst hv; rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne hu hv]

theorem count_eq_of_sw_eq {u v : ℕ} {D : Multiset ℕ} (h : sw u v D = D) :
    D.count u = D.count v := by
  have := count_sw u v D
  rwa [h] at this

theorem mem_cexPat {p q r : ℕ} {E : Multiset ℕ} (h : E ∈ cexPat p q r) :
    E = {p, p} ∨ E = {q, q, p, p} ∨ E = {r, p} ∨ E = {r, q, p} := by
  simpa [cexPat] using h

theorem cexPat_count_le {p q r : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ E ∈ cexPat p q r, ∀ a, E.count a ≤ 2 := by
  intro E hE a
  rcases mem_cexPat hE with rfl | rfl | rfl | rfl <;> cnt

theorem ne_of_card_ne {E F : Multiset ℕ} (h : E.card ≠ F.card) : E ≠ F := fun e => h (by rw [e])

theorem ne_of_count_ne {E F : Multiset ℕ} (a : ℕ) (h : E.count a ≠ F.count a) : E ≠ F :=
  fun e => h (by rw [e])

/-- Any other block of `T ::ₘ R` lies in `R`. -/
theorem mem_rest {T E : Multiset ℕ} {R Z : Multiset (Multiset ℕ)} (hZ : T ::ₘ R = Z) (hE : E ∈ Z)
    (hne : E ≠ T) : E ∈ R := by
  rw [← hZ] at hE
  rcases Multiset.mem_cons.mp hE with h | h
  · exact absurd h hne
  · exact h

/-- The core of the R3 case: in a renaming of `x`, the invariance of the shared monomials forces
`T_u = T_v`, so the swap does not change `T`. -/
theorem r3_core {p q r : ℕ} (_hpq : p ≠ q) (_hpr : p ≠ r) (hqr : q ≠ r) {T : Multiset ℕ}
    {R : Multiset (Multiset ℕ)} (hZ : T ::ₘ R = cexPat p q r) {u v : ℕ}
    (hinv : ∀ D, 2 ≤ D.card → DivSome R D → D ≤ T → sw u v D = D) : sw u v T = T := by
  have hT : T ∈ cexPat p q r := by rw [← hZ]; exact Multiset.mem_cons_self _ _
  have mA : ({p, p} : Multiset ℕ) ∈ cexPat p q r := by simp [cexPat]
  have mB : ({q, q, p, p} : Multiset ℕ) ∈ cexPat p q r := by simp [cexPat]
  have mC : ({r, p} : Multiset ℕ) ∈ cexPat p q r := by simp [cexPat]
  have mD : ({r, q, p} : Multiset ℕ) ∈ cexPat p q r := by simp [cexPat]
  apply sw_eq_self
  rcases mem_cexPat hT with rfl | rfl | rfl | rfl
  · -- `T = c²`, shared with `b²c²`
    have hR : ({q, q, p, p} : Multiset ℕ) ∈ R := mem_rest hZ mB (ne_of_card_ne (by simp))
    exact count_eq_of_sw_eq (hinv _ (by simp) ⟨_, hR, Multiset.le_iff_count.mpr (fun a => by cnt)⟩
      le_rfl)
  · -- `T = b²c²`, shares `c²` and `bc`
    have hA : ({p, p} : Multiset ℕ) ∈ R := mem_rest hZ mA (ne_of_card_ne (by simp))
    have hD : ({r, q, p} : Multiset ℕ) ∈ R := mem_rest hZ mD (ne_of_card_ne (by simp))
    have h1 := count_eq_of_sw_eq (hinv {q, p} (by simp)
      ⟨_, hD, Multiset.le_iff_count.mpr (fun a => by cnt)⟩
      (Multiset.le_iff_count.mpr (fun a => by cnt)))
    have h2 := count_eq_of_sw_eq (hinv {p, p} (by simp) ⟨_, hA, le_rfl⟩
      (Multiset.le_iff_count.mpr (fun a => by cnt)))
    revert h1 h2
    cnt
  · -- `T = ac`, shared with `abc`
    have hD : ({r, q, p} : Multiset ℕ) ∈ R := mem_rest hZ mD (ne_of_card_ne (by simp))
    exact count_eq_of_sw_eq (hinv _ (by simp) ⟨_, hD, Multiset.le_iff_count.mpr (fun a => by cnt)⟩
      le_rfl)
  · -- `T = abc`, shares `bc` and `ac`
    have hB : ({q, q, p, p} : Multiset ℕ) ∈ R := mem_rest hZ mB (ne_of_card_ne (by simp))
    have hC : ({r, p} : Multiset ℕ) ∈ R := mem_rest hZ mC (ne_of_card_ne (by simp))
    have h1 := count_eq_of_sw_eq (hinv {q, p} (by simp)
      ⟨_, hB, Multiset.le_iff_count.mpr (fun a => by cnt)⟩
      (Multiset.le_iff_count.mpr (fun a => by cnt)))
    have h2 := count_eq_of_sw_eq (hinv {r, p} (by simp) ⟨_, hC, le_rfl⟩
      (Multiset.le_iff_count.mpr (fun a => by cnt)))
    revert h1 h2
    cnt

/-- `x` is connected: a splitting into two parts without common non-unit divisors is trivial. -/
theorem cexPat_connected {p q r : ℕ} {Z1 Z2 : Multiset (Multiset ℕ)}
    (h : Z1 + Z2 = cexPat p q r) (hns : NoShare Z1 Z2) : Z1 = 0 ∨ Z2 = 0 := by
  have side : ∀ E ∈ cexPat p q r, E ∈ Z1 ∨ E ∈ Z2 := fun E hE => by
    rw [← h] at hE; exact Multiset.mem_add.mp hE
  -- a common non-unit divisor keeps two blocks on the same side
  have link : ∀ E F M : Multiset ℕ, E ∈ cexPat p q r → F ∈ cexPat p q r → 2 ≤ M.card → M ≤ E →
      M ≤ F → (E ∈ Z1 ↔ F ∈ Z1) := by
    intro E F M hE hF hM hME hMF
    constructor
    · intro h1
      rcases side F hF with h2 | h2
      · exact h2
      · exact absurd ⟨F, h2, hMF⟩ (hns M hM ⟨E, h1, hME⟩)
    · intro h1
      rcases side E hE with h2 | h2
      · exact h2
      · exact absurd ⟨E, h2, hME⟩ (hns M hM ⟨F, h1, hMF⟩)
  have mA : ({p, p} : Multiset ℕ) ∈ cexPat p q r := by simp [cexPat]
  have mB : ({q, q, p, p} : Multiset ℕ) ∈ cexPat p q r := by simp [cexPat]
  have mC : ({r, p} : Multiset ℕ) ∈ cexPat p q r := by simp [cexPat]
  have mD : ({r, q, p} : Multiset ℕ) ∈ cexPat p q r := by simp [cexPat]
  have lAB := link _ _ {p, p} mA mB (by simp) le_rfl (Multiset.le_iff_count.mpr (fun a => by cnt))
  have lBD := link _ _ {q, p} mB mD (by simp) (Multiset.le_iff_count.mpr (fun a => by cnt))
    (Multiset.le_iff_count.mpr (fun a => by cnt))
  have lCD := link _ _ {r, p} mC mD (by simp) le_rfl (Multiset.le_iff_count.mpr (fun a => by cnt))
  have card2 : ∀ E ∈ cexPat p q r, 2 ≤ E.card := by
    intro E hE
    rcases mem_cexPat hE with rfl | rfl | rfl | rfl <;> simp
  by_cases hA : ({p, p} : Multiset ℕ) ∈ Z1
  · right
    apply Multiset.eq_zero_of_forall_notMem
    intro E hE2
    have hE : E ∈ cexPat p q r := by rw [← h]; exact Multiset.mem_add.mpr (Or.inr hE2)
    have hE1 : E ∈ Z1 := by
      rcases mem_cexPat hE with rfl | rfl | rfl | rfl
      · exact hA
      · exact lAB.mp hA
      · exact lCD.mpr (lBD.mp (lAB.mp hA))
      · exact lBD.mp (lAB.mp hA)
    exact hns E (card2 E hE) ⟨E, hE1, le_rfl⟩ ⟨E, hE2, le_rfl⟩
  · left
    apply Multiset.eq_zero_of_forall_notMem
    intro E hE1
    have hE : E ∈ cexPat p q r := by rw [← h]; exact Multiset.mem_add.mpr (Or.inl hE1)
    have hA2 : ({p, p} : Multiset ℕ) ∈ Z2 := (side _ mA).resolve_left hA
    have hE2 : E ∈ Z2 := by
      have notin : E ∉ Z1 := by
        rcases mem_cexPat hE with rfl | rfl | rfl | rfl
        · exact hA
        · exact fun h' => hA (lAB.mpr h')
        · exact fun h' => hA (lAB.mpr (lBD.mpr (lCD.mp h')))
        · exact fun h' => hA (lAB.mpr (lBD.mpr h'))
      exact absurd hE1 notin
    exact hns E (card2 E hE) ⟨E, hE1, le_rfl⟩ ⟨E, hE2, le_rfl⟩

theorem ruleStep_zero {Z W : Multiset (Multiset ℕ)} (h : RuleStep Z W) : Z = 0 ↔ W = 0 := by
  induction h with
  | relabel Z g => simp
  | i3 Z W ψ φ _ _ _ _ _ _ _ hb => rw [← hb]; simp
  | r3 T R u v _ _ => simp
  | r2 u v k e R _ _ _ _ => simp
  | prod u v R _ _ => simp
  | comp Z1 W1 Z2 _ _ _ ih => simp only [add_eq_zero]; rw [ih]

theorem cexOrb_relabel {Z : Multiset (Multiset ℕ)} (h : CexOrb Z) (g : Equiv.Perm ℕ) :
    CexOrb (Z.map (Multiset.map g)) := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := h
  refine ⟨g p, g q, g r, g.injective.ne hpq, g.injective.ne hpr, g.injective.ne hqr, ?_⟩
  simp [cexPat]

theorem cexOrb_card4 {Z : Multiset (Multiset ℕ)} (h : CexOrb Z) : ∃ B ∈ Z, B.card = 4 := by
  obtain ⟨p, q, r, -, -, -, rfl⟩ := h
  exact ⟨{q, q, p, p}, by simp [cexPat], by simp⟩

/-- `{u,u}` in a renaming of `x` is the block `c²`. -/
theorem uu_mem_cexPat {p q r u : ℕ} (_hpq : p ≠ q) (_hpr : p ≠ r) (_hqr : q ≠ r)
    (h : ({u, u} : Multiset ℕ) ∈ cexPat p q r) : u = p := by
  rcases mem_cexPat h with e | e | e | e
  · have := congrArg (Multiset.count u) e
    revert this; cnt
  · exact absurd e (ne_of_card_ne (by simp))
  · have := congrArg (Multiset.count u) e
    revert this; cnt
  · exact absurd e (ne_of_card_ne (by simp))

theorem cexPat_nodup {p q r : ℕ} (_hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (cexPat p q r).Nodup := by
  unfold cexPat
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or,
    Multiset.nodup_singleton, and_true]
  refine ⟨⟨ne_of_card_ne (by simp), ne_of_count_ne r (by cnt), ne_of_card_ne (by simp)⟩,
    ⟨ne_of_card_ne (by simp), ne_of_card_ne (by simp)⟩, ne_of_card_ne (by simp)⟩

/-- Every rule step keeps `CexOrb` (in both directions). -/
theorem ruleStep_cexOrb {Z W : Multiset (Multiset ℕ)} (h : RuleStep Z W) :
    CexOrb Z ↔ CexOrb W := by
  induction h with
  | relabel Z g =>
    refine ⟨fun hZ => cexOrb_relabel hZ g, fun hW => ?_⟩
    have := cexOrb_relabel hW g.symm
    have e : (Z.map (Multiset.map g)).map (Multiset.map g.symm) = Z := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id Z]
      exact Multiset.map_congr rfl (fun D _ => by simp [Multiset.map_map])
    rwa [e] at this
  | i3 Z W ψ φ hZ hW _ _ _ _ _ _ =>
    constructor
    · intro hO
      obtain ⟨B, hB, h4⟩ := cexOrb_card4 hO
      have := hZ B hB; omega
    · intro hO
      obtain ⟨B, hB, h4⟩ := cexOrb_card4 hO
      have := hW B hB; omega
  | r3 T R u v hS hinv =>
    constructor
    · rintro ⟨p, q, r, hpq, hpr, hqr, hZ⟩
      rw [r3_core hpq hpr hqr hZ hinv]
      exact ⟨p, q, r, hpq, hpr, hqr, hZ⟩
    · rintro ⟨p, q, r, hpq, hpr, hqr, hW⟩
      have hinv' : ∀ D, 2 ≤ D.card → DivSome R D → D ≤ sw u v T → sw u v D = D :=
        fun D h2 hR hD => hinv D h2 hR ((hS D h2 hR).mpr hD)
      have e := r3_core hpq hpr hqr hW hinv'
      rw [sw_sw] at e
      exact ⟨p, q, r, hpq, hpr, hqr, by rw [e]; exact hW⟩
  | r2 u v k e R hk he huv hR =>
    constructor
    · rintro ⟨p, q, r, hpq, hpr, hqr, hZ⟩
      have hT : (Multiset.replicate k u + Multiset.replicate e v) ∈ cexPat p q r := by
        rw [← hZ]; exact Multiset.mem_cons_self _ _
      have := cexPat_count_le hpq hpr hqr _ hT u
      simp only [Multiset.count_add, Multiset.count_replicate_self] at this
      omega
    · rintro ⟨p, q, r, hpq, hpr, hqr, hW⟩
      exfalso
      have hA : ({u, u} : Multiset ℕ) ∈ cexPat p q r := by
        rw [← hW]; exact Multiset.mem_cons_self _ _
      have hup := uu_mem_cexPat hpq hpr hqr hA
      subst hup
      set T' := Multiset.replicate (k - 1) u + Multiset.replicate e v with hT'
      have hT : T' ∈ cexPat u q r := by rw [← hW]; simp
      have hcu : T'.count u = k - 1 := by
        rw [hT', Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_replicate, if_neg (Ne.symm huv)]
        simp
      have hcard : T'.card = k - 1 + e := by simp [hT']
      rcases mem_cexPat hT with e1 | e1 | e1 | e1
      · -- `T' = c²`: then `c²` occurs twice
        have hnd := cexPat_nodup hpq hpr hqr
        rw [← hW, e1] at hnd
        simp at hnd
      · have h1 := congrArg Multiset.card e1
        have h2 := congrArg (Multiset.count u) e1
        rw [hcard] at h1
        rw [hcu] at h2
        revert h1 h2
        cnt
      · have h2 := congrArg (Multiset.count u) e1
        rw [hcu] at h2
        revert h2
        rcases hk with rfl | rfl <;> cnt
      · have h2 := congrArg (Multiset.count u) e1
        rw [hcu] at h2
        revert h2
        rcases hk with rfl | rfl <;> cnt
  | prod u v R huv hiso =>
    constructor
    · rintro ⟨p, q, r, hpq, hpr, hqr, hZ⟩
      have hT : ({u, u, v} : Multiset ℕ) ∈ cexPat p q r := by
        rw [← hZ]; exact Multiset.mem_cons_self _ _
      exfalso
      rcases mem_cexPat hT with e1 | e1 | e1 | e1
      · exact absurd e1 (ne_of_card_ne (by simp))
      · exact absurd e1 (ne_of_card_ne (by simp))
      · exact absurd e1 (ne_of_card_ne (by simp))
      · have := congrArg (Multiset.count u) e1
        revert this; cnt
    · rintro ⟨p, q, r, hpq, hpr, hqr, hW⟩
      exfalso
      have hA : ({u, u} : Multiset ℕ) ∈ cexPat p q r := by
        rw [← hW]; exact Multiset.mem_cons_self _ _
      have hup := uu_mem_cexPat hpq hpr hqr hA
      subst hup
      have hB : ({q, q, u, u} : Multiset ℕ) ∈ R := by
        have hB0 : ({q, q, u, u} : Multiset ℕ) ∈ cexPat u q r := by simp [cexPat]
        rw [← hW] at hB0
        rcases Multiset.mem_cons.mp hB0 with e1 | hB0
        · exact absurd e1 (ne_of_card_ne (by simp))
        rcases Multiset.mem_cons.mp hB0 with e1 | hB0
        · exact absurd e1 (ne_of_card_ne (by simp))
        exact hB0
      exact hiso {u, u} (by simp)
        ⟨{u, u, v}, by simp, Multiset.le_iff_count.mpr (fun a => by cnt)⟩
        ⟨_, hB, Multiset.le_iff_count.mpr (fun a => by cnt)⟩
  | comp Z1 W1 Z2 hstep hZ hW ih =>
    constructor
    · rintro ⟨p, q, r, hpq, hpr, hqr, h⟩
      rcases cexPat_connected h hZ with h0 | h0
      · subst h0
        rw [(ruleStep_zero hstep).mp rfl]
        exact ⟨p, q, r, hpq, hpr, hqr, h⟩
      · subst h0
        simp only [add_zero] at h ⊢
        exact ih.mp ⟨p, q, r, hpq, hpr, hqr, h⟩
    · rintro ⟨p, q, r, hpq, hpr, hqr, h⟩
      rcases cexPat_connected h hW with h0 | h0
      · subst h0
        rw [(ruleStep_zero hstep).mpr rfl]
        exact ⟨p, q, r, hpq, hpr, hqr, h⟩
      · subst h0
        simp only [add_zero] at h ⊢
        exact ih.mpr ⟨p, q, r, hpq, hpr, hqr, h⟩

theorem cexOrb_cexx : CexOrb cexx := ⟨2, 1, 0, by decide, by decide, by decide, by decide⟩

theorem not_cexOrb_cexy : ¬ CexOrb cexy := by
  rintro ⟨p, q, r, hpq, hpr, hqr, h⟩
  have h01 : ({0, 1} : Multiset ℕ) ∈ cexPat p q r := by rw [← h]; decide
  have h22 : ({2, 2} : Multiset ℕ) ∈ cexPat p q r := by rw [← h]; decide
  have hp := uu_mem_cexPat hpq hpr hqr h22
  subst hp
  rcases mem_cexPat h01 with e | e | e | e
  · exact absurd e (by decide)
  · exact absurd e (ne_of_card_ne (by simp))
  · have := congrArg (fun m : Multiset ℕ => 2 ∈ m) e
    simp at this
  · exact absurd e (ne_of_card_ne (by simp))

/-- **ANS-263, proposition 1 (ii)**: `x = {c², b²c², ac, abc}` and `y = {c², b²c², ab, abc}` are not
connected by renamings of colours and the rules I₃, R3, R2 and the product rule (applied to
components, in both directions). Together with `cex_iso`, conjecture A′ of ANS-259 is false. -/
theorem cex_not_ruleEquiv : ¬ Relation.EqvGen RuleStep cexx cexy := by
  intro h
  have key : ∀ Z W, Relation.EqvGen RuleStep Z W → (CexOrb Z ↔ CexOrb W) := by
    intro Z W hZW
    induction hZW with
    | rel _ _ hs => exact ruleStep_cexOrb hs
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact not_cexOrb_cexy ((key _ _ h).mp cexOrb_cexx)

end fourRules

end OMA.S_oeis_a369713

/-! ### Theorem G of ANS-263: the conditions of theorem I are local on the maximal blocks -/

namespace OMA.S_oeis_a369713

section theoremG

variable {α β : Type*}

/-- `B` is a maximal block of `x` (under divisibility). -/
def IsMaxBlock {s : Multiset α} (x : MultisetPartition s) (B : Multiset α) : Prop :=
  B ∈ x.blocks ∧ ∀ C ∈ x.blocks, B ≤ C → C = B

/-- A local isomorphism `V_B ≅ V_{ψ B}` acting on non-unit blocks by `ψ`. -/
def LocalIso (ψ : Multiset α → Multiset β) (B : Multiset α) : Prop :=
  ∃ (hB : B ≠ 0) (hψB : ψ B ≠ 0), ∃ Θ : Set.Iic (oneBlock B hB) ≃o Set.Iic (oneBlock (ψ B) hψB),
    ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ

theorem inM_oneBlock_iff {B : Multiset α} (hB : B ≠ 0) (D : Multiset α) :
    InM (oneBlock B hB) D ↔ 2 ≤ D.card ∧ D ≤ B := by
  unfold InM oneBlock
  simp

theorem nonunit_oneBlock {B : Multiset α} (hB : B ≠ 0) (h2 : 2 ≤ B.card) :
    nonunit (oneBlock B hB).blocks = {B} := by
  unfold nonunit oneBlock
  simp [h2]

theorem ne_zero_of_two_le {B : Multiset α} (h : 2 ≤ B.card) : B ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

/-- Every element of `M(x)` lies below a maximal block. -/
theorem exists_maxBlock {s : Multiset α} (x : MultisetPartition s) {T : Multiset α}
    (hT : InM x T) : ∃ B, IsMaxBlock x B ∧ T ≤ B := by
  classical
  obtain ⟨_, B0, hB0, hTB0⟩ := hT
  have hne : x.blocks.filter (T ≤ ·) ≠ 0 := by
    intro h0
    have : B0 ∈ x.blocks.filter (T ≤ ·) := Multiset.mem_filter.mpr ⟨hB0, hTB0⟩
    rw [h0] at this
    simp at this
  obtain ⟨B, hB, hmax⟩ := Multiset.exists_max_image Multiset.card hne
  have hBx := Multiset.mem_of_mem_filter hB
  have hTB := (Multiset.mem_filter.mp hB).2
  refine ⟨B, ⟨hBx, fun C hC hBC => ?_⟩, hTB⟩
  exact (Multiset.eq_of_le_of_card_le hBC
    (hmax C (Multiset.mem_filter.mpr ⟨hC, hTB.trans hBC⟩))).symm

/-- The sum condition for `φ` follows from the one for `ψ`. -/
theorem condA_symm {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hφ : ∀ E, InM y E → InM x (φ E)) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) :
    ∀ T, InM y T → ∀ G : Multiset (Multiset β), (∀ D ∈ G, InM y D) →
      (G.sum ≤ T ↔ (G.map φ).sum ≤ φ T) := by
  intro T hT G hG
  have hGm : (G.map φ).map ψ = G := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id G]
    exact Multiset.map_congr rfl (fun D hD => hψφ D (hG D hD))
  have := ha (φ T) (hφ T hT) (G.map φ) (fun D hD => by
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
    exact hφ E (hG E hE))
  rw [hGm, hψφ T hT] at this
  exact this.symm

/-- (i) ⇒ (ii) at one block: the sum condition gives a local isomorphism. -/
theorem localIso_of_condA [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T))
    {B : Multiset α} (hBx : B ∈ x.blocks) (hB2 : 2 ≤ B.card) : LocalIso ψ B := by
  have hBM : InM x B := ⟨hB2, B, hBx, le_rfl⟩
  have hψBM := hψ B hBM
  have hB0 := ne_zero_of_two_le hB2
  have hψB0 := ne_zero_of_two_le hψBM.1
  have toM : ∀ D, InM (oneBlock B hB0) D → InM x D := fun D hD => by
    rw [inM_oneBlock_iff] at hD
    exact ⟨hD.1, B, hBx, hD.2⟩
  have toM' : ∀ E, InM (oneBlock (ψ B) hψB0) E → InM y E := fun E hE => by
    rw [inM_oneBlock_iff] at hE
    obtain ⟨_, C, hC, hBC⟩ := hψBM
    exact ⟨hE.1, C, hC, hE.2.trans hBC⟩
  refine ⟨hB0, hψB0, ?_⟩
  refine theoremI (oneBlock B hB0) (oneBlock (ψ B) hψB0) ψ φ ?_ ?_
    (fun D hD => hφψ D (toM D hD)) (fun E hE => hψφ E (toM' E hE)) ?_ ?_
  · intro D hD
    rw [inM_oneBlock_iff] at hD ⊢
    refine ⟨(hψ D (toM D (by rw [inM_oneBlock_iff]; exact hD))).1, ?_⟩
    have := (ha B hBM {D} (by simpa using toM D (by rw [inM_oneBlock_iff]; exact hD))).mp
      (by simpa using hD.2)
    simpa using this
  · intro E hE
    have hEy := toM' E hE
    rw [inM_oneBlock_iff] at hE ⊢
    refine ⟨(hφ E hEy).1, ?_⟩
    have := (ha B hBM {φ E} (by simpa using hφ E hEy)).mpr
      (by simpa [hψφ E hEy] using hE.2)
    simpa using this
  · intro T hT G hG
    exact ha T (toM T hT) G (fun D hD => toM D (hG D hD))
  · rw [nonunit_oneBlock hB0 hB2, nonunit_oneBlock hψB0 hψBM.1]
    simp

/-- (ii) ⇒ (i) at one block: a local isomorphism gives the sum condition on `M(B)`. -/
theorem condA_of_localIso [DecidableEq α] [DecidableEq β] (ψ : Multiset α → Multiset β)
    {B : Multiset α} (hinj : Set.InjOn ψ {D | 2 ≤ D.card ∧ D ≤ B}) (h : LocalIso ψ B) :
    ∀ T, 2 ≤ T.card → T ≤ B → ∀ G : Multiset (Multiset α), (∀ D ∈ G, 2 ≤ D.card ∧ D ≤ B) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T) := by
  obtain ⟨hB0, hψB0, Θ, hΘ⟩ := h
  have hψ : ∀ D, InM (oneBlock B hB0) D → InM (oneBlock (ψ B) hψB0) (ψ D) := by
    intro D hD
    obtain ⟨z, hz, hnz⟩ := exists_single_le (oneBlock B hB0) hD
    have hw := hΘ ⟨z, hz⟩
    rw [hnz, Multiset.map_singleton] at hw
    have hmem : ψ D ∈ nonunit (Θ ⟨z, hz⟩).1.blocks := by rw [hw]; simp
    exact inM_of_le (Θ ⟨z, hz⟩).2 hmem
  have hinj' : Set.InjOn ψ {D | InM (oneBlock B hB0) D} := by
    intro D hD D' hD' e
    exact hinj (by simpa [inM_oneBlock_iff] using hD) (by simpa [inM_oneBlock_iff] using hD') e
  have := (theoremI_converse (oneBlock B hB0) (oneBlock (ψ B) hψB0) ψ hψ hinj' Θ hΘ).1
  intro T hT2 hTB G hG
  exact this T ((inM_oneBlock_iff hB0 T).mpr ⟨hT2, hTB⟩) G
    (fun D hD => (inM_oneBlock_iff hB0 D).mpr (hG D hD))

/-- **Theorem G of ANS-263**: for a bijection `ψ : M(x) → M(y)` with inverse `φ`, the sum condition
(a) of theorem I holds iff `ψ` is a local isomorphism `V_B ≅ V_{ψ B}` on every maximal non-unit
block `B` of `x`, and `φ` is one on every maximal non-unit block of `y`. -/
theorem theoremG [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E) :
    (∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) ↔
    ((∀ B, IsMaxBlock x B → 2 ≤ B.card → LocalIso ψ B) ∧
      (∀ B, IsMaxBlock y B → 2 ≤ B.card → LocalIso φ B)) := by
  constructor
  · intro ha
    have ha' := condA_symm x y ψ φ hφ hψφ ha
    exact ⟨fun B hB hB2 => localIso_of_condA x y ψ φ hψ hφ hφψ hψφ ha hB.1 hB2,
      fun B hB hB2 => localIso_of_condA y x φ ψ hφ hψ hψφ hφψ ha' hB.1 hB2⟩
  · rintro ⟨hl, hl'⟩ T hT G hG
    -- the sum condition on one maximal block of `x`
    obtain ⟨B, hBmax, hTB⟩ := exists_maxBlock x hT
    have hB2 : 2 ≤ B.card := hT.1.trans (Multiset.card_le_card hTB)
    have hinjB : Set.InjOn ψ {D | 2 ≤ D.card ∧ D ≤ B} := by
      intro D hD D' hD' e
      rw [← hφψ D ⟨hD.1, B, hBmax.1, hD.2⟩, ← hφψ D' ⟨hD'.1, B, hBmax.1, hD'.2⟩, e]
    have locB := condA_of_localIso ψ hinjB (hl B hBmax hB2)
    -- and on one maximal block of `y` above `ψ T`
    have hψT := hψ T hT
    obtain ⟨B', hB'max, hTB'⟩ := exists_maxBlock y hψT
    have hB'2 : 2 ≤ B'.card := hψT.1.trans (Multiset.card_le_card hTB')
    have hinjB' : Set.InjOn φ {D | 2 ≤ D.card ∧ D ≤ B'} := by
      intro D hD D' hD' e
      rw [← hψφ D ⟨hD.1, B', hB'max.1, hD.2⟩, ← hψφ D' ⟨hD'.1, B', hB'max.1, hD'.2⟩, e]
    have locB' := condA_of_localIso φ hinjB' (hl' B' hB'max hB'2)
    constructor
    · intro h
      exact (locB T hT.1 hTB G (fun D hD =>
        ⟨(hG D hD).1, ((Multiset.le_sum_of_mem hD).trans h).trans hTB⟩)).mp h
    · intro h
      have hG' : ∀ E ∈ G.map ψ, 2 ≤ E.card ∧ E ≤ B' := by
        intro E hE
        obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
        exact ⟨(hψ D (hG D hD)).1, ((Multiset.le_sum_of_mem hE).trans h).trans hTB'⟩
      have := (locB' (ψ T) hψT.1 hTB' (G.map ψ) hG').mp h
      have hGm : (G.map ψ).map φ = G := by
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id G]
        exact Multiset.map_congr rfl (fun D hD => hφψ D (hG D hD))
      rwa [hGm, hφψ T hT] at this

end theoremG

end OMA.S_oeis_a369713

/-! ### The inductive step of theorem C (ANS-261), with shape recovery as a hypothesis

If `V_B ≅ [0̂,x]` with `x` having two non-unit blocks and `B` having two different colours, then the
coatoms `{q, B/q}` (`↓ ≅ V_{B/q}`) of two colours go to two different lower covers of `x`. If no
lower interval of an element with two non-unit blocks is `≅ V_{B/q}` (induction hypothesis) they are
simple; shape recovery (`V_G ≅ V_{B/q} ⇒ |G| = |B/q|`, theorem 1.2 of paper 4, taken as a
hypothesis) makes their non-unit blocks of size `≥ 3`, contradicting the uniqueness of such simple
lower covers (`simple_lowerCover_unique`). -/

namespace OMA.S_oeis_a369713

section theoremCstep

variable {α : Type*}

/-- An order isomorphism restricts to lower sets. -/
def iicRestrict {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) (a : P) :
    Set.Iic a ≃o Set.Iic (e a) where
  toFun w := ⟨e w, e.monotone w.2⟩
  invFun w := ⟨e.symm w, by
    have := e.symm.monotone w.2
    rwa [e.symm_apply_apply] at this⟩
  left_inv w := Subtype.ext (e.symm_apply_apply _)
  right_inv w := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.le_iff_le

/-- A lower set of a lower interval is the lower interval of the ambient poset. -/
def iicIic {P : Type*} [Preorder P] {x : P} (w : Set.Iic x) :
    Set.Iic w ≃o Set.Iic (w : P) where
  toFun v := ⟨v.1.1, v.2⟩
  invFun u := ⟨⟨u.1, u.2.trans w.2⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The lower interval of a simple element is `V_G` for its non-unit block `G`. -/
theorem iic_simple_iso [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) {G : Multiset α}
    (hG : 2 ≤ G.card) (hz : nonunit z.blocks = {G}) :
    Nonempty (Set.Iic z ≃o MultisetPartition G) := by
  have hG0 := ne_zero_of_two_le hG
  obtain ⟨Θ, -⟩ := iic_iso_of_nonunit_eq z (oneBlock G hG0)
    (by rw [hz, nonunit_oneBlock hG0 hG])
  exact ⟨Θ.trans (iicOneBlockIso G hG0)⟩

theorem oneBlock_isTop {B : Multiset α} (hB : B ≠ 0) (P : MultisetPartition B) :
    P ≤ oneBlock B hB := le_oneBlock hB P

/-- **Theorem C, inductive step for two colours** (ANS-261): let `B` have two different colours and
`|B| ≥ 4`. Assume (induction hypothesis) that for each colour `q` of `B` no element of `V_s` with
two non-unit blocks has lower interval `≅ V_{B/q}`, and (shape recovery) that `V_G ≅ V_{B/q}`
implies `|G| = |B/q|`. Then `V_B` is not isomorphic to the lower interval of an element of `V_s`
with two non-unit blocks. -/
theorem theoremC_step [DecidableEq α] {s B : Multiset α} {q1 q2 : α} (hq1 : q1 ∈ B) (hq2 : q2 ∈ B)
    (hq : q1 ≠ q2) (hB4 : 4 ≤ B.card) (x : MultisetPartition s) (hx : IsMulti x)
    (hind : ∀ q ∈ B, ∀ w : MultisetPartition s, IsMulti w →
      (Set.Iic w ≃o MultisetPartition (B.erase q)) → False)
    (hshape : ∀ q ∈ B, ∀ G : Multiset α, 2 ≤ G.card →
      (MultisetPartition G ≃o MultisetPartition (B.erase q)) → G.card = (B.erase q).card)
    (Φ : MultisetPartition B ≃o Set.Iic x) : False := by
  have hB0 : B ≠ 0 := ne_zero_of_two_le (by omega)
  have hB2 : 2 ≤ B.card := by omega
  have hcard : ∀ q ∈ B, (B.erase q).card + 1 = B.card := fun q hq => by
    rw [Multiset.card_erase_of_mem hq]
    exact Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.mpr ⟨q, hq⟩)
  -- `Φ` maps the top `B` to `x`
  have htop : (Φ (oneBlock B hB0)).1 = x := by
    apply le_antisymm (Φ (oneBlock B hB0)).2
    have := Φ.monotone (oneBlock_isTop hB0 (Φ.symm ⟨x, Set.mem_Iic.mpr le_rfl⟩))
    rw [Φ.apply_symm_apply] at this
    exact this
  -- `Φ` maps `0̂` to `0̂`
  have hbot : ∀ P : MultisetPartition B, (Φ P).1 = botP s → P = botP B := by
    intro P hP
    apply le_antisymm _ (botP_le P)
    have h1 : Φ P ≤ Φ (botP B) := by
      show (Φ P).1 ≤ (Φ (botP B)).1
      rw [hP]; exact botP_le _
    exact Φ.le_iff_le.mp h1
  -- the image of the coatom of colour `q`
  have image : ∀ q (hq : q ∈ B), ∃ G, 3 ≤ G.card ∧ G ∈ (Φ (coatomSplit B q hq hB2)).1.blocks ∧
      IsSimple (Φ (coatomSplit B q hq hB2)).1 ∧ (Φ (coatomSplit B q hq hB2)).1 ⋖ x := by
    intro q hq
    set c := coatomSplit B q hq hB2 with hc
    have hcov : c ⋖ oneBlock B hB0 := by
      rw [covBy_iff_split]
      refine ⟨{q}, B.erase q, 0, Multiset.singleton_ne_zero q, ?_, by simp [c, coatomSplit], ?_⟩
      · intro h0
        have := hcard q hq
        rw [h0] at this
        simp at this
        omega
      · simp [oneBlock, Multiset.singleton_add, Multiset.cons_erase hq]
    have hcovx : (Φ c).1 ⋖ x := by
      have := (iic_covBy_iff _ _).mp ((apply_covBy_apply_iff Φ).mpr hcov)
      rwa [htop] at this
    -- `↓Φ(c) ≅ V_{B/q}`
    obtain ⟨Ψ⟩ := coatomSplit_lower_interval B q hq (by omega)
    let E : Set.Iic (Φ c).1 ≃o MultisetPartition (B.erase q) :=
      ((iicIic (Φ c)).symm.trans (iicRestrict Φ c).symm).trans Ψ
    have hnm : ¬ IsMulti (Φ c).1 := fun h => hind q hq _ h E
    have hn0 : (nonunit (Φ c).1.blocks).card ≠ 0 := by
      intro h0
      have hcb := hbot c ((nonunit_card_eq_zero_iff _).mp h0)
      have hmem : B.erase q ∈ nonunit c.blocks := by
        apply Multiset.mem_filter.mpr
        refine ⟨by simp [c, coatomSplit], ?_⟩
        have := hcard q hq
        omega
      rw [hcb] at hmem
      have := (nonunit_card_eq_zero_iff (botP B)).mpr rfl
      rw [Multiset.card_eq_zero.mp this] at hmem
      simp at hmem
    have hsimple : IsSimple (Φ c).1 := by
      unfold IsSimple
      unfold IsMulti at hnm
      omega
    obtain ⟨D, G, R, hD, hG2, hR, hxb, hzb⟩ := simple_lowerCover_form hx hsimple hcovx
    have hnG : nonunit (Φ c).1.blocks = {G} := by
      rw [hzb]
      unfold nonunit
      rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun B hB => by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB; simp),
        Multiset.filter_cons_of_pos (p := fun D : Multiset α => 2 ≤ D.card) _ hG2,
        Multiset.filter_eq_nil.mpr (fun B hB => by rw [hR B hB]; omega)]
      simp
    obtain ⟨Γ⟩ := iic_simple_iso (Φ c).1 hG2 hnG
    have hGc := hshape q hq G hG2 (Γ.symm.trans E)
    refine ⟨G, ?_, by rw [hzb]; simp, hsimple, hcovx⟩
    have := hcard q hq
    omega
  obtain ⟨G1, hG13, hG1, hs1, hc1⟩ := image q1 hq1
  obtain ⟨G2, -, -, hs2, hc2⟩ := image q2 hq2
  have heq := simple_lowerCover_unique hx hs1 hs2 hc1 hc2 ⟨G1, hG1, hG13⟩
  have hcc := Φ.injective (Subtype.ext heq)
  have := congrArg MultisetPartition.blocks hcc
  have hmem : ({q1} : Multiset α) ∈ (coatomSplit B q2 hq2 hB2).blocks := by
    rw [← this]; simp [coatomSplit]
  simp only [coatomSplit, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact hq (Multiset.singleton_inj.mp h)
  · have := congrArg Multiset.card h
    have := hcard q2 hq2
    simp at *
    omega

end theoremCstep

end OMA.S_oeis_a369713

/-! ### Rule R2 of ANS-259 (cutting off `u²`), via a gluing lemma (lemma E) in the non-unit model -/

namespace OMA.S_oeis_a369713

section packTools

variable {α β : Type*}

/-- Admissible non-unit multisets below `x`: the non-unit model of `[0̂, x]`. -/
def NM {s : Multiset α} (x : MultisetPartition s) (N : Multiset (Multiset α)) : Prop :=
  (∀ D ∈ N, 2 ≤ D.card) ∧ Pack N (nonunit x.blocks)

theorem nm_nonunit [DecidableEq α] {s : Multiset α} {x : MultisetPartition s} (z : Set.Iic x) :
    NM x (nonunit z.1.blocks) :=
  ⟨fun _ hD => (Multiset.mem_filter.mp hD).2, (le_iff_pack z.1 x).mp z.2⟩

/-- The map on lower intervals induced by a map on non-unit models. -/
noncomputable def nmMap [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (F : Multiset (Multiset α) → Multiset (Multiset β)) (hF : ∀ N, NM x N → NM y (F N))
    (z : Set.Iic x) : Set.Iic y :=
  ⟨ofNonunit s' (F (nonunit z.1.blocks)) (hF _ (nm_nonunit z)).1
      ((hF _ (nm_nonunit z)).2.sum_le.trans (nonunit_sum_le y)), by
    apply Set.mem_Iic.mpr
    rw [le_iff_pack, nonunit_ofNonunit]
    exact (hF _ (nm_nonunit z)).2⟩

theorem nonunit_nmMap [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (F : Multiset (Multiset α) → Multiset (Multiset β)) (hF : ∀ N, NM x N → NM y (F N))
    (z : Set.Iic x) : nonunit (nmMap x y F hF z).1.blocks = F (nonunit z.1.blocks) :=
  nonunit_ofNonunit s' (F (nonunit z.1.blocks)) (hF _ (nm_nonunit z)).1
    ((hF _ (nm_nonunit z)).2.sum_le.trans (nonunit_sum_le y))

/-- An isomorphism of the non-unit models (bijective, preserving packings both ways) induces an
isomorphism of the lower intervals. -/
theorem iic_iso_of_nm [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (F : Multiset (Multiset α) → Multiset (Multiset β))
    (G : Multiset (Multiset β) → Multiset (Multiset α))
    (hF : ∀ N, NM x N → NM y (F N)) (hG : ∀ N, NM y N → NM x (G N))
    (hGF : ∀ N, NM x N → G (F N) = N) (hFG : ∀ N, NM y N → F (G N) = N)
    (hmono : ∀ N N', NM x N → NM x N' → Pack N N' → Pack (F N) (F N'))
    (hmono' : ∀ N N', NM y N → NM y N' → Pack N N' → Pack (G N) (G N')) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = F (nonunit z.1.blocks) := by
  let Fm := nmMap x y F hF
  let Gm := nmMap y x G hG
  have GF : ∀ z, Gm (Fm z) = z := by
    intro z
    apply Subtype.ext
    apply eq_of_nonunit_eq
    show nonunit (nmMap y x G hG (nmMap x y F hF z)).1.blocks = _
    rw [nonunit_nmMap, nonunit_nmMap, hGF _ (nm_nonunit z)]
  have FG : ∀ z, Fm (Gm z) = z := by
    intro z
    apply Subtype.ext
    apply eq_of_nonunit_eq
    show nonunit (nmMap x y F hF (nmMap y x G hG z)).1.blocks = _
    rw [nonunit_nmMap, nonunit_nmMap, hFG _ (nm_nonunit z)]
  have mono : ∀ {a b : Set.Iic x}, a ≤ b → Fm a ≤ Fm b := by
    intro a b h
    show (nmMap x y F hF a).1 ≤ (nmMap x y F hF b).1
    rw [le_iff_pack, nonunit_nmMap, nonunit_nmMap]
    exact hmono _ _ (nm_nonunit a) (nm_nonunit b) ((le_iff_pack a.1 b.1).mp h)
  have mono' : ∀ {a b : Set.Iic y}, a ≤ b → Gm a ≤ Gm b := by
    intro a b h
    show (nmMap y x G hG a).1 ≤ (nmMap y x G hG b).1
    rw [le_iff_pack, nonunit_nmMap, nonunit_nmMap]
    exact hmono' _ _ (nm_nonunit a) (nm_nonunit b) ((le_iff_pack a.1 b.1).mp h)
  have hrel : ∀ {a b : Set.Iic x}, Fm a ≤ Fm b ↔ a ≤ b := by
    intro a b
    constructor
    · intro h
      have := mono' h
      rwa [GF, GF] at this
    · exact mono
  let Θ : Set.Iic x ≃o Set.Iic y :=
    { toFun := Fm
      invFun := Gm
      left_inv := GF
      right_inv := FG
      map_rel_iff' := hrel }
  exact ⟨Θ, fun z => nonunit_nmMap x y F hF z⟩

theorem pack_add {Z1 Z2 W1 W2 : Multiset (Multiset α)} (h1 : Pack Z1 W1) (h2 : Pack Z2 W2) :
    Pack (Z1 + Z2) (W1 + W2) := by
  obtain ⟨c1, rfl, r1⟩ := h1
  obtain ⟨c2, rfl, r2⟩ := h2
  exact ⟨c1 + c2, Multiset.sum_add _ _, r1.add r2⟩

theorem pack_refl (W : Multiset (Multiset α)) : Pack W W := by
  refine ⟨W.map (fun D => {D}), ?_, ?_⟩
  · induction W using Multiset.induction_on with
    | empty => simp
    | cons a W ih => simp [ih]
  · rw [Multiset.rel_map_left]
    exact Multiset.rel_refl_of_refl_on (fun D _ => by simp)

theorem exists_le_of_pack {Z W : Multiset (Multiset α)} (h : Pack Z W) {D : Multiset α}
    (hD : D ∈ Z) : ∃ E ∈ W, D ≤ E := by
  obtain ⟨c, rfl, hr⟩ := h
  obtain ⟨G, hG, hDG⟩ := Multiset.mem_join.mp hD
  obtain ⟨E, hE, hGE⟩ := Multiset.exists_mem_of_rel_of_mem hr hG
  exact ⟨E, hE, (Multiset.le_sum_of_mem hDG).trans hGE⟩

theorem pack_erase [DecidableEq α] {Z W : Multiset (Multiset α)} (a : Multiset α)
    (h : Pack (a ::ₘ Z) W) : Pack Z W := by
  obtain ⟨c, hc, hr⟩ := h
  have ha : a ∈ c.sum := by rw [hc]; exact Multiset.mem_cons_self a Z
  obtain ⟨G, hG, haG⟩ := Multiset.mem_join.mp ha
  rw [← Multiset.cons_erase hG] at hr hc
  generalize c.erase G = c'' at hr hc
  obtain ⟨E, W', hGE, hr', rfl⟩ := Multiset.rel_cons_left.mp hr
  refine ⟨G.erase a ::ₘ c'', ?_, ?_⟩
  · rw [Multiset.sum_cons] at hc ⊢
    rw [← Multiset.cons_erase haG, Multiset.cons_add] at hc
    exact (Multiset.cons_inj_right a).mp hc
  · refine Multiset.Rel.cons ?_ hr'
    refine le_trans ?_ hGE
    conv_rhs => rw [← Multiset.cons_erase haG]
    rw [Multiset.sum_cons]
    exact le_add_left le_rfl

theorem pack_of_le [DecidableEq α] {Z Z' W : Multiset (Multiset α)} (h : Pack Z W) (hle : Z' ≤ Z) :
    Pack Z' W := by
  obtain ⟨B, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  induction B using Multiset.induction_on with
  | empty => simpa using h
  | cons b B ih =>
    apply ih (pack_erase b (by rwa [Multiset.add_cons] at h))
    exact le_add_right le_rfl

/-- **Lemma E of ANS-259** (gluing along one shared block, packing form). Split the blocks by a
predicate `P` (the `X`-side). If every non-unit block below a `P`-block of `N'` that is not itself
a `P`-block is the shared block `σ`, and blocks below non-`P` blocks of `N'` are non-`P`, then a
packing of `N` into `N'` is a packing of the `P`-part plus `j` copies of `σ` into the `P`-part and a
packing of the rest into the rest. -/
theorem gluing_pack [DecidableEq α] (P : Multiset α → Prop) [DecidablePred P] (σ : Multiset α)
    {N N' : Multiset (Multiset α)} (hN : ∀ D ∈ N, 2 ≤ D.card)
    (hP : ∀ E ∈ N', P E → ∀ D, 2 ≤ D.card → D ≤ E → ¬ P D → D = σ)
    (hlo : ∀ E ∈ N', ¬ P E → ∀ D, D ≤ E → ¬ P D) :
    Pack N N' ↔ ∃ j, Multiset.replicate j σ ≤ N.filter (fun D => ¬ P D) ∧
      Pack (N.filter P + Multiset.replicate j σ) (N'.filter P) ∧
      Pack (N.filter (fun D => ¬ P D) - Multiset.replicate j σ) (N'.filter (fun D => ¬ P D)) := by
  constructor
  · rintro ⟨c, hc, hr⟩
    rw [← Multiset.filter_add_not P N', Multiset.rel_add_right] at hr
    obtain ⟨c0, c1, hr0, hr1, rfl⟩ := hr
    rw [Multiset.sum_add] at hc
    have h1 : ∀ D ∈ c1.sum, ¬ P D := by
      intro D hD
      obtain ⟨G, hG, hDG⟩ := Multiset.mem_join.mp hD
      obtain ⟨E, hE, hGE⟩ := Multiset.exists_mem_of_rel_of_mem hr1 hG
      have hE' := Multiset.mem_filter.mp hE
      exact hlo E hE'.1 hE'.2 D ((Multiset.le_sum_of_mem hDG).trans hGE)
    have h0 : ∀ D ∈ c0.sum, ¬ P D → D = σ := by
      intro D hD hPD
      obtain ⟨G, hG, hDG⟩ := Multiset.mem_join.mp hD
      obtain ⟨E, hE, hGE⟩ := Multiset.exists_mem_of_rel_of_mem hr0 hG
      have hE' := Multiset.mem_filter.mp hE
      have hDN : D ∈ N := by rw [← hc]; exact Multiset.mem_add.mpr (Or.inl hD)
      exact hP E hE'.1 hE'.2 D (hN D hDN) ((Multiset.le_sum_of_mem hDG).trans hGE) hPD
    set j := (c0.sum.filter (fun D => ¬ P D)).card
    have hrep : c0.sum.filter (fun D => ¬ P D) = Multiset.replicate j σ := by
      apply Multiset.eq_replicate_card.mpr
      intro D hD
      exact h0 D (Multiset.mem_of_mem_filter hD) (Multiset.mem_filter.mp hD).2
    have hHP : N.filter P = c0.sum.filter P := by
      rw [← hc, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun D hD hPD => h1 D hD hPD),
        add_zero]
    have hL : N.filter (fun D => ¬ P D) = Multiset.replicate j σ + c1.sum := by
      rw [← hc, Multiset.filter_add, hrep, Multiset.filter_eq_self.mpr h1]
    refine ⟨j, ?_, ?_, ?_⟩
    · rw [hL]; exact le_add_right le_rfl
    · refine ⟨c0, ?_, hr0⟩
      rw [hHP, ← hrep, Multiset.filter_add_not]
    · refine ⟨c1, ?_, hr1⟩
      rw [hL, add_tsub_cancel_left]
  · rintro ⟨j, hj, h1, h2⟩
    have := pack_add h1 h2
    rwa [add_assoc, add_tsub_cancel_of_le hj, Multiset.filter_add_not,
      Multiset.filter_add_not] at this

end packTools

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section ruleR2

variable {α β : Type*}

/-- Packing into a list of blocks, one block at a time (a decidable form of `Pack`). -/
def PackL [DecidableEq α] (Z : Multiset (Multiset α)) : List (Multiset α) → Prop
  | [] => Z = 0
  | E :: l => ∃ G ∈ Z.powerset, G.sum ≤ E ∧ PackL (Z - G) l

def decPackL [DecidableEq α] :
    ∀ (l : List (Multiset α)) (Z : Multiset (Multiset α)), Decidable (PackL Z l)
  | [], Z => inferInstanceAs (Decidable (Z = 0))
  | E :: l, Z =>
    haveI : DecidablePred (fun G : Multiset (Multiset α) => G.sum ≤ E ∧ PackL (Z - G) l) :=
      fun G => haveI := decPackL l (Z - G); inferInstance
    Multiset.decidableExistsMultiset

theorem pack_iff_packL [DecidableEq α] (l : List (Multiset α)) (Z : Multiset (Multiset α)) :
    Pack Z (l : Multiset (Multiset α)) ↔ PackL Z l := by
  induction l generalizing Z with
  | nil =>
    show Pack Z 0 ↔ Z = 0
    constructor
    · rintro ⟨c, hc, hr⟩
      rw [Multiset.rel_zero_right.mp hr] at hc
      rw [← hc]; rfl
    · rintro rfl
      exact ⟨0, rfl, Multiset.Rel.zero⟩
  | cons E l ih =>
    show Pack Z (E ::ₘ (l : Multiset (Multiset α))) ↔ PackL Z (E :: l)
    rw [PackL]
    constructor
    · rintro ⟨c, hc, hr⟩
      obtain ⟨G, c', hGE, hr', rfl⟩ := Multiset.rel_cons_right.mp hr
      rw [Multiset.sum_cons] at hc
      refine ⟨G, Multiset.mem_powerset.mpr (by rw [← hc]; exact le_add_right le_rfl), hGE, ?_⟩
      rw [← ih, ← hc, add_tsub_cancel_left]
      exact ⟨c', rfl, hr'⟩
    · rintro ⟨G, hG, hGE, hp⟩
      obtain ⟨c', hc', hr'⟩ := (ih (Z - G)).mpr hp
      refine ⟨G ::ₘ c', ?_, Multiset.Rel.cons hGE hr'⟩
      rw [Multiset.sum_cons, hc', add_tsub_cancel_of_le (Multiset.mem_powerset.mp hG)]

instance decPack [DecidableEq α] (Z W : Multiset (Multiset α)) : Decidable (Pack Z W) :=
  Quotient.recOnSubsingleton (motive := fun W => Decidable (Pack Z W)) W
    (fun l => haveI := decPackL l Z; decidable_of_iff (PackL Z l) (pack_iff_packL l Z).symm)

/-- The local switch of rule R2: a single block `D` with `u`-degree `≥ 3` becomes `{u², D/u}`, a pair
`{u², E}` with total `u`-degree `≥ 4` becomes `{u E}`. -/
def sig [DecidableEq α] (u : α) (H : Multiset (Multiset α)) : Multiset (Multiset α) :=
  if H.card = 1 ∧ 3 ≤ H.sum.count u then {{u, u}, H.sum.erase u}
  else if H.card = 2 ∧ ({u, u} : Multiset α) ∈ H ∧ 4 ≤ H.sum.count u then {H.sum.erase u}
  else H

/-- The top block `u^k v^e`. -/
def tb (u v : α) (k e : ℕ) : Multiset α := Multiset.replicate k u + Multiset.replicate e v

/-- The candidate high parts (at most two blocks of `u`-degree `≥ 2` below `tb`). -/
def candHi (k e : ℕ) : Multiset (Multiset (Multiset (Fin 2))) :=
  let P : Multiset (Multiset (Fin 2)) :=
    ((tb (0 : Fin 2) 1 k e).powerset.filter (fun D => 2 ≤ D.count 0)).dedup
  (({0} : Multiset (Multiset (Multiset (Fin 2)))) +
    P.map (fun D => ({D} : Multiset (Multiset (Fin 2)))) +
    (P ×ˢ P).map (fun p : Multiset (Fin 2) × Multiset (Fin 2) =>
      ({p.1, p.2} : Multiset (Multiset (Fin 2))))).dedup

def candX (k e : ℕ) : Multiset (Multiset (Multiset (Fin 2))) :=
  (candHi k e).filter (fun H => Pack H {tb (0 : Fin 2) 1 k e})

def candY (k e : ℕ) : Multiset (Multiset (Multiset (Fin 2))) :=
  (candHi k e).filter (fun H => Pack H {{0, 0}, tb (0 : Fin 2) 1 (k - 1) e})

/-- The finite part of rule R2 (the elementary isomorphisms of ANS-259, made uniform). -/
def R2Finite (k e : ℕ) : Prop :=
  sig 0 {tb (0 : Fin 2) 1 k e} = {{0, 0}, tb 0 1 (k - 1) e} ∧
  ∀ C ∈ [candX k e, candY k e], ∀ H ∈ C,
    (sig 0 (sig 0 H) = H ∧ ∀ D ∈ sig 0 H, 2 ≤ D.count 0 ∧ D ≤ tb 0 1 k e) ∧
    ∀ H' ∈ C, (∀ j ∈ [0, 1], (Pack (H + Multiset.replicate j {0, 1}) H' ↔
      Pack (sig 0 H + Multiset.replicate j {0, 1}) (sig 0 H'))) ∧
      ¬ Pack (H + Multiset.replicate 2 {0, 1}) H' ∧
      ¬ Pack (sig 0 H + Multiset.replicate 2 {0, 1}) (sig 0 H')

theorem r2Finite (k e : ℕ) (hk : k = 3 ∨ k = 4) (he : e ≤ 1) : R2Finite k e := by
  rcases hk with rfl | rfl <;> interval_cases e <;> unfold R2Finite <;> decide

/-! Transport from the colours `Fin 2` to `u, v`. -/

def g2 (u v : α) : Fin 2 → α := fun i => if i = 0 then u else v

def h2 [DecidableEq α] (u : α) : α → Fin 2 := fun a => if a = u then 0 else 1

theorem h2_g2 [DecidableEq α] {u v : α} (huv : u ≠ v) (i : Fin 2) : h2 u (g2 u v i) = i := by
  fin_cases i <;> simp [g2, h2, Ne.symm huv]

theorem g2_injective [DecidableEq α] {u v : α} (huv : u ≠ v) : Function.Injective (g2 u v) :=
  Function.LeftInverse.injective (h2_g2 huv)

theorem pack_map_any (f : α → β) {Z W : Multiset (Multiset α)} (h : Pack Z W) :
    Pack (Z.map (Multiset.map f)) (W.map (Multiset.map f)) :=
  pack_map (Multiset.map f) (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ G _ hle => by rw [psum_map_map]; exact Multiset.map_le_map hle) h

theorem map_map_cancel (g : β → α) (h : α → β) (hhg : ∀ b, h (g b) = b)
    (Z : Multiset (Multiset β)) : (Z.map (Multiset.map g)).map (Multiset.map h) = Z := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id Z]
  apply Multiset.map_congr rfl
  intro D _
  simp [Multiset.map_map, hhg]

theorem pack_map_iff (g : β → α) (h : α → β) (hhg : ∀ b, h (g b) = b)
    {Z W : Multiset (Multiset β)} :
    Pack (Z.map (Multiset.map g)) (W.map (Multiset.map g)) ↔ Pack Z W := by
  constructor
  · intro hp
    have := pack_map_any h hp
    rwa [map_map_cancel g h hhg, map_map_cancel g h hhg] at this
  · exact pack_map_any g

theorem sig_map [DecidableEq α] {g : Fin 2 → α} (hg : Function.Injective g)
    (H₀ : Multiset (Multiset (Fin 2))) :
    sig (g 0) (H₀.map (Multiset.map g)) = (sig 0 H₀).map (Multiset.map g) := by
  have hsum : (H₀.map (Multiset.map g)).sum = H₀.sum.map g := psum_map_map g H₀
  have hcount : (H₀.sum.map g).count (g 0) = H₀.sum.count 0 :=
    Multiset.count_map_eq_count' g _ hg 0
  have hmem : ({g 0, g 0} : Multiset α) ∈ H₀.map (Multiset.map g) ↔
      ({0, 0} : Multiset (Fin 2)) ∈ H₀ := by
    have e : ({g 0, g 0} : Multiset α) = Multiset.map g {0, 0} := by simp
    rw [e, Multiset.mem_map_of_injective (Multiset.map_injective hg)]
  have herase : (H₀.sum.map g).erase (g 0) = (H₀.sum.erase 0).map g :=
    (Multiset.map_erase g hg 0 _).symm
  unfold sig
  rw [Multiset.card_map, hsum, hcount, herase]
  by_cases h1 : H₀.card = 1 ∧ 3 ≤ H₀.sum.count 0
  · rw [if_pos h1, if_pos h1]; simp
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : H₀.card = 2 ∧ ({0, 0} : Multiset (Fin 2)) ∈ H₀ ∧ 4 ≤ H₀.sum.count 0
    · rw [if_pos (⟨h2.1, hmem.mpr h2.2.1, h2.2.2⟩ : H₀.card = 2 ∧
          ({g 0, g 0} : Multiset α) ∈ H₀.map (Multiset.map g) ∧ 4 ≤ H₀.sum.count 0), if_pos h2]
      simp
    · rw [if_neg (fun hc => h2 ⟨hc.1, hmem.mp hc.2.1, hc.2.2⟩ : ¬ (H₀.card = 2 ∧
          ({g 0, g 0} : Multiset α) ∈ H₀.map (Multiset.map g) ∧ 4 ≤ H₀.sum.count 0)), if_neg h2]

theorem mem_tb {u v : α} {k e : ℕ} {a : α} (h : a ∈ tb u v k e) : a = u ∨ a = v := by
  rcases Multiset.mem_add.mp h with h | h
  · exact Or.inl (Multiset.eq_of_mem_replicate h)
  · exact Or.inr (Multiset.eq_of_mem_replicate h)

theorem lift_block [DecidableEq α] {u v : α} (huv : u ≠ v) (D : Multiset α)
    (hD : ∀ a ∈ D, a = u ∨ a = v) : (D.map (h2 u)).map (g2 u v) = D := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id D]
  apply Multiset.map_congr rfl
  intro a ha
  rcases hD a ha with rfl | rfl <;> simp [g2, h2, huv.symm]

theorem tb_map [DecidableEq α] (u v : α) (k e : ℕ) : (tb 0 1 k e).map (g2 u v) = tb u v k e := by
  simp [tb, Multiset.map_replicate, g2]

theorem count_tb [DecidableEq α] {u v : α} (huv : u ≠ v) (k e : ℕ) :
    (tb u v k e).count u = k := by
  simp [tb, Multiset.count_replicate, huv.symm]

theorem two_card_le_count [DecidableEq α] (u : α) {H : Multiset (Multiset α)}
    (hH : ∀ D ∈ H, 2 ≤ D.count u) : 2 * H.card ≤ H.sum.count u := by
  induction H using Multiset.induction_on with
  | empty => simp
  | cons D H ih =>
    have h1 := hH D (Multiset.mem_cons_self D H)
    have h2 := ih (fun E hE => hH E (Multiset.mem_cons_of_mem hE))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_add]
    omega

/-- Membership of a transported high part in the finite candidate list. -/
theorem mem_candHi [DecidableEq α] {u v : α} (huv : u ≠ v) {k e : ℕ} (hk : k ≤ 4)
    {H : Multiset (Multiset α)} (hblk : ∀ D ∈ H, 2 ≤ D.count u ∧ D ≤ tb u v k e)
    (hsum : H.sum.count u ≤ k + 1) :
    H.map (Multiset.map (h2 u)) ∈ candHi k e ∧
      (H.map (Multiset.map (h2 u))).map (Multiset.map (g2 u v)) = H := by
  have hl : ∀ D ∈ H, (D.map (h2 u)).map (g2 u v) = D := fun D hD =>
    lift_block huv D (fun a ha => mem_tb (Multiset.mem_of_le (hblk D hD).2 ha))
  have hlift : (H.map (Multiset.map (h2 u))).map (Multiset.map (g2 u v)) = H := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id H]
    exact Multiset.map_congr rfl (fun D hD => hl D hD)
  refine ⟨?_, hlift⟩
  have hP : ∀ D ∈ H, D.map (h2 u) ∈
      ((tb (0 : Fin 2) 1 k e).powerset.filter (fun D => 2 ≤ D.count 0)).dedup := by
    intro D hD
    rw [Multiset.mem_dedup, Multiset.mem_filter, Multiset.mem_powerset]
    have hg := g2_injective huv (u := u) (v := v)
    constructor
    · rw [← Multiset.map_le_map_iff hg, hl D hD, tb_map]
      exact (hblk D hD).2
    · have := Multiset.count_map_eq_count' (g2 u v) (D.map (h2 u)) hg 0
      rw [hl D hD] at this
      have hu : g2 u v 0 = u := by simp [g2]
      rw [hu] at this
      rw [← this]
      exact (hblk D hD).1
  have hc := two_card_le_count u (fun D hD => (hblk D hD).1)
  have hcard : (H.map (Multiset.map (h2 u))).card ≤ 2 := by rw [Multiset.card_map]; omega
  unfold candHi
  simp only
  rw [Multiset.mem_dedup]
  have hP' : ∀ D ∈ H.map (Multiset.map (h2 u)),
      D ∈ ((tb (0 : Fin 2) 1 k e).powerset.filter (fun D => 2 ≤ D.count 0)).dedup := by
    intro D hD
    obtain ⟨D', hD', rfl⟩ := Multiset.mem_map.mp hD
    exact hP D' hD'
  generalize H.map (Multiset.map (h2 u)) = H₀ at hP' hcard ⊢
  rcases Nat.lt_or_ge H₀.card 1 with h0 | h1
  · have : H₀ = 0 := Multiset.card_eq_zero.mp (by omega)
    subst this
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
  rcases Nat.lt_or_ge H₀.card 2 with h1' | h2'
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (show H₀.card = 1 by omega)
    refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
    exact Multiset.mem_map.mpr ⟨a, hP' a (Multiset.mem_singleton_self a), rfl⟩
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp (show H₀.card = 2 by omega)
    refine Multiset.mem_add.mpr (Or.inr ?_)
    refine Multiset.mem_map.mpr ⟨(a, b), Multiset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact hP' a (by simp)
    · exact hP' b (by simp)

/-- The domains of the switch: high parts below `x` (`W = {u^k v^e}`) or below `y`
(`W = {u², u^{k-1} v^e}`). -/
def DomR2 [DecidableEq α] (u v : α) (k e : ℕ) (W H : Multiset (Multiset α)) : Prop :=
  (∀ D ∈ H, 2 ≤ D.count u ∧ D ≤ tb u v k e) ∧ Pack H W

theorem map_uv [DecidableEq α] (u v : α) :
    Multiset.map (g2 u v) ({0, 1} : Multiset (Fin 2)) = {u, v} := by
  simp [g2]

theorem map_uu [DecidableEq α] (u v : α) :
    Multiset.map (g2 u v) ({0, 0} : Multiset (Fin 2)) = {u, u} := by
  simp [g2]

/-- The local part of rule R2 at the level of `u, v`. -/
theorem r2_local [DecidableEq α] {u v : α} (huv : u ≠ v) {k e : ℕ} (hk : k = 3 ∨ k = 4)
    (he : e ≤ 1) {W : Multiset (Multiset α)}
    (hW : W = {tb u v k e} ∨ W = {{u, u}, tb u v (k - 1) e}) :
    (∀ H, DomR2 u v k e W H →
      sig u (sig u H) = H ∧ ∀ D ∈ sig u H, 2 ≤ D.count u ∧ D ≤ tb u v k e) ∧
    (∀ H H', DomR2 u v k e W H → DomR2 u v k e W H' → ∀ j,
      (Pack (H + Multiset.replicate j {u, v}) H' ↔
        Pack (sig u H + Multiset.replicate j {u, v}) (sig u H'))) := by
  have hfin := r2Finite k e hk he
  have hg := g2_injective huv (u := u) (v := v)
  have hu : g2 u v 0 = u := by simp [g2]
  have hk4 : k ≤ 4 := by omega
  -- the finite list and the transported `W`
  obtain ⟨C, hC, W₀, hW₀, hCW⟩ : ∃ C ∈ [candX k e, candY k e], ∃ W₀, W = W₀.map (Multiset.map (g2 u v)) ∧
      ∀ H₀ ∈ candHi k e, Pack H₀ W₀ → H₀ ∈ C := by
    rcases hW with rfl | rfl
    · refine ⟨candX k e, by simp, {tb 0 1 k e}, by simp [tb_map], ?_⟩
      intro H₀ hH₀ hp
      exact Multiset.mem_filter.mpr ⟨hH₀, hp⟩
    · refine ⟨candY k e, by simp, {{0, 0}, tb 0 1 (k - 1) e}, ?_, ?_⟩
      · simp [tb_map, g2]
      · intro H₀ hH₀ hp
        exact Multiset.mem_filter.mpr ⟨hH₀, hp⟩
  have hWsum : W.sum.count u ≤ k + 1 := by
    rcases hW with rfl | rfl
    · simp [count_tb huv]
    · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Multiset.count_add, count_tb huv]
      simp
      omega
  -- every element of the domain comes from the finite list
  have hdom : ∀ H, DomR2 u v k e W H → ∃ H₀ ∈ C, H₀.map (Multiset.map (g2 u v)) = H := by
    intro H hH
    have hs : H.sum.count u ≤ k + 1 :=
      (Multiset.count_le_of_le u hH.2.sum_le).trans hWsum
    obtain ⟨hm, hl⟩ := mem_candHi huv hk4 hH.1 hs
    refine ⟨_, hCW _ hm ?_, hl⟩
    rw [← pack_map_iff (g2 u v) (h2 u) (h2_g2 huv), hl, ← hW₀]
    exact hH.2
  obtain ⟨-, hfin⟩ := hfin
  have hfinC := hfin C hC
  constructor
  · intro H hH
    obtain ⟨H₀, hH₀, rfl⟩ := hdom H hH
    obtain ⟨⟨hinv, himg⟩, -⟩ := hfinC H₀ hH₀
    have hs : ∀ K, sig u (K.map (Multiset.map (g2 u v))) = (sig 0 K).map (Multiset.map (g2 u v)) := by
      intro K; have := sig_map hg K; rwa [hu] at this
    rw [hs, hs, hinv]
    refine ⟨rfl, ?_⟩
    intro D hD
    obtain ⟨D₀, hD₀, rfl⟩ := Multiset.mem_map.mp hD
    obtain ⟨h1, h2⟩ := himg D₀ hD₀
    constructor
    · have := Multiset.count_map_eq_count' _ D₀ hg 0
      rw [hu] at this
      rw [this]; exact h1
    · rw [← tb_map u v k e]; exact Multiset.map_le_map h2
  · intro H H' hH hH' j
    obtain ⟨H₀, hH₀, rfl⟩ := hdom H hH
    obtain ⟨H₀', hH₀', rfl⟩ := hdom H' hH'
    obtain ⟨-, hpk⟩ := hfinC H₀ hH₀
    obtain ⟨hj01, hn1, hn2⟩ := hpk H₀' hH₀'
    have hrep : ∀ i, H₀.map (Multiset.map (g2 u v)) + Multiset.replicate i {u, v} =
        (H₀ + Multiset.replicate i {0, 1}).map (Multiset.map (g2 u v)) := by
      intro i
      rw [Multiset.map_add, Multiset.map_replicate, map_uv]
    have hrep' : ∀ i, (sig 0 H₀).map (Multiset.map (g2 u v)) + Multiset.replicate i {u, v} =
        (sig 0 H₀ + Multiset.replicate i {0, 1}).map (Multiset.map (g2 u v)) := by
      intro i
      rw [Multiset.map_add, Multiset.map_replicate, map_uv]
    have hs : ∀ K, sig u (K.map (Multiset.map (g2 u v))) = (sig 0 K).map (Multiset.map (g2 u v)) := by
      intro K; have := sig_map hg K; rwa [hu] at this
    rw [hs, hs, hrep, hrep', pack_map_iff _ _ (h2_g2 huv),
      pack_map_iff _ _ (h2_g2 huv)]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · exact hj01 j (by interval_cases j <;> simp)
    · have hle : ∀ Z : Multiset (Multiset (Fin 2)), Z + Multiset.replicate 2 {0, 1} ≤
          Z + Multiset.replicate j {0, 1} := fun Z =>
        add_le_add_right ((Multiset.replicate_le_replicate _).mpr hj) Z
      exact ⟨fun hp => absurd (pack_of_le hp (hle _)) hn1,
        fun hp => absurd (pack_of_le hp (hle _)) hn2⟩

end ruleR2

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section ruleR2main

variable {α : Type*} [DecidableEq α]

/-- The isomorphism of rule R2 on non-unit models: switch the high part (`u`-degree `≥ 2`), keep
the rest. -/
def phiR2 (u : α) (N : Multiset (Multiset α)) : Multiset (Multiset α) :=
  sig u (N.filter (fun D => 2 ≤ D.count u)) + N.filter (fun D => ¬ 2 ≤ D.count u)

theorem filter_phiR2 (u : α) (N : Multiset (Multiset α))
    (hS : ∀ D ∈ sig u (N.filter (fun D => 2 ≤ D.count u)), 2 ≤ D.count u) :
    (phiR2 u N).filter (fun D => 2 ≤ D.count u) = sig u (N.filter (fun D => 2 ≤ D.count u)) ∧
    (phiR2 u N).filter (fun D => ¬ 2 ≤ D.count u) = N.filter (fun D => ¬ 2 ≤ D.count u) := by
  set S := sig u (N.filter (fun D => 2 ≤ D.count u))
  set L := N.filter (fun D => ¬ 2 ≤ D.count u)
  have a1 : S.filter (fun D => 2 ≤ D.count u) = S := Multiset.filter_eq_self.mpr hS
  have a2 : L.filter (fun D => 2 ≤ D.count u) = 0 :=
    Multiset.filter_eq_nil.mpr (fun D hD => (Multiset.mem_filter.mp hD).2)
  have a3 : S.filter (fun D => ¬ 2 ≤ D.count u) = 0 :=
    Multiset.filter_eq_nil.mpr (fun D hD h => h (hS D hD))
  have a4 : L.filter (fun D => ¬ 2 ≤ D.count u) = L :=
    Multiset.filter_eq_self.mpr (fun D hD => (Multiset.mem_filter.mp hD).2)
  unfold phiR2
  rw [Multiset.filter_add, Multiset.filter_add, a1, a2, a3, a4, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

theorem eq_uv_of_le_tb {u v : α} (huv : u ≠ v) {k e : ℕ} (he : e ≤ 1) {D : Multiset α}
    (hD : D ≤ tb u v k e) (h2 : 2 ≤ D.card) (hu : D.count u ≤ 1) : D = {u, v} := by
  have h1 := Multiset.filter_add_not (· = u) D
  rw [Multiset.filter_eq'] at h1
  have h3 : D.filter (fun a => ¬ a = u) ≤ Multiset.replicate e v := by
    have ht : (tb u v k e).filter (fun a => ¬ a = u) = Multiset.replicate e v := by
      unfold tb
      rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun a ha h => h (Multiset.eq_of_mem_replicate ha)),
        Multiset.filter_eq_self.mpr (fun a ha => by
          rw [Multiset.eq_of_mem_replicate ha]; exact Ne.symm huv), zero_add]
    have := Multiset.filter_le_filter (fun a => ¬ a = u) hD
    rwa [ht] at this
  obtain ⟨j, hj, hje⟩ := Multiset.le_replicate_iff.mp h3
  rw [hje] at h1
  have hc := congrArg Multiset.card h1
  simp only [Multiset.card_add, Multiset.card_replicate] at hc
  have e1 : D.count u = 1 := by omega
  have e2 : j = 1 := by omega
  rw [← h1, e1, e2]
  rfl

/-- Lemma E for rule R2: the shared block is `uv`. -/
theorem key_r2 {u v : α} (huv : u ≠ v) {k e : ℕ} (he : e ≤ 1) {N N' : Multiset (Multiset α)}
    (hN : ∀ D ∈ N, 2 ≤ D.card) (hN' : ∀ E ∈ N', 2 ≤ E.count u → E ≤ tb u v k e) :
    Pack N N' ↔ ∃ j, Multiset.replicate j {u, v} ≤ N.filter (fun D => ¬ 2 ≤ D.count u) ∧
      Pack (N.filter (fun D => 2 ≤ D.count u) + Multiset.replicate j {u, v})
        (N'.filter (fun D => 2 ≤ D.count u)) ∧
      Pack (N.filter (fun D => ¬ 2 ≤ D.count u) - Multiset.replicate j {u, v})
        (N'.filter (fun D => ¬ 2 ≤ D.count u)) := by
  apply gluing_pack (fun D => 2 ≤ D.count u) {u, v} hN
  · intro E hE hPE D hD2 hDE hPD
    exact eq_uv_of_le_tb huv he ((hDE.trans (hN' E hE hPE))) hD2 (by omega)
  · intro E _ hPE D hDE hPD
    exact hPE (hPD.trans (Multiset.count_le_of_le u hDE))

theorem sig_tb {u v : α} (huv : u ≠ v) {k e : ℕ} (hk : 3 ≤ k) :
    sig u {tb u v k e} = {{u, u}, tb u v (k - 1) e} := by
  have herase : (tb u v k e).erase u = tb u v (k - 1) e := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [tb, Multiset.replicate_succ, Multiset.cons_add]
  unfold sig
  rw [if_pos ⟨by simp, by simp only [Multiset.sum_singleton, count_tb huv]; omega⟩]
  simp [herase]

theorem filter_hi_add {u : α} {W R : Multiset (Multiset α)} (hW : ∀ D ∈ W, 2 ≤ D.count u)
    (hR : ∀ C ∈ R, ¬ 2 ≤ C.count u) :
    (W + R).filter (fun D => 2 ≤ D.count u) = W ∧ (W + R).filter (fun D => ¬ 2 ≤ D.count u) = R := by
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.mpr hW,
    Multiset.filter_eq_nil.mpr hR, Multiset.filter_eq_nil.mpr (fun D hD h => h (hW D hD)),
    Multiset.filter_eq_self.mpr hR]
  simp

/-- **Rule R2 of ANS-259**: for `T = u^k v^e` (`k ∈ {3, 4}`, `e ≤ 1`, `v ≠ u`) and a context `R`
whose blocks all have `u`-degree `≤ 1`, `[0̂, {T} + R] ≅ [0̂, {u², T/u} + R]`. The isomorphism acts on
non-unit blocks by `phiR2` (the elementary switch on the blocks of `u`-degree `≥ 2`, the identity
on the others), glued along the shared block `uv` (lemma E). -/
theorem ruleR2 {s s' : Multiset α} (x : MultisetPartition s) (y : MultisetPartition s') (u v : α)
    (huv : u ≠ v) (k e : ℕ) (hk : k = 3 ∨ k = 4) (he : e ≤ 1) (R : Multiset (Multiset α))
    (hR : ∀ C ∈ R, C.count u ≤ 1)
    (hx : x.blocks = tb u v k e ::ₘ R) (hy : y.blocks = {u, u} ::ₘ tb u v (k - 1) e ::ₘ R) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = phiR2 u (nonunit z.1.blocks) := by
  have hk3 : 3 ≤ k := by omega
  have hcard_tb : ∀ k', 2 ≤ k' → 2 ≤ (tb u v k' e).card := by
    intro k' h; simp only [tb, Multiset.card_add, Multiset.card_replicate]; omega
  set R' := nonunit R with hR'def
  have hR' : ∀ C ∈ R', ¬ 2 ≤ C.count u := by
    intro C hC
    have := hR C (Multiset.mem_of_le (nonunit_le R) hC)
    omega
  set Wx : Multiset (Multiset α) := {tb u v k e} with hWxdef
  set Wy : Multiset (Multiset α) := {{u, u}, tb u v (k - 1) e} with hWydef
  have hxn : nonunit x.blocks = Wx + R' := by
    rw [hx, nonunit_cons, if_pos (hcard_tb k (by omega)), hWxdef, Multiset.singleton_add]
  have hyn : nonunit y.blocks = Wy + R' := by
    have e1 : Wy + R' = {u, u} ::ₘ tb u v (k - 1) e ::ₘ R' := by
      rw [hWydef, Multiset.insert_eq_cons ({u, u} : Multiset α) {tb u v (k - 1) e},
        Multiset.cons_add, Multiset.singleton_add]
    rw [hy, nonunit_cons, if_pos (by simp), nonunit_cons, if_pos (hcard_tb (k - 1) (by omega)),
      e1]
  have hWxd : ∀ D ∈ Wx, 2 ≤ D.count u ∧ D ≤ tb u v k e := by
    intro D hD
    rw [hWxdef, Multiset.mem_singleton] at hD
    subst hD
    exact ⟨by rw [count_tb huv]; omega, le_rfl⟩
  have hWyd : ∀ D ∈ Wy, 2 ≤ D.count u ∧ D ≤ tb u v k e := by
    intro D hD
    rw [hWydef, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · refine ⟨by simp, ?_⟩
      have : ({u, u} : Multiset α) = Multiset.replicate 2 u := by simp [Multiset.replicate_succ]
      rw [this]
      exact le_add_right ((Multiset.replicate_le_replicate u).mpr (by omega))
    · refine ⟨by rw [count_tb huv]; omega, ?_⟩
      exact add_le_add_left ((Multiset.replicate_le_replicate u).mpr (by omega)) _
  -- `(W + R')` is in its own domain
  have hi_of : ∀ W : Multiset (Multiset α), (∀ D ∈ W, 2 ≤ D.count u ∧ D ≤ tb u v k e) →
      (W + R').filter (fun D => 2 ≤ D.count u) = W ∧
        (W + R').filter (fun D => ¬ 2 ≤ D.count u) = R' :=
    fun W hW => filter_hi_add (fun D hD => (hW D hD).1) hR'
  -- domain of the high part of an admissible `N`
  have dom_of : ∀ W : Multiset (Multiset α), (∀ D ∈ W, 2 ≤ D.count u ∧ D ≤ tb u v k e) →
      ∀ N : Multiset (Multiset α), (∀ D ∈ N, 2 ≤ D.card) → Pack N (W + R') →
      DomR2 u v k e W (N.filter (fun D => 2 ≤ D.count u)) := by
    intro W hW N hN hp
    rw [key_r2 huv he hN (fun E hE hPE => by
      rcases Multiset.mem_add.mp hE with h | h
      · exact (hW E h).2
      · exact absurd hPE (hR' E h))] at hp
    obtain ⟨j, -, hp1, -⟩ := hp
    rw [(hi_of W hW).1] at hp1
    refine ⟨fun D hD => ⟨(Multiset.mem_filter.mp hD).2, ?_⟩, pack_of_le hp1 (le_add_right le_rfl)⟩
    obtain ⟨E, hE, hDE⟩ := exists_le_of_pack hp1 (Multiset.mem_add.mpr (Or.inl hD))
    exact hDE.trans (hW E hE).2
  -- the switch preserves and reflects packings on one domain
  have P2 : ∀ W : Multiset (Multiset α), (W = {tb u v k e} ∨ W = {{u, u}, tb u v (k - 1) e}) →
      ∀ N N' : Multiset (Multiset α), (∀ D ∈ N, 2 ≤ D.card) → (∀ D ∈ N', 2 ≤ D.card) →
      DomR2 u v k e W (N.filter (fun D => 2 ≤ D.count u)) →
      DomR2 u v k e W (N'.filter (fun D => 2 ≤ D.count u)) →
      (Pack N N' ↔ Pack (phiR2 u N) (phiR2 u N')) := by
    intro W hW N N' hN hN' hd hd'
    have loc := r2_local huv hk he hW
    have hS := (loc.1 _ hd).2
    have hS' := (loc.1 _ hd').2
    have f := filter_phiR2 u N (fun D hD => (hS D hD).1)
    have f' := filter_phiR2 u N' (fun D hD => (hS' D hD).1)
    have hcN : ∀ D ∈ phiR2 u N, 2 ≤ D.card := by
      intro D hD
      rcases Multiset.mem_add.mp hD with h | h
      · exact (hS D h).1.trans (Multiset.count_le_card u D)
      · exact hN D (Multiset.mem_of_mem_filter h)
    rw [key_r2 huv he hN (fun E hE hPE => (hd'.1 E (Multiset.mem_filter.mpr ⟨hE, hPE⟩)).2),
      key_r2 huv he hcN (fun E hE hPE => by
        have : E ∈ (phiR2 u N').filter (fun D => 2 ≤ D.count u) :=
          Multiset.mem_filter.mpr ⟨hE, hPE⟩
        rw [f'.1] at this
        exact (hS' E this).2),
      f.1, f.2, f'.1, f'.2]
    exact exists_congr fun j => and_congr_right fun _ => and_congr_left fun _ =>
      loc.2 _ _ hd hd' j
  -- the switch exchanges the two tops
  have hdx : DomR2 u v k e Wx Wx := ⟨hWxd, pack_refl Wx⟩
  have hdy : DomR2 u v k e Wy Wy := ⟨hWyd, pack_refl Wy⟩
  have locx := r2_local huv hk he (W := Wx) (Or.inl rfl)
  have hsx : sig u Wx = Wy := sig_tb huv hk3
  have hsy : sig u Wy = Wx := by rw [← hsx]; exact (locx.1 Wx hdx).1
  have hΦx : phiR2 u (Wx + R') = Wy + R' := by
    unfold phiR2; rw [(hi_of Wx hWxd).1, (hi_of Wx hWxd).2, hsx]
  have hΦy : phiR2 u (Wy + R') = Wx + R' := by
    unfold phiR2; rw [(hi_of Wy hWyd).1, (hi_of Wy hWyd).2, hsy]
  have hcx : ∀ D ∈ Wx + R', 2 ≤ D.card := by
    rw [← hxn]; intro D hD; exact (Multiset.mem_filter.mp hD).2
  have hcy : ∀ D ∈ Wy + R', 2 ≤ D.card := by
    rw [← hyn]; intro D hD; exact (Multiset.mem_filter.mp hD).2
  have hdx' : DomR2 u v k e Wx ((Wx + R').filter (fun D => 2 ≤ D.count u)) := by
    rw [(hi_of Wx hWxd).1]; exact hdx
  have hdy' : DomR2 u v k e Wy ((Wy + R').filter (fun D => 2 ≤ D.count u)) := by
    rw [(hi_of Wy hWyd).1]; exact hdy
  -- involution on each domain
  have inv : ∀ W : Multiset (Multiset α), (W = {tb u v k e} ∨ W = {{u, u}, tb u v (k - 1) e}) →
      ∀ N, DomR2 u v k e W (N.filter (fun D => 2 ≤ D.count u)) → phiR2 u (phiR2 u N) = N := by
    intro W hW N hd
    have loc := r2_local huv hk he hW
    have f := filter_phiR2 u N (fun D hD => ((loc.1 _ hd).2 D hD).1)
    rw [show phiR2 u (phiR2 u N) = sig u ((phiR2 u N).filter (fun D => 2 ≤ D.count u)) +
      (phiR2 u N).filter (fun D => ¬ 2 ≤ D.count u) from rfl, f.1, f.2, (loc.1 _ hd).1, Multiset.filter_add_not]
  refine iic_iso_of_nm x y (phiR2 u) (phiR2 u) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro N ⟨hc, hp⟩
    rw [hxn] at hp
    refine ⟨?_, ?_⟩
    · intro D hD
      rcases Multiset.mem_add.mp hD with h | h
      · exact ((r2_local huv hk he (Or.inl rfl)).1 _ (dom_of Wx hWxd N hc hp)).2 D h |>.1.trans
          (Multiset.count_le_card u D)
      · exact hc D (Multiset.mem_of_mem_filter h)
    · rw [hyn, ← hΦx]
      exact (P2 Wx (Or.inl rfl) N _ hc hcx (dom_of Wx hWxd N hc hp) hdx').mp hp
  · rintro N ⟨hc, hp⟩
    rw [hyn] at hp
    refine ⟨?_, ?_⟩
    · intro D hD
      rcases Multiset.mem_add.mp hD with h | h
      · exact ((r2_local huv hk he (Or.inr rfl)).1 _ (dom_of Wy hWyd N hc hp)).2 D h |>.1.trans
          (Multiset.count_le_card u D)
      · exact hc D (Multiset.mem_of_mem_filter h)
    · rw [hxn, ← hΦy]
      exact (P2 Wy (Or.inr rfl) N _ hc hcy (dom_of Wy hWyd N hc hp) hdy').mp hp
  · rintro N ⟨hc, hp⟩
    rw [hxn] at hp
    exact inv Wx (Or.inl rfl) N (dom_of Wx hWxd N hc hp)
  · rintro N ⟨hc, hp⟩
    rw [hyn] at hp
    exact inv Wy (Or.inr rfl) N (dom_of Wy hWyd N hc hp)
  · rintro N N' ⟨hc, hp⟩ ⟨hc', hp'⟩ h
    rw [hxn] at hp hp'
    exact (P2 Wx (Or.inl rfl) N N' hc hc' (dom_of Wx hWxd N hc hp)
      (dom_of Wx hWxd N' hc' hp')).mp h
  · rintro N N' ⟨hc, hp⟩ ⟨hc', hp'⟩ h
    rw [hyn] at hp hp'
    exact (P2 Wy (Or.inr rfl) N N' hc hc' (dom_of Wy hWyd N hc hp)
      (dom_of Wy hWyd N' hc' hp')).mp h

end ruleR2main

end OMA.S_oeis_a369713

/-! ### Axioms of the main results of this file -/

#print axioms OMA.S_oeis_a369713.ruleR3G
#print axioms OMA.S_oeis_a369713.cex_iso
#print axioms OMA.S_oeis_a369713.ruleStep_cexOrb
#print axioms OMA.S_oeis_a369713.cex_not_ruleEquiv
#print axioms OMA.S_oeis_a369713.exists_maxBlock
#print axioms OMA.S_oeis_a369713.condA_symm
#print axioms OMA.S_oeis_a369713.localIso_of_condA
#print axioms OMA.S_oeis_a369713.condA_of_localIso
#print axioms OMA.S_oeis_a369713.theoremG
#print axioms OMA.S_oeis_a369713.iicRestrict
#print axioms OMA.S_oeis_a369713.iic_simple_iso
#print axioms OMA.S_oeis_a369713.theoremC_step
#print axioms OMA.S_oeis_a369713.iic_iso_of_nm
#print axioms OMA.S_oeis_a369713.pack_add
#print axioms OMA.S_oeis_a369713.pack_refl
#print axioms OMA.S_oeis_a369713.exists_le_of_pack
#print axioms OMA.S_oeis_a369713.pack_of_le
#print axioms OMA.S_oeis_a369713.gluing_pack
#print axioms OMA.S_oeis_a369713.pack_iff_packL
#print axioms OMA.S_oeis_a369713.r2Finite
#print axioms OMA.S_oeis_a369713.sig_map
#print axioms OMA.S_oeis_a369713.pack_map_iff
#print axioms OMA.S_oeis_a369713.mem_candHi
#print axioms OMA.S_oeis_a369713.r2_local
#print axioms OMA.S_oeis_a369713.eq_uv_of_le_tb
#print axioms OMA.S_oeis_a369713.key_r2
#print axioms OMA.S_oeis_a369713.sig_tb
#print axioms OMA.S_oeis_a369713.filter_phiR2
#print axioms OMA.S_oeis_a369713.ruleR2
