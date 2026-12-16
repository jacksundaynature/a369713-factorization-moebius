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
