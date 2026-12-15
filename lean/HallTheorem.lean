import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic

/-!
# Philip Hall's theorem on the Möbius function

For `x < y` in a locally finite partial order,
`μ(x, y) = ∑_{i ≥ 1} (-1)^i c_i(x, y)`, where `c_i(x, y)` is the number of chains
`x = z_0 < z_1 < ⋯ < z_i = y`. Such a chain is the same as a subset of the open interval
`Ioo x y` with `i - 1` elements that is a chain, so `c_i` is counted that way here, which is
also the number of `(i - 2)`-dimensional faces of the order complex of `Ioo x y`.

As a corollary, `μ(x, y)` is the reduced Euler characteristic of the order complex of
`Ioo x y`, defined as the alternating sum of the numbers of chains (no homology is used).

The Möbius function is Mathlib's `IncidenceAlgebra.mu`. This is a formalization of a
classical theorem.
-/

open Finset IncidenceAlgebra

namespace HallTheorem

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α]

/-- A finite set is a chain (Mathlib's `IsChain` for `≤`, on the underlying set). -/
def IsChainFinset (s : Finset α) : Prop := IsChain (· ≤ ·) (s : Set α)

/-- Being a chain is decidable for a finite set. -/
instance decidableIsChainFinset : DecidablePred (IsChainFinset (α := α)) := fun s =>
  decidable_of_iff (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ≤ y ∨ y ≤ x) (by
    simp only [IsChainFinset, IsChain, Set.Pairwise, Finset.mem_coe])

/-- The subsets of the open interval `Ioo x y` that are chains: the faces of the order complex
of `Ioo x y`, together with the empty face. -/
def chainsIoo (x y : α) : Finset (Finset α) :=
  (Ioo x y).powerset.filter IsChainFinset

/-- The number of subsets of `Ioo x y` with `k` elements that are chains. -/
def chainCount (x y : α) (k : ℕ) : ℕ := ((chainsIoo x y).filter fun s => s.card = k).card

/-- The number `c_i(x, y)` of chains `x = z_0 < z_1 < ⋯ < z_i = y` of length `i`: for
`i = 0` it is `1` if `x = y` and `0` otherwise; for `i ≥ 1` it is the number of subsets of
`Ioo x y` with `i - 1` elements that are chains (and `0` unless `x < y`). -/
def numChains (x y : α) : ℕ → ℕ
  | 0 => if x = y then 1 else 0
  | i + 1 => if x ≤ y ∧ x ≠ y then chainCount x y i else 0

theorem mem_chainsIoo {x y : α} {s : Finset α} :
    s ∈ chainsIoo x y ↔ s ⊆ Ioo x y ∧ IsChain (· ≤ ·) (s : Set α) := by
  simp [chainsIoo, IsChainFinset]

/-- The signed sum of chains of `Ioo x y`: `∑_s (-1)^(#s + 1)`. -/
def hallSum (𝕜 : Type*) [Ring 𝕜] (x y : α) : 𝕜 :=
  ∑ s ∈ chainsIoo x y, (-1 : 𝕜) ^ (s.card + 1)

/-- Every nonempty chain of `Ioo x z` has a greatest element `m`, and removing it leaves a
chain of `Ioo x m`. -/
private theorem exists_top_of_chain {x z : α} {s : Finset α} (hs : s ∈ chainsIoo x z)
    (hne : s.Nonempty) : ∃ m ∈ Ioo x z, ∃ t ∈ chainsIoo x m, s = insert m t := by
  rw [mem_chainsIoo] at hs
  obtain ⟨m, hm⟩ := s.exists_maximal hne
  have hms : m ∈ s := hm.prop
  have hlt : ∀ w ∈ s, w ≠ m → w < m := by
    intro w hw hwm
    rcases hs.2 (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hms) hwm with h | h
    · exact lt_of_le_of_ne h hwm
    · exact absurd (le_antisymm (hm.le_of_ge hw h) h) hwm
  refine ⟨m, hs.1 hms, s.erase m, ?_, (Finset.insert_erase hms).symm⟩
  rw [mem_chainsIoo]
  refine ⟨fun w hw => ?_, hs.2.mono (by simp)⟩
  obtain ⟨hwm, hws⟩ := Finset.mem_erase.mp hw
  exact Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp (hs.1 hws)).1, hlt w hws hwm⟩

private theorem insert_mem_chainsIoo {x z m : α} (hm : m ∈ Ioo x z) {t : Finset α}
    (ht : t ∈ chainsIoo x m) : insert m t ∈ chainsIoo x z := by
  rw [mem_chainsIoo] at ht ⊢
  have hmz := Finset.mem_Ioo.mp hm
  refine ⟨Finset.insert_subset hm fun w hw => ?_, ?_⟩
  · have := Finset.mem_Ioo.mp (ht.1 hw)
    exact Finset.mem_Ioo.mpr ⟨this.1, this.2.trans hmz.2⟩
  · rw [Finset.coe_insert]
    exact ht.2.insert fun w hw _ => Or.inr (Finset.mem_Ioo.mp (ht.1 hw)).2.le

private theorem not_mem_of_mem_chainsIoo {x m : α} {t : Finset α} (ht : t ∈ chainsIoo x m) :
    m ∉ t := fun h => (lt_irrefl m) (Finset.mem_Ioo.mp ((mem_chainsIoo.mp ht).1 h)).2

/-- The recursion satisfied by `hallSum`: decompose a nonempty chain by its greatest element. -/
theorem hallSum_eq (𝕜 : Type*) [Ring 𝕜] (x z : α) :
    hallSum 𝕜 x z = -(1 + ∑ m ∈ Ioo x z, hallSum 𝕜 x m) := by
  classical
  have hempty : (∅ : Finset α) ∈ chainsIoo x z := mem_chainsIoo.mpr ⟨by simp, by simp⟩
  have hsplit : chainsIoo x z = insert ∅ ((Ioo x z).biUnion fun m =>
      (chainsIoo x m).image (insert m)) := by
    ext s
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hs
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · obtain ⟨m, hm, t, ht, rfl⟩ := exists_top_of_chain hs hne
        exact Or.inr ⟨m, hm, t, ht, rfl⟩
    · rintro (rfl | ⟨m, hm, t, ht, rfl⟩)
      · exact hempty
      · exact insert_mem_chainsIoo hm ht
  have hnot : (∅ : Finset α) ∉ (Ioo x z).biUnion fun m => (chainsIoo x m).image (insert m) := by
    simp only [Finset.mem_biUnion, Finset.mem_image, not_exists, not_and]
    intro m _ t _ h
    exact Finset.insert_ne_empty m t h
  have hdisj : Set.PairwiseDisjoint (↑(Ioo x z) : Set α)
      (fun m => (chainsIoo x m).image (insert m)) := by
    intro m _ m' _ hmm'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', he⟩ := Finset.mem_image.mp hs'
    -- `m` is the greatest element of `insert m t`, and `m'` that of `insert m' t'`
    have h1 : m' ∈ insert m t := by rw [← he]; exact Finset.mem_insert_self _ _
    have h2 : m ∈ insert m' t' := by rw [he]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp h1 with h | h
    · exact hmm' h.symm
    rcases Finset.mem_insert.mp h2 with h' | h'
    · exact hmm' h'
    have a1 := (Finset.mem_Ioo.mp ((mem_chainsIoo.mp ht).1 h)).2
    have a2 := (Finset.mem_Ioo.mp ((mem_chainsIoo.mp ht').1 h')).2
    exact lt_asymm a1 a2
  rw [hallSum, hsplit, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]
  simp only [Finset.card_empty, zero_add, pow_one]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_image (fun t ht t' ht' h => ?_), hallSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.card_insert_of_notMem (not_mem_of_mem_chainsIoo ht), pow_succ, mul_neg_one]
  · have hm := not_mem_of_mem_chainsIoo ht
    have hm' := not_mem_of_mem_chainsIoo ht'
    rw [← Finset.erase_insert hm, h, Finset.erase_insert hm']

/-- Hall's theorem, as a signed sum over chains: for `x < y`,
`μ(x, y) = ∑_{s ⊆ Ioo x y chain} (-1)^(#s + 1)`. -/
theorem mu_eq_hallSum (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = hallSum 𝕜 x y := by
  induction hn : (Ico x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rw [mu_eq_neg_sum_Ico_of_ne hxy.ne, ← Finset.Ioo_insert_left hxy,
      Finset.sum_insert Finset.left_notMem_Ioo, mu_self, hallSum_eq]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ioo.mp hm
    refine ih _ ?_ hm'.1 rfl
    rw [← hn]
    refine Finset.card_lt_card ⟨Finset.Ico_subset_Ico_right hm'.2.le, fun h => ?_⟩
    have := h (Finset.mem_Ico.mpr ⟨hm'.1.le, hm'.2⟩)
    exact lt_irrefl m (Finset.mem_Ico.mp this).2

/-- Grouping the signed sum by the number of elements. -/
theorem hallSum_eq_sum_chainCount (𝕜 : Type*) [Ring 𝕜] (x y : α) :
    hallSum 𝕜 x y =
      ∑ k ∈ range ((Ioo x y).card + 1), (-1 : 𝕜) ^ (k + 1) * (chainCount x y k : 𝕜) := by
  have hmaps : ∀ s ∈ chainsIoo x y, s.card ∈ range ((Ioo x y).card + 1) := by
    intro s hs
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_card (mem_chainsIoo.mp hs).1
  rw [hallSum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2], Finset.sum_const,
    nsmul_eq_mul]
  exact (Nat.cast_commute _ _).eq

/-- **Philip Hall's theorem.** For `x < y` in a locally finite partial order,
`μ(x, y) = ∑_{i ≥ 1} (-1)^i c_i(x, y)`, where `c_i(x, y) = numChains x y i` is the number of
chains `x = z_0 < ⋯ < z_i = y`, counted as the subsets of `Ioo x y` with `i - 1` elements that
are chains. (Chains longer than `#(Ioo x y) + 1` do not exist.) -/
theorem hall_theorem (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = ∑ i ∈ Icc 1 ((Ioo x y).card + 1), (-1 : 𝕜) ^ i * (numChains x y i : 𝕜) := by
  rw [mu_eq_hallSum 𝕜 hxy, hallSum_eq_sum_chainCount, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ => ?_
  rw [add_comm 1 k]
  simp [numChains, hxy.le, hxy.ne]

/-- Hall's theorem including the case `x = y`: for `x ≤ y`,
`μ(x, y) = ∑_{i ≥ 0} (-1)^i c_i(x, y)` (with `c_0(x, y) = 1` iff `x = y`). -/
theorem hall_theorem_of_le (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x ≤ y) :
    mu 𝕜 x y = ∑ i ∈ range ((Ioo x y).card + 2), (-1 : 𝕜) ^ i * (numChains x y i : 𝕜) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp [numChains, Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', hall_theorem 𝕜 hlt, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp only [numChains, if_neg hlt.ne, Nat.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr (by simp) fun k _ => ?_
    rw [add_comm 1 k]

/-- The reduced Euler characteristic of the order complex of `Ioo x y`, defined as the
alternating count of chains: `-1 + ∑_{j ≥ 0} (-1)^j · #(chains of Ioo x y with j + 1
elements)` (faces of dimension `j`). -/
def reducedEulerChar (𝕜 : Type*) [Ring 𝕜] (x y : α) : 𝕜 :=
  -1 + ∑ j ∈ range (Ioo x y).card, (-1 : 𝕜) ^ j * (chainCount x y (j + 1) : 𝕜)

theorem chainCount_zero (x y : α) : chainCount x y 0 = 1 := by
  rw [chainCount, Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨mem_chainsIoo.mpr ⟨by simp, by simp⟩, rfl⟩

/-- **Corollary.** For `x < y`, the Möbius function `μ(x, y)` equals the reduced Euler
characteristic of the order complex of the open interval `Ioo x y`. -/
theorem mu_eq_reducedEulerChar (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = reducedEulerChar 𝕜 x y := by
  rw [mu_eq_hallSum 𝕜 hxy, hallSum_eq_sum_chainCount, Finset.sum_range_succ', chainCount_zero,
    reducedEulerChar, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]

/-! ### Small examples -/

/-- Chains from `∅` to `univ` in the Boolean lattice of subsets of a three-element set:
`c_0 = 0`, `c_1 = 1`, `c_2 = 6`, `c_3 = 6`, `c_4 = 0`. -/
theorem boolean3_numChains :
    (List.range 5).map (numChains (∅ : Finset (Fin 3)) Finset.univ) = [0, 1, 6, 6, 0] ∧
      (Ioo (∅ : Finset (Fin 3)) Finset.univ).card = 6 := by
  decide

/-- Hall's theorem on the Boolean lattice of rank three: `μ(∅, univ) = -1 + 6 - 6 = -1`. -/
theorem boolean3_mu : mu ℤ (∅ : Finset (Fin 3)) Finset.univ = -1 := by
  have h : (∅ : Finset (Fin 3)) < Finset.univ := by decide
  rw [hall_theorem ℤ h]
  decide

/-- A four-element chain `0 < 1 < 2 < 3`: `c_1 = 1`, `c_2 = 2`, `c_3 = 1`, so
`μ(0, 3) = -1 + 2 - 1 = 0`. -/
theorem fin4_mu : mu ℤ (0 : Fin 4) 3 = 0 := by
  rw [hall_theorem ℤ (by decide : (0 : Fin 4) < 3)]
  decide

end HallTheorem

#print axioms HallTheorem.mem_chainsIoo
#print axioms HallTheorem.hallSum_eq
#print axioms HallTheorem.mu_eq_hallSum
#print axioms HallTheorem.hallSum_eq_sum_chainCount
#print axioms HallTheorem.hall_theorem
#print axioms HallTheorem.hall_theorem_of_le
#print axioms HallTheorem.chainCount_zero
#print axioms HallTheorem.mu_eq_reducedEulerChar
#print axioms HallTheorem.boolean3_numChains
#print axioms HallTheorem.boolean3_mu
#print axioms HallTheorem.fin4_mu
