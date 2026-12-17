import GenDefs

/-!
# Products of general intervals (Proposition 2.6)

If `W = W₁ + W₂`, `y = y₁ + y₂`, every realization of `y` splits into realizations of `y₁` by
`W₁` and of `y₂` by `W₂` (P1), and `(Z₁, Z₂) ↦ Z₁ + Z₂` is injective (P2), then this map is an
order isomorphism `[W₁, y₁] × [W₂, y₂] ≃o [W, y]` (`prod_iso`). Chains `W ≤ Z ≤ Z' ≤ y` are
written as a four-level multiset `N` (`lev0`–`lev3`); the realization of `y` they give is
`real N`.
-/

namespace OMA.S_oeis_a369713.Gen

theorem sum_map_map {β γ : Type*} (f : β → γ) (X : Multiset (Multiset β)) :
    (X.map (Multiset.map f)).sum = X.sum.map f := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons b X ih => simp [ih]

variable {α : Type*} [AddCommMonoid α]

theorem vrefines_add {X Y X' Y' : Multiset α} (h : VRefines X Y) (h' : VRefines X' Y') :
    VRefines (X + X') (Y + Y') := by
  obtain ⟨P, rfl, rfl⟩ := h
  obtain ⟨P', rfl, rfl⟩ := h'
  exact ⟨P + P', by simp, by simp⟩

/-! ### Chains as four-level multisets -/

/-- The sum of the sums of a multiset of blocks. -/
def g2 (b : Multiset (Multiset α)) : α := (b.map Multiset.sum).sum

def lev0 (N : Multiset (Multiset (Multiset (Multiset α)))) : Multiset α := N.sum.sum.sum
def lev1 (N : Multiset (Multiset (Multiset (Multiset α)))) : Multiset α :=
  N.sum.sum.map Multiset.sum
def lev2 (N : Multiset (Multiset (Multiset (Multiset α)))) : Multiset α := N.sum.map g2
def lev3 (N : Multiset (Multiset (Multiset (Multiset α)))) : Multiset α :=
  N.map (fun c => (c.map g2).sum)
def real (N : Multiset (Multiset (Multiset (Multiset α)))) : Multiset (Multiset α) :=
  N.map (fun c => c.sum.sum)

section lev

variable (N N' : Multiset (Multiset (Multiset (Multiset α))))

theorem lev0_add : lev0 (N + N') = lev0 N + lev0 N' := by simp [lev0]
theorem lev1_add : lev1 (N + N') = lev1 N + lev1 N' := by simp [lev1]
theorem lev2_add : lev2 (N + N') = lev2 N + lev2 N' := by simp [lev2]
theorem lev3_add : lev3 (N + N') = lev3 N + lev3 N' := by simp [lev3]

theorem v01 : VRefines (lev0 N) (lev1 N) := ⟨N.sum.sum, rfl, rfl⟩

theorem v12 : VRefines (lev1 N) (lev2 N) := by
  refine ⟨N.sum.map (Multiset.map Multiset.sum), sum_map_map _ _, ?_⟩
  rw [Multiset.map_map]; rfl

theorem v23 : VRefines (lev2 N) (lev3 N) := by
  refine ⟨N.map (Multiset.map g2), sum_map_map _ _, ?_⟩
  rw [Multiset.map_map]; rfl

theorem g2_eq (b : Multiset (Multiset α)) : g2 b = b.sum.sum := by
  unfold g2; rw [sum_sum_eq]

theorem sum3 (c : Multiset (Multiset (Multiset α))) : c.sum.sum.sum = (c.map g2).sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons b c ih => simp [ih, g2_eq]

theorem real_sum : (real N).sum = lev0 N := by
  unfold real lev0
  induction N using Multiset.induction_on with
  | empty => simp
  | cons c N ih => simp [ih, sum_sum_eq]

theorem real_map : (real N).map Multiset.sum = lev3 N := by
  unfold real lev3
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl (fun c _ => sum3 c)

theorem real_ne (h : 0 ∉ lev3 N) : ∀ B ∈ real N, B ≠ 0 := by
  intro B hB h0
  apply h
  rw [← real_map]
  exact Multiset.mem_map.mpr ⟨B, hB, by rw [h0, Multiset.sum_zero]⟩

end lev

theorem chain {W Z Z' y : Multiset α} (h1 : VRefines W Z) (h2 : VRefines Z Z')
    (h3 : VRefines Z' y) : ∃ N, lev0 N = W ∧ lev1 N = Z ∧ lev2 N = Z' ∧ lev3 N = y := by
  obtain ⟨P, rfl, rfl⟩ := h1
  obtain ⟨Q, hQ, rfl⟩ := h2
  obtain ⟨PP, rfl, rfl⟩ := lift_nested hQ
  obtain ⟨S, hS, rfl⟩ := h3
  have hS' : S.sum = PP.map g2 := by
    rw [hS, Multiset.map_map]; rfl
  obtain ⟨N, rfl, rfl⟩ := lift_nested hS'
  refine ⟨N, rfl, rfl, by unfold lev2; rw [Multiset.map_map]; rfl, ?_⟩
  unfold lev3
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl (fun c _ => by simp [Function.comp_def, sum_map_map])

/-! ### The product -/

section prod

variable {W₁ W₂ y₁ y₂ : Multiset α}

/-- The natural map `[W₁, y₁] × [W₂, y₂] → [W₁ + W₂, y₁ + y₂]`. -/
def prodMap (p : GInt W₁ y₁ × GInt W₂ y₂) : GInt (W₁ + W₂) (y₁ + y₂) :=
  ⟨p.1.val + p.2.val, by
    rw [Multiset.mem_add]; rintro (h | h)
    · exact p.1.2.1 h
    · exact p.2.2.1 h,
   vrefines_add p.1.2.2.1 p.2.2.2.1, vrefines_add p.1.2.2.2 p.2.2.2.2⟩

theorem prodMap_mono {p q : GInt W₁ y₁ × GInt W₂ y₂} (h : p ≤ q) : prodMap p ≤ prodMap q :=
  vrefines_add h.1 h.2

theorem not_mem_of_le {A B : Multiset α} (hB : (0 : α) ∉ A + B) : (0 : α) ∉ A :=
  fun h => hB (Multiset.mem_add.mpr (Or.inl h))

/-- **Decomposition.** Under (P1), `Z ≤ Z'` in `[W, y]` splits into `A₁ ≤ B₁` and `A₂ ≤ B₂`. -/
theorem decomp (hy : (0 : α) ∉ y₁ + y₂)
    (hP1 : ∀ R, IsReal (W₁ + W₂) (y₁ + y₂) R →
      ∃ R₁ R₂, R = R₁ + R₂ ∧ IsReal W₁ y₁ R₁ ∧ IsReal W₂ y₂ R₂)
    {Z Z' : GInt (W₁ + W₂) (y₁ + y₂)} (h : Z ≤ Z') :
    ∃ p q : GInt W₁ y₁ × GInt W₂ y₂, p ≤ q ∧ prodMap p = Z ∧ prodMap q = Z' := by
  obtain ⟨N, h0, h1, h2, h3⟩ := chain Z.2.2.1 h Z'.2.2.2
  have hR : IsReal (W₁ + W₂) (y₁ + y₂) (real N) :=
    ⟨real_ne N (h3 ▸ hy), by rw [real_sum, h0], by rw [real_map, h3]⟩
  obtain ⟨R₁, R₂, hR12, hR1, hR2⟩ := hP1 _ hR
  have hR12' : N.map (fun c => c.sum.sum) = R₁ + R₂ := hR12
  obtain ⟨N₁, N₂, rfl, e1, e2⟩ := map_eq_add_lift hR12'
  change real N₁ = R₁ at e1
  change real N₂ = R₂ at e2
  have w1 : lev0 N₁ = W₁ := by rw [← real_sum]; exact (congrArg Multiset.sum e1).trans hR1.2.1
  have w2 : lev0 N₂ = W₂ := by rw [← real_sum]; exact (congrArg Multiset.sum e2).trans hR2.2.1
  have t1 : lev3 N₁ = y₁ := by
    rw [← real_map]; exact (congrArg (Multiset.map Multiset.sum) e1).trans hR1.2.2
  have t2 : lev3 N₂ = y₂ := by
    rw [← real_map]; exact (congrArg (Multiset.map Multiset.sum) e2).trans hR2.2.2
  have z1 : (0 : α) ∉ lev1 N₁ + lev1 N₂ := by rw [← lev1_add, h1]; exact Z.2.1
  have z2 : (0 : α) ∉ lev2 N₁ + lev2 N₂ := by rw [← lev2_add, h2]; exact Z'.2.1
  have z1' : (0 : α) ∉ lev1 N₂ + lev1 N₁ := by rwa [add_comm]
  have z2' : (0 : α) ∉ lev2 N₂ + lev2 N₁ := by rwa [add_comm]
  let A₁ : GInt W₁ y₁ := ⟨lev1 N₁, not_mem_of_le z1, w1 ▸ v01 N₁,
    t1 ▸ vrefines_trans (v12 N₁) (v23 N₁)⟩
  let A₂ : GInt W₂ y₂ := ⟨lev1 N₂, not_mem_of_le z1', w2 ▸ v01 N₂,
    t2 ▸ vrefines_trans (v12 N₂) (v23 N₂)⟩
  let B₁ : GInt W₁ y₁ := ⟨lev2 N₁, not_mem_of_le z2, w1 ▸ vrefines_trans (v01 N₁) (v12 N₁),
    t1 ▸ v23 N₁⟩
  let B₂ : GInt W₂ y₂ := ⟨lev2 N₂, not_mem_of_le z2', w2 ▸ vrefines_trans (v01 N₂) (v12 N₂),
    t2 ▸ v23 N₂⟩
  refine ⟨(A₁, A₂), (B₁, B₂), ⟨v12 N₁, v12 N₂⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · show lev1 N₁ + lev1 N₂ = Z.val; rw [← lev1_add, h1]
  · show lev2 N₁ + lev2 N₂ = Z'.val; rw [← lev2_add, h2]

theorem prod_iso_of_inj (hy : (0 : α) ∉ y₁ + y₂)
    (hP1 : ∀ R, IsReal (W₁ + W₂) (y₁ + y₂) R →
      ∃ R₁ R₂, R = R₁ + R₂ ∧ IsReal W₁ y₁ R₁ ∧ IsReal W₂ y₂ R₂)
    (inj : Function.Injective (prodMap (W₁ := W₁) (W₂ := W₂) (y₁ := y₁) (y₂ := y₂))) :
    ∃ e : GInt W₁ y₁ × GInt W₂ y₂ ≃o GInt (W₁ + W₂) (y₁ + y₂),
      ∀ p, (e p).val = p.1.val + p.2.val := by
  have surj : Function.Surjective (prodMap (W₁ := W₁) (W₂ := W₂) (y₁ := y₁) (y₂ := y₂)) := by
    intro Z
    obtain ⟨p, -, -, hp, -⟩ := decomp hy hP1 (le_refl Z)
    exact ⟨p, hp⟩
  refine ⟨{ toEquiv := Equiv.ofBijective _ ⟨inj, surj⟩, map_rel_iff' := ?_ }, fun p => rfl⟩
  intro p q
  show prodMap p ≤ prodMap q ↔ p ≤ q
  refine ⟨fun h => ?_, prodMap_mono⟩
  obtain ⟨p', q', hle, hp, hq⟩ := decomp hy hP1 h
  rw [← inj hp, ← inj hq]
  exact hle

/-- **Proposition 2.6**, with (P2) as injectivity of the natural map. -/
theorem prod_iso (hy : (0 : α) ∉ y₁ + y₂)
    (hP1 : ∀ R, IsReal (W₁ + W₂) (y₁ + y₂) R →
      ∃ R₁ R₂, R = R₁ + R₂ ∧ IsReal W₁ y₁ R₁ ∧ IsReal W₂ y₂ R₂)
    (hP2 : Function.Injective (fun p : GInt W₁ y₁ × GInt W₂ y₂ => p.1.val + p.2.val)) :
    ∃ e : GInt W₁ y₁ × GInt W₂ y₂ ≃o GInt (W₁ + W₂) (y₁ + y₂),
      ∀ p, (e p).val = p.1.val + p.2.val :=
  prod_iso_of_inj hy hP1 (fun p q h => hP2 (congrArg Subtype.val h))

/-- Intervals are finite. -/
theorem gint_finite [DecidableEq α] (W y : Multiset α) : Finite (GInt W y) := by
  let S : Multiset α := W.card • W.powerset.map Multiset.sum
  have hle : ∀ Z : GInt W y, Z.val ≤ S := by
    intro Z
    rw [Multiset.le_iff_count]
    intro v
    by_cases hv : v ∈ Z.val
    · obtain ⟨P, hP, hZ⟩ := Z.2.2.1
      have hvS : v ∈ W.powerset.map Multiset.sum := by
        rw [← hZ] at hv
        obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hv
        exact Multiset.mem_map.mpr ⟨B, Multiset.mem_powerset.mpr
          (hP ▸ Multiset.le_sum_of_mem hB), rfl⟩
      have h1 := Multiset.count_pos.mpr hvS
      have h2 := Multiset.count_le_card v Z.val
      have h3 := (vrefines_card Z.2.2.1 Z.2.1).1
      simp only [S, Multiset.count_nsmul]
      nlinarith
    · rw [Multiset.count_eq_zero.mpr hv]; exact Nat.zero_le _
  refine Finite.of_injective (β := (S.powerset.toFinset : Set (Multiset α)))
    (fun Z => ⟨Z.val, by simpa using hle Z⟩) ?_
  intro Z Z' h
  exact Subtype.ext (congrArg (fun w : (S.powerset.toFinset : Set (Multiset α)) => w.val) h)

/-- **Proposition 2.6**, with (P2) as the equality of the numbers of elements. -/
theorem prod_iso_card [DecidableEq α] (hy : (0 : α) ∉ y₁ + y₂)
    (hP1 : ∀ R, IsReal (W₁ + W₂) (y₁ + y₂) R →
      ∃ R₁ R₂, R = R₁ + R₂ ∧ IsReal W₁ y₁ R₁ ∧ IsReal W₂ y₂ R₂)
    (hP2 : Nat.card (GInt (W₁ + W₂) (y₁ + y₂)) = Nat.card (GInt W₁ y₁) * Nat.card (GInt W₂ y₂)) :
    ∃ e : GInt W₁ y₁ × GInt W₂ y₂ ≃o GInt (W₁ + W₂) (y₁ + y₂),
      ∀ p, (e p).val = p.1.val + p.2.val := by
  have := gint_finite W₁ y₁
  have := gint_finite W₂ y₂
  have surj : Function.Surjective (prodMap (W₁ := W₁) (W₂ := W₂) (y₁ := y₁) (y₂ := y₂)) := by
    intro Z
    obtain ⟨p, -, -, hp, -⟩ := decomp hy hP1 (le_refl Z)
    exact ⟨p, hp⟩
  have hc : Nat.card (GInt W₁ y₁ × GInt W₂ y₂) ≤ Nat.card (GInt (W₁ + W₂) (y₁ + y₂)) := by
    rw [Nat.card_prod, hP2]
  exact prod_iso_of_inj hy hP1 (surj.bijective_of_nat_card_le hc).1

end prod

end OMA.S_oeis_a369713.Gen

#print axioms OMA.S_oeis_a369713.Gen.prod_iso
#print axioms OMA.S_oeis_a369713.Gen.prod_iso_card
