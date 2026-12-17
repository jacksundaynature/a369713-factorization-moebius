import GenCov

/-!
# Lemma 1.1 and Theorem 2.3 (local gluings)

Families of groups are multisets of multisets. `Packs z E` is `z ⪯ E`, `br W z` is `[z]`,
`Real2 W y E` is a realization listing only its classes with at least two elements, and
`DSet W y` is `D(W, y)`.
-/

namespace OMA.S_oeis_a369713.Gen

section glue

variable {α : Type*} [AddCancelCommMonoid α] [DecidableEq α]

/-- `z ⪯ E`: the members of `z` can be distributed over the members of `E` so that the content
given to each `T ∈ E` is contained in `T`. -/
def Packs (z E : Multiset (Multiset α)) : Prop :=
  ∃ Q : Multiset (Multiset (Multiset α) × Multiset α),
    (Q.map Prod.fst).sum = z ∧ Q.map Prod.snd = E ∧ ∀ p ∈ Q, p.1.sum ≤ p.2

/-- `[z] = (W - C(z)) + {σ(g) : g ∈ z}`. -/
def br (W : Multiset α) (z : Multiset (Multiset α)) : Multiset α :=
  (W - z.sum) + z.map Multiset.sum

/-- A realization of `y`, listing only the classes with at least two elements. -/
def Real2 (W y : Multiset α) (E : Multiset (Multiset α)) : Prop :=
  (∀ g ∈ E, 2 ≤ g.card) ∧ E.sum ≤ W ∧ br W E = y

/-- `D(W, y)`: the families of groups that pack into a realization. -/
def DSet (W y : Multiset α) : Set (Multiset (Multiset α)) :=
  {z | (∀ g ∈ z, 2 ≤ g.card) ∧ ∃ R, Real2 W y R ∧ Packs z R}

/-! ### Multiset arithmetic -/

theorem sum_tsub_of_le {ι : Type*} (Q : Multiset ι) (a b : ι → Multiset α)
    (h : ∀ p ∈ Q, a p ≤ b p) :
    (Q.map fun p => b p - a p).sum = (Q.map b).sum - (Q.map a).sum := by
  have e : (Q.map fun p => b p - a p).sum + (Q.map a).sum = (Q.map b).sum := by
    rw [← Multiset.sum_map_add]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => tsub_add_cancel_of_le (h p hp))
  rw [← e, add_tsub_cancel_right]

theorem sum_le_sum_of_le {ι : Type*} (Q : Multiset ι) (a b : ι → Multiset α)
    (h : ∀ p ∈ Q, a p ≤ b p) : (Q.map a).sum ≤ (Q.map b).sum := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons p Q ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h p (Multiset.mem_cons_self _ _))
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

theorem msum_le_of_le {γ : Type*} {A B : Multiset (Multiset γ)} (h : A ≤ B) : A.sum ≤ B.sum := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]; exact Multiset.le_add_right _ _

theorem sum_filter_map {γ : Type*} (p : Multiset γ → Prop) [DecidablePred p]
    (PP : Multiset (Multiset (Multiset γ))) :
    (PP.map (Multiset.filter p)).sum = PP.sum.filter p := by
  induction PP using Multiset.induction_on with
  | empty => simp
  | cons B PP ih => simp [ih, Multiset.filter_add]

theorem map_sum_eq_sum_of_card_one {C : Multiset (Multiset α)} (h : ∀ c ∈ C, c.card = 1) :
    C.map Multiset.sum = C.sum := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons c C ih =>
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (h c (Multiset.mem_cons_self _ _))
    simp [ih fun d hd => h d (Multiset.mem_cons_of_mem hd), Multiset.singleton_add]

theorem map_sum_singleton (X : Multiset α) :
    (X.map ({·} : α → Multiset α)).map Multiset.sum = X := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id X]
  exact Multiset.map_congr rfl fun x _ => by simp

theorem map_fst_sum {γ δ ε : Type*} (Q : Multiset (Multiset γ × δ)) (f : γ → ε) :
    (Q.map fun p => p.1.map f).sum = (Q.map Prod.fst).sum.map f := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons p Q ih => simp [ih]

/-- `[z] = [w]` with `W` cancelled. -/
theorem br_eq_iff {W a b s t : Multiset α} (ha : a ≤ W) (hb : b ≤ W) :
    (W - a) + s = (W - b) + t ↔ s + b = t + a := by
  have hA := tsub_add_cancel_of_le ha
  have hB := tsub_add_cancel_of_le hb
  generalize W - a = A at hA ⊢
  generalize W - b = B at hB ⊢
  subst hA
  have k1 : A + s + (a + b) = (A + a) + (s + b) := by abel
  have k2 : B + t + (a + b) = (B + b) + (t + a) := by abel
  constructor
  · intro h
    have k : A + s + (a + b) = B + t + (a + b) := by rw [h]
    rw [k1, k2, hB] at k
    exact add_left_cancel k
  · intro h
    apply add_right_cancel (b := a + b)
    rw [k1, k2, hB, h]

/-! ### Packing -/

theorem packs_sum_le {z E : Multiset (Multiset α)} (h : Packs z E) : z.sum ≤ E.sum := by
  obtain ⟨Q, rfl, rfl, hQ⟩ := h
  rw [sum_sum_eq, Multiset.map_map]
  exact sum_le_sum_of_le Q _ _ hQ

/-- If `z ⪯ E`, then `[z] ≤ [E]`. -/
theorem packs_refines {W : Multiset α} {z E : Multiset (Multiset α)} (h : Packs z E)
    (hE : E.sum ≤ W) : VRefines (br W z) (br W E) := by
  have hzE := packs_sum_le h
  obtain ⟨Q, hz, hE', hQ⟩ := h
  refine ⟨Q.map (fun p => p.1.map Multiset.sum + (p.2 - p.1.sum)) + (W - E.sum).map ({·}),
    ?_, ?_⟩
  · have e1 : (Q.map fun p => p.1.map Multiset.sum).sum = z.map Multiset.sum := by
      rw [map_fst_sum, hz]
    have e2 : (Q.map fun p => p.2 - p.1.sum).sum = E.sum - z.sum := by
      rw [sum_tsub_of_le Q (fun p => p.1.sum) Prod.snd hQ, hE']
      congr 1
      rw [← hz, sum_sum_eq, Multiset.map_map]; rfl
    rw [Multiset.sum_add, Multiset.sum_map_add, Multiset.sum_map_singleton, e1, e2, br,
      add_assoc, add_comm (E.sum - z.sum), tsub_add_tsub_cancel hE hzE, add_comm]
  · have e1 : (Q.map fun p => p.1.map Multiset.sum + (p.2 - p.1.sum)).map Multiset.sum =
        E.map Multiset.sum := by
      rw [← hE', Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun p hp => by
        simp only [Function.comp_apply, Multiset.sum_add]
        rw [← sum_sum_eq, ← Multiset.sum_add, add_tsub_cancel_of_le (hQ p hp)]
    rw [Multiset.map_add, e1, map_sum_singleton, br, add_comm]

/-! ### Lifting a merging of `[z]` -/

theorem filter_two_of_le {g T : Multiset α} (hg : 2 ≤ g.card) (h : g ≤ T) : 2 ≤ T.card :=
  hg.trans (Multiset.card_le_card h)

/-- Every merging of `[z]` is `[E]` for a family `E ⪰ z`. -/
theorem lift_merge (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) {W X : Multiset α}
    {z : Multiset (Multiset α)} (hz : ∀ g ∈ z, 2 ≤ g.card) (hzW : z.sum ≤ W) (hX : 0 ∉ X)
    (h : VRefines (br W z) X) :
    ∃ E, (∀ g ∈ E, 2 ≤ g.card) ∧ E.sum ≤ W ∧ br W E = X ∧ Packs z E := by
  obtain ⟨P, hP, rfl⟩ := h
  set L := z + (W - z.sum).map ({·}) with hL
  have hLs : L.map Multiset.sum = br W z := by
    rw [hL, Multiset.map_add, map_sum_singleton, br, add_comm]
  obtain ⟨PP, hPP, rfl⟩ := lift_nested (hP.trans hLs.symm)
  have hLsum : L.sum = W := by
    rw [hL, Multiset.sum_add, Multiset.sum_map_singleton, add_tsub_cancel_of_le hzW]
  have hcl : (PP.map Multiset.sum).sum = W := by rw [← sum_sum_eq, hPP, hLsum]
  set E := (PP.map Multiset.sum).filter (fun c => 2 ≤ c.card) with hE
  set N := (PP.map Multiset.sum).filter (fun c => ¬ 2 ≤ c.card) with hN
  have hEN : E + N = PP.map Multiset.sum := Multiset.filter_add_not _ _
  -- no empty class
  have hN1 : ∀ c ∈ N, c.card = 1 := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Multiset.mem_filter.mp hc
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hc1
    rcases Nat.lt_or_ge (B.sum.card) 1 with h0 | h0
    · exfalso
      have hB0 : B.sum = 0 := Multiset.card_eq_zero.mp (by omega)
      have hBm : ∀ g ∈ B, g = 0 := fun g hg => by
        have := Multiset.le_sum_of_mem hg
        rw [hB0] at this; exact Multiset.le_zero.mp this
      apply hX
      exact Multiset.mem_map.mpr ⟨B.map Multiset.sum, Multiset.mem_map_of_mem _ hB,
        by rw [← sum_sum_eq, hB0, Multiset.sum_zero]⟩
    · omega
  have hESum : E.sum + N.sum = W := by rw [← Multiset.sum_add, hEN, hcl]
  have hNW : N.sum = W - E.sum := by rw [← hESum, add_tsub_cancel_left]
  refine ⟨E, fun g hg => (Multiset.mem_filter.mp hg).2, ?_, ?_, ?_⟩
  · rw [← hESum]; exact Multiset.le_add_right _ _
  · rw [Multiset.map_map]
    have : PP.map (Multiset.sum ∘ Multiset.map Multiset.sum) =
        (PP.map Multiset.sum).map Multiset.sum := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun B _ => by simp [Function.comp, sum_sum_eq]
    rw [this, ← hEN, Multiset.map_add, map_sum_eq_sum_of_card_one hN1, hNW, br, add_comm]
  · -- the packing
    refine ⟨(PP.filter fun B => 2 ≤ B.sum.card).map
      (fun B => (B.filter fun g => 2 ≤ g.card, B.sum)), ?_, ?_, ?_⟩
    · rw [Multiset.map_map]
      have : (PP.filter fun B => 2 ≤ B.sum.card).map
          (Prod.fst ∘ fun B => (B.filter fun g => 2 ≤ g.card, B.sum)) =
          (PP.filter fun B => 2 ≤ B.sum.card).map (Multiset.filter fun g => 2 ≤ g.card) := rfl
      rw [this]
      have e : ((PP.filter fun B => ¬ 2 ≤ B.sum.card).map
          (Multiset.filter fun g => 2 ≤ g.card)).sum = 0 := by
        rw [Multiset.sum_eq_zero_iff]
        intro x hx
        obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨-, hB2⟩ := Multiset.mem_filter.mp hB
        rw [Multiset.filter_eq_nil]
        intro g hg h2
        exact hB2 (filter_two_of_le h2 (Multiset.le_sum_of_mem hg))
      rw [← add_zero (Multiset.sum _), ← e, ← Multiset.sum_add, ← Multiset.map_add,
        Multiset.filter_add_not, sum_filter_map, hPP, hL, Multiset.filter_add,
        Multiset.filter_eq_self.mpr hz]
      have : Multiset.filter (fun g : Multiset α => 2 ≤ g.card)
          ((W - z.sum).map ({·} : α → Multiset α)) = 0 := by
        rw [Multiset.filter_eq_nil]; intro g hg
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hg
        simp
      rw [this, add_zero]
    · rw [Multiset.map_map, hE, Multiset.filter_map]; rfl
    · intro p hp
      obtain ⟨B, -, rfl⟩ := Multiset.mem_map.mp hp
      exact msum_le_of_le (Multiset.filter_le _ _)

/-! ### Lemma 1.1 -/

variable (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) {W y : Multiset α}

theorem real2_sum_le {R : Multiset (Multiset α)} (h : Real2 W y R) : R.sum ≤ W := h.2.1

include ℓ hℓ in
/-- `D(W, y)`, described by merging. -/
theorem mem_DSet_iff (hy : 0 ∉ y) {z : Multiset (Multiset α)} :
    z ∈ DSet W y ↔ (∀ g ∈ z, 2 ≤ g.card) ∧ z.sum ≤ W ∧ VRefines (br W z) y := by
  constructor
  · rintro ⟨hz, R, ⟨-, hRW, hRy⟩, hp⟩
    refine ⟨hz, (packs_sum_le hp).trans hRW, ?_⟩
    rw [← hRy]; exact packs_refines hp hRW
  · rintro ⟨hz, hzW, h⟩
    obtain ⟨E, hE2, hEW, hEy, hp⟩ := lift_merge ℓ hℓ hz hzW hy h
    exact ⟨hz, E, ⟨hE2, hEW, hEy⟩, hp⟩

theorem DSet_sum_le {z : Multiset (Multiset α)} (hz : z ∈ DSet W y) : z.sum ≤ W := by
  obtain ⟨-, R, ⟨-, hRW, -⟩, hp⟩ := hz
  exact (packs_sum_le hp).trans hRW

include ℓ hℓ in
theorem br_ne_zero (hW : 0 ∉ W) {z : Multiset (Multiset α)} (hz : ∀ g ∈ z, 2 ≤ g.card)
    (hzW : z.sum ≤ W) : 0 ∉ br W z := by
  intro h
  rcases Multiset.mem_add.mp h with h | h
  · exact hW (Multiset.mem_of_le (tsub_le_self) h)
  · obtain ⟨g, hg, hg0⟩ := Multiset.mem_map.mp h
    have hgW : g ≤ W := (Multiset.le_sum_of_mem hg).trans hzW
    refine sum_ne_zero_of ℓ hℓ ?_ (fun x hx h0 => hW (h0 ▸ Multiset.mem_of_le hgW hx)) hg0
    intro h0; have := hz g hg; rw [h0] at this; simp at this

theorem vrefines_br {z : Multiset (Multiset α)} (hzW : z.sum ≤ W) : VRefines W (br W z) := by
  refine ⟨z + (W - z.sum).map ({·}), ?_, ?_⟩
  · rw [Multiset.sum_add, Multiset.sum_map_singleton, add_tsub_cancel_of_le hzW]
  · rw [Multiset.map_add, map_sum_singleton, br, add_comm]

include ℓ hℓ in
/-- **Lemma 1.1**, first part: `[z]` lies in the interval. -/
theorem br_mem (hW : 0 ∉ W) (hy : 0 ∉ y) {z : Multiset (Multiset α)} (hz : z ∈ DSet W y) :
    0 ∉ br W z ∧ VRefines W (br W z) ∧ VRefines (br W z) y := by
  obtain ⟨h2, hzW, h⟩ := (mem_DSet_iff ℓ hℓ hy).mp hz
  exact ⟨br_ne_zero ℓ hℓ hW h2 hzW, vrefines_br hzW, h⟩

include ℓ hℓ in
/-- **Lemma 1.1**, second part: every element of the interval is some `[z]`. -/
theorem br_surj (hy : 0 ∉ y) (Z : GInt W y) : ∃ z ∈ DSet W y, br W z = Z.val := by
  have h0 : br W (0 : Multiset (Multiset α)) = W := by simp [br]
  obtain ⟨E, hE2, hEW, hEZ, -⟩ := lift_merge ℓ hℓ (z := 0) (by simp) (by simp) Z.2.1
    (by rw [h0]; exact Z.2.2.1)
  refine ⟨E, (mem_DSet_iff ℓ hℓ hy).mpr ⟨hE2, hEW, ?_⟩, hEZ⟩
  rw [hEZ]; exact Z.2.2.2

include ℓ hℓ in
/-- **Lemma 1.1**, the order: `z` can be any prescribed representative. -/
theorem br_le (hW : 0 ∉ W) (hy : 0 ∉ y) {z z' : Multiset (Multiset α)} (hz : z ∈ DSet W y)
    (hz' : z' ∈ DSet W y) :
    VRefines (br W z) (br W z') ↔ ∃ z'' ∈ DSet W y, br W z'' = br W z' ∧ Packs z z'' := by
  constructor
  · intro h
    obtain ⟨h2, hzW, -⟩ := (mem_DSet_iff ℓ hℓ hy).mp hz
    obtain ⟨E, hE2, hEW, hEz, hp⟩ :=
      lift_merge ℓ hℓ h2 hzW (br_mem ℓ hℓ hW hy hz').1 h
    refine ⟨E, (mem_DSet_iff ℓ hℓ hy).mpr ⟨hE2, hEW, ?_⟩, hEz, hp⟩
    rw [hEz]; exact (br_mem ℓ hℓ hW hy hz').2.2
  · rintro ⟨z'', hz'', he, hp⟩
    rw [← he]; exact packs_refines hp (DSet_sum_le hz'')

/-! ### An isomorphism from a transfer of families -/

section transfer

variable {W' y' : Multiset α}

include ℓ hℓ in
/-- Maps of families that respect `D`, packing and `≈`, and are inverse up to `≈`, give an
isomorphism of the intervals. -/
theorem iso_of_transfer (hW : 0 ∉ W) (hy : 0 ∉ y) (hW' : 0 ∉ W') (hy' : 0 ∉ y')
    (f g : Multiset (Multiset α) → Multiset (Multiset α))
    (hf1 : ∀ z ∈ DSet W y, f z ∈ DSet W' y') (hg1 : ∀ z ∈ DSet W' y', g z ∈ DSet W y)
    (hf2 : ∀ z ∈ DSet W y, ∀ z' ∈ DSet W y, Packs z z' → Packs (f z) (f z'))
    (hg2 : ∀ z ∈ DSet W' y', ∀ z' ∈ DSet W' y', Packs z z' → Packs (g z) (g z'))
    (hf3 : ∀ z ∈ DSet W y, ∀ z' ∈ DSet W y, br W z = br W z' → br W' (f z) = br W' (f z'))
    (hg3 : ∀ z ∈ DSet W' y', ∀ z' ∈ DSet W' y', br W' z = br W' z' → br W (g z) = br W (g z'))
    (hgf : ∀ z ∈ DSet W y, br W (g (f z)) = br W z)
    (hfg : ∀ z ∈ DSet W' y', br W' (f (g z)) = br W' z) :
    Nonempty (GInt W y ≃o GInt W' y') := by
  choose rep hrep using fun Z : GInt W y => br_surj ℓ hℓ hy Z
  choose rep' hrep' using fun Z : GInt W' y' => br_surj ℓ hℓ hy' Z
  let Φ : GInt W y → GInt W' y' := fun Z =>
    ⟨br W' (f (rep Z)), br_mem ℓ hℓ hW' hy' (hf1 _ (hrep Z).1)⟩
  let Ψ : GInt W' y' → GInt W y := fun Z =>
    ⟨br W (g (rep' Z)), br_mem ℓ hℓ hW hy (hg1 _ (hrep' Z).1)⟩
  have mono : ∀ Z Z' : GInt W y, Z ≤ Z' → Φ Z ≤ Φ Z' := by
    intro Z Z' h
    rw [le_def] at h ⊢
    rw [← (hrep Z).2, ← (hrep Z').2] at h
    obtain ⟨z'', hz'', he, hp⟩ := (br_le ℓ hℓ hW hy (hrep Z).1 (hrep Z').1).mp h
    show VRefines (br W' (f (rep Z))) (br W' (f (rep Z')))
    rw [← hf3 _ hz'' _ (hrep Z').1 he]
    exact packs_refines (hf2 _ (hrep Z).1 _ hz'' hp) (DSet_sum_le (hf1 _ hz''))
  have mono' : ∀ Z Z' : GInt W' y', Z ≤ Z' → Ψ Z ≤ Ψ Z' := by
    intro Z Z' h
    rw [le_def] at h ⊢
    rw [← (hrep' Z).2, ← (hrep' Z').2] at h
    obtain ⟨z'', hz'', he, hp⟩ := (br_le ℓ hℓ hW' hy' (hrep' Z).1 (hrep' Z').1).mp h
    show VRefines (br W (g (rep' Z))) (br W (g (rep' Z')))
    rw [← hg3 _ hz'' _ (hrep' Z').1 he]
    exact packs_refines (hg2 _ (hrep' Z).1 _ hz'' hp) (DSet_sum_le (hg1 _ hz''))
  have hleft : ∀ Z, Ψ (Φ Z) = Z := by
    intro Z; apply Subtype.ext
    show br W (g (rep' (Φ Z))) = Z.val
    have h1 : br W' (rep' (Φ Z)) = br W' (f (rep Z)) := (hrep' (Φ Z)).2
    rw [hg3 _ (hrep' _).1 _ (hf1 _ (hrep Z).1) h1, hgf _ (hrep Z).1, (hrep Z).2]
  have hright : ∀ Z, Φ (Ψ Z) = Z := by
    intro Z; apply Subtype.ext
    show br W' (f (rep (Ψ Z))) = Z.val
    have h1 : br W (rep (Ψ Z)) = br W (g (rep' Z)) := (hrep (Ψ Z)).2
    rw [hf3 _ (hrep _).1 _ (hg1 _ (hrep' Z).1) h1, hfg _ (hrep' Z).1, (hrep' Z).2]
  refine ⟨⟨⟨Φ, Ψ, hleft, hright⟩, ?_⟩⟩
  intro a b
  exact ⟨fun h => by
    have := mono' (Φ a) (Φ b) h
    rwa [hleft, hleft] at this, mono a b⟩

end transfer

/-! ### Families in `M` -/

theorem real2_isReal {R : Multiset (Multiset α)} (h : Real2 W y R) :
    IsReal W y (R + (W - R.sum).map ({·} : α → Multiset α)) := by
  obtain ⟨h2, hRW, hRy⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · intro h0; have := h2 B hB; rw [h0] at this; simp at this
    · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hB; simp
  · rw [Multiset.sum_add, Multiset.sum_map_singleton, add_tsub_cancel_of_le hRW]
  · rw [Multiset.map_add, map_sum_singleton, ← hRy, br, add_comm]

theorem mem_M_of_le {R : Multiset (Multiset α)} (h : Real2 W y R) {T g : Multiset α}
    (hT : T ∈ R) (hg : g ≤ T) (h2 : 2 ≤ g.card) : g ∈ MSet W y :=
  ⟨h2, _, real2_isReal h, T, Multiset.mem_add.mpr (Or.inl hT), hg⟩

theorem real2_mem_M {R : Multiset (Multiset α)} (h : Real2 W y R) : ∀ T ∈ R, T ∈ MSet W y :=
  fun T hT => mem_M_of_le h hT le_rfl (h.1 T hT)

theorem DSet_mem_M {z : Multiset (Multiset α)} (hz : z ∈ DSet W y) : ∀ g ∈ z, g ∈ MSet W y := by
  obtain ⟨h2, R, hR, Q, hQz, hQE, hQ⟩ := hz
  intro g hg
  rw [← hQz] at hg
  obtain ⟨Ds, hDs, hgDs⟩ := mem_msum.mp hg
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hDs
  have hT : p.2 ∈ R := by rw [← hQE]; exact Multiset.mem_map_of_mem _ hp
  exact mem_M_of_le hR hT ((Multiset.le_sum_of_mem hgDs).trans (hQ p hp))
    (h2 g (by rw [← hQz]; exact hg))

theorem lift_fam {S : Set (Multiset α)} (z : Multiset (Multiset α)) (h : ∀ g ∈ z, g ∈ S) :
    ∃ zS : Multiset S, zS.map Subtype.val = z := by
  induction z using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons g z ih =>
    obtain ⟨zS, hzS⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    exact ⟨⟨g, h g (Multiset.mem_cons_self _ _)⟩ ::ₘ zS, by simp [hzS]⟩

/-- Packing is preserved by a map that preserves `∑ Dᵢ ⊆ T` inside `S`. -/
theorem packs_map {S : Set (Multiset α)} (F : Multiset α → Multiset α)
    {z E : Multiset (Multiset α)} (hp : Packs z E) (hz : ∀ g ∈ z, g ∈ S) (hE : ∀ T ∈ E, T ∈ S)
    (hF : ∀ (Ds : Multiset (Multiset α)) (T : Multiset α), Ds ≠ 0 → (∀ d ∈ Ds, d ∈ S) → T ∈ S → Ds.sum ≤ T → (Ds.map F).sum ≤ F T) :
    Packs (z.map F) (E.map F) := by
  obtain ⟨Q, hQz, hQE, hQ⟩ := hp
  refine ⟨Q.map fun p => (p.1.map F, F p.2), ?_, ?_, ?_⟩
  · rw [Multiset.map_map, ← hQz]
    exact map_fst_sum Q F
  · rw [Multiset.map_map, ← hQE, Multiset.map_map]; rfl
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hp'
    by_cases h0 : p.1 = 0
    · simp [h0]
    · refine hF p.1 p.2 h0 (fun d hd => hz d ?_) (hE _ ?_) (hQ p hp)
      · rw [← hQz]; exact mem_msum.mpr ⟨p.1, Multiset.mem_map_of_mem _ hp, hd⟩
      · rw [← hQE]; exact Multiset.mem_map_of_mem _ hp

/-! ### Theorem 2.3 -/

open Classical in
/-- `ψ`, extended by the identity outside `S`. -/
noncomputable def extψ {S S' : Set (Multiset α)} (ψ : S ≃ S') (g : Multiset α) : Multiset α :=
  if h : g ∈ S then (ψ ⟨g, h⟩).val else g

theorem extψ_val {S S' : Set (Multiset α)} (ψ : S ≃ S') (x : S) : extψ ψ x.val = (ψ x).val := by
  unfold extψ; rw [dif_pos x.2]

theorem map_extψ {S S' : Set (Multiset α)} (ψ : S ≃ S') (zS : Multiset S) :
    (zS.map Subtype.val).map (extψ ψ) = zS.map fun d => (ψ d).val := by
  rw [Multiset.map_map]; exact Multiset.map_congr rfl fun d _ => extψ_val ψ d

variable {W' y' : Multiset α}

/-- The conditions of a local gluing. -/
structure IsGluing (ψ : MSet W y ≃ MSet W' y') : Prop where
  a : ∀ (T : MSet W y) (Ds : Multiset (MSet W y)), Ds ≠ 0 →
      ((Ds.map Subtype.val).sum ≤ T.val ↔ (Ds.map fun d => (ψ d).val).sum ≤ (ψ T).val)
  b : ∀ R : Multiset (MSet W y),
      Real2 W y (R.map Subtype.val) ↔ Real2 W' y' (R.map fun g => (ψ g).val)
  c : ∀ A B : Multiset (MSet W y), A.map Subtype.val ∈ DSet W y →
      B.map Subtype.val ∈ DSet W y →
      (A.map (fun g => g.val.sum) + (B.map Subtype.val).sum =
          B.map (fun g => g.val.sum) + (A.map Subtype.val).sum ↔
        A.map (fun g => (ψ g).val.sum) + (B.map fun g => (ψ g).val).sum =
          B.map (fun g => (ψ g).val.sum) + (A.map fun g => (ψ g).val).sum)

theorem glue_F {ψ : MSet W y ≃ MSet W' y'} (ha : IsGluing ψ) :
    ∀ (Ds : Multiset (Multiset α)) (T : Multiset α), Ds ≠ 0 → (∀ d ∈ Ds, d ∈ MSet W y) → T ∈ MSet W y → Ds.sum ≤ T →
      (Ds.map (extψ ψ)).sum ≤ extψ ψ T := by
  intro Ds T h0 hD hT hle
  obtain ⟨DsS, rfl⟩ := lift_fam Ds hD
  have := (ha.a ⟨T, hT⟩ DsS (by rintro rfl; exact h0 rfl)).mp hle
  rw [map_extψ, extψ_val ψ ⟨T, hT⟩]; exact this

theorem glue_D {ψ : MSet W y ≃ MSet W' y'} (ha : IsGluing ψ) {z : Multiset (Multiset α)}
    (hz : z ∈ DSet W y) : z.map (extψ ψ) ∈ DSet W' y' := by
  have hzM := DSet_mem_M hz
  obtain ⟨-, R, hR, hp⟩ := hz
  obtain ⟨RS, rfl⟩ := lift_fam R (real2_mem_M hR)
  obtain ⟨zS, rfl⟩ := lift_fam z hzM
  refine ⟨?_, RS.map fun g => (ψ g).val, (ha.b RS).mp hR, ?_⟩
  · intro x hx
    rw [map_extψ] at hx
    obtain ⟨d, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (ψ d).2.1
  · rw [← map_extψ]
    exact packs_map _ hp hzM (real2_mem_M hR) (glue_F ha)

theorem glue_br {ψ : MSet W y ≃ MSet W' y'} (ha : IsGluing ψ) {z w : Multiset (Multiset α)}
    (hz : z ∈ DSet W y) (hw : w ∈ DSet W y) (h : br W z = br W w) :
    br W' (z.map (extψ ψ)) = br W' (w.map (extψ ψ)) := by
  have h1 := DSet_sum_le (glue_D ha hz)
  have h2 := DSet_sum_le (glue_D ha hw)
  unfold br at h ⊢
  rw [br_eq_iff (DSet_sum_le hz) (DSet_sum_le hw)] at h
  rw [br_eq_iff h1 h2]
  obtain ⟨zS, rfl⟩ := lift_fam z (DSet_mem_M hz)
  obtain ⟨wS, rfl⟩ := lift_fam w (DSet_mem_M hw)
  have c := (ha.c zS wS hz hw)
  rw [map_extψ, map_extψ, Multiset.map_map, Multiset.map_map]
  rw [Multiset.map_map, Multiset.map_map] at h
  exact c.mp h

theorem IsGluing.symm {ψ : MSet W y ≃ MSet W' y'} (ha : IsGluing ψ) : IsGluing ψ.symm := by
  have ha' : ∀ (T : MSet W' y') (Ds : Multiset (MSet W' y')), Ds ≠ 0 →
      ((Ds.map Subtype.val).sum ≤ T.val ↔ (Ds.map fun d => (ψ.symm d).val).sum ≤ (ψ.symm T).val) := by
    intro T Ds h0
    have := ha.a (ψ.symm T) (Ds.map ψ.symm) (by simpa using h0)
    simp only [Multiset.map_map, Function.comp_def, Equiv.apply_symm_apply] at this
    exact this.symm
  have hb' : ∀ R : Multiset (MSet W' y'),
      Real2 W' y' (R.map Subtype.val) ↔ Real2 W y (R.map fun g => (ψ.symm g).val) := by
    intro R
    have := ha.b (R.map ψ.symm)
    simp only [Multiset.map_map, Function.comp_def, Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨ha', hb', ?_⟩
  intro A B hA hB
  have hD : ∀ A : Multiset (MSet W' y'), A.map Subtype.val ∈ DSet W' y' →
      (A.map ψ.symm).map Subtype.val ∈ DSet W y := by
    intro A hA
    have hAM := DSet_mem_M hA
    obtain ⟨-, R, hR, hp⟩ := hA
    obtain ⟨RS, rfl⟩ := lift_fam R (real2_mem_M hR)
    refine ⟨?_, RS.map fun g => (ψ.symm g).val, (hb' RS).mp hR, ?_⟩
    · intro x hx
      rw [Multiset.map_map] at hx
      obtain ⟨d, -, rfl⟩ := Multiset.mem_map.mp hx
      exact (ψ.symm d).2.1
    · have e : (A.map ψ.symm).map Subtype.val = (A.map Subtype.val).map (extψ ψ.symm) := by
        rw [map_extψ, Multiset.map_map]; rfl
      rw [e, ← map_extψ]
      refine packs_map _ hp hAM (real2_mem_M hR) ?_
      intro Ds T h0 hDs hT hle
      obtain ⟨DsS, rfl⟩ := lift_fam Ds hDs
      have := (ha' ⟨T, hT⟩ DsS (by rintro rfl; exact h0 rfl)).mp hle
      rw [map_extψ, extψ_val ψ.symm ⟨T, hT⟩]; exact this
  have := ha.c (A.map ψ.symm) (B.map ψ.symm) (hD A hA) (hD B hB)
  simp only [Multiset.map_map, Function.comp_def, Equiv.apply_symm_apply] at this
  exact this.symm

include ℓ hℓ in
/-- **Theorem 2.3.** A local gluing gives an isomorphism of the intervals. -/
theorem local_gluing (hW : 0 ∉ W) (hy : 0 ∉ y) (hW' : 0 ∉ W') (hy' : 0 ∉ y')
    (ψ : MSet W y ≃ MSet W' y') (hψ : IsGluing ψ) : Nonempty (GInt W y ≃o GInt W' y') := by
  have inv : ∀ {W y W' y' : Multiset α} (ψ : MSet W y ≃ MSet W' y') (z : Multiset (Multiset α)),
      (∀ g ∈ z, g ∈ MSet W y) → (z.map (extψ ψ)).map (extψ ψ.symm) = z := by
    intro W y W' y' ψ z hz
    obtain ⟨zS, rfl⟩ := lift_fam z hz
    rw [map_extψ, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (zS.map Subtype.val), Multiset.map_map]
    exact Multiset.map_congr rfl fun d _ => by
      simp only [Function.comp_apply, id]
      rw [extψ_val ψ.symm (ψ d), Equiv.symm_apply_apply]
  refine iso_of_transfer ℓ hℓ hW hy hW' hy' (Multiset.map (extψ ψ)) (Multiset.map (extψ ψ.symm))
    (fun z hz => glue_D hψ hz) (fun z hz => glue_D hψ.symm hz) ?_ ?_
    (fun z hz w hw h => glue_br hψ hz hw h) (fun z hz w hw h => glue_br hψ.symm hz hw h) ?_ ?_
  · intro z hz z' hz' hp
    exact packs_map _ hp (DSet_mem_M hz) (DSet_mem_M hz') (glue_F hψ)
  · intro z hz z' hz' hp
    exact packs_map _ hp (DSet_mem_M hz) (DSet_mem_M hz') (glue_F hψ.symm)
  · intro z hz; rw [inv ψ z (DSet_mem_M hz)]
  · intro z hz
    have := inv ψ.symm z (DSet_mem_M hz)
    rw [Equiv.symm_symm] at this
    rw [this]

end glue

end OMA.S_oeis_a369713.Gen

#print axioms OMA.S_oeis_a369713.Gen.local_gluing
