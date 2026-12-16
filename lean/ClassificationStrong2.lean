import ClassificationStrong

/-!
# Theorem 1.2 (paper 5): one factor per component

`theorem12` (in `ClassificationStrong`) writes `Φ = Ψ ∘ compL αs`, where the same small component
may carry several factors of `αs`. Here (`theorem12'`) the factors are regrouped into the paper's
form: a list `L` of pairs `(K_i, a_i)` with the `K_i` pairwise distinct (`List.Nodup`), each `K_i`
of one of the nine kinds and split off from `x̄`, `a_i` acting on `↓K_i` alone (`ActsOn K_i a_i`),
distinct `K_i` having no common member, and `Φ z = Ψ (compL [a_1, …, a_r] z)`.

**Correspondence with the paper.** `α = a_1 ∘ ⋯ ∘ a_r` with `a_i = β_i × id` on
`↓x ≅ ↓K_i × ↓(x̄ - K_i)`: this is the paper's `α` acting by `β_i` on the component `K_i` and as
the identity on all other components. The `a_i` commute (`actsOn_comm`), so the order of `L` is
immaterial. After grouping the `a_i` need no longer be involutions (the paper does not claim it).

Ingredients: `actsOn_trans` (two factors on one component compose to one), `actsOn_comm` (factors
on different components commute; the parts `z_K`, `z_{K'}` are separate because a member of
`z̄` of size `≥ 2` cannot lie below blocks of two different split-off components), `insert_factor`
(insertion into a grouped list), `regroup` (induction on the list).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section regroup

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t}

omit [DecidableEq β] in
/-- The `K`-part of a member of `↓x` packs into `K`. -/
theorem kPart_pack {K : Multiset (Multiset α)} (hS : SplitOff (nonunit x.blocks) K)
    (z : Set.Iic x) : Pack (kPart K (nonunit z.1.blocks)) K := by
  classical
  obtain ⟨R, hX, hKR⟩ := hS
  have hp : Pack (nonunit z.1.blocks) (K + R) := by
    rw [← hX]; exact (le_iff_pack _ _).mp z.2
  have hp' : Pack (kPart K (nonunit z.1.blocks)) (K + R) :=
    pack_of_le hp (Multiset.filter_le _ _)
  refine pack_split_K hKR hp' ?_
  intro E hE
  unfold kPart at hE
  obtain ⟨hEz, B, hB, hEB⟩ := Multiset.mem_filter.mp hE
  refine ⟨B, hB, ?_⟩
  exact (two_le_of_nonunit _ E hEz).trans (Multiset.card_le_card (Multiset.le_inter le_rfl hEB))

omit [DecidableEq β] in
/-- What `F` produces from the `K`-part of a member of `↓x`. -/
theorem actsOn_out {K : Multiset (Multiset α)} (hS : SplitOff (nonunit x.blocks) K)
    {F : Multiset (Multiset α) → Multiset (Multiset α)}
    (hF : ∀ N, (∀ D ∈ N, 2 ≤ D.card) → Pack N K → (∀ D ∈ F N, 2 ≤ D.card) ∧ Pack (F N) K)
    (z : Set.Iic x) :
    ∀ D ∈ F (kPart K (nonunit z.1.blocks)), 2 ≤ D.card ∧ ∃ B ∈ K, D ≤ B := by
  classical
  have h2 : ∀ D ∈ kPart K (nonunit z.1.blocks), 2 ≤ D.card := by
    intro D hD
    unfold kPart at hD
    exact two_le_of_nonunit _ D (Multiset.mem_filter.mp hD).1
  obtain ⟨hc, hp⟩ := hF _ h2 (kPart_pack hS z)
  exact fun D hD => ⟨hc D hD, pack_block_le hp hD⟩

omit [DecidableEq α] [DecidableEq β] in
theorem kPart_add_rPart {K M Z : Multiset (Multiset α)} (hM : ∀ D ∈ M, ∃ B ∈ K, D ≤ B) :
    kPart K (M + rPart K Z) = M ∧ rPart K (M + rPart K Z) = rPart K Z := by
  classical
  unfold kPart rPart
  have h1 : Multiset.filter (fun D => ∃ B ∈ K, D ≤ B) M = M := Multiset.filter_eq_self.mpr hM
  have h2 : Multiset.filter (fun D => ¬ ∃ B ∈ K, D ≤ B) M = 0 :=
    Multiset.filter_eq_nil.mpr (fun D hD h => h (hM D hD))
  rw [Multiset.filter_add, Multiset.filter_add, h1, h2, Multiset.filter_filter,
    Multiset.filter_filter]
  constructor
  · rw [Multiset.filter_eq_nil.mpr (fun D _ (h : (∃ B ∈ K, D ≤ B) ∧ ¬ ∃ B ∈ K, D ≤ B) => h.2 h.1)]
    simp
  · rw [zero_add]; exact Multiset.filter_congr (fun D _ => and_self_iff)

omit [DecidableEq β] in
/-- Two factors on one component compose to one factor on it. -/
theorem actsOn_trans {K : Multiset (Multiset α)} (hS : SplitOff (nonunit x.blocks) K)
    {a b : Set.Iic x ≃o Set.Iic x} (ha : ActsOn K a) (hb : ActsOn K b) :
    ActsOn K (a.trans b) := by
  obtain ⟨Fa, hFa, ha⟩ := ha
  obtain ⟨Fb, hFb, hb⟩ := hb
  refine ⟨Fb ∘ Fa, fun N h2 hp => ?_, fun z => ?_⟩
  · obtain ⟨h2', hp'⟩ := hFa N h2 hp
    exact hFb _ h2' hp'
  · have hout := actsOn_out hS hFa z
    obtain ⟨hk, hr⟩ := kPart_add_rPart (Z := nonunit z.1.blocks) (fun D hD => (hout D hD).2)
    rw [OrderIso.trans_apply, hb, ha, hk, hr]
    rfl

/-- A member of size `≥ 2` below a block of `K` is below no block of a disjoint split-off `K'`. -/
theorem splitOff_sep {Z K K' : Multiset (Multiset α)} (hS : SplitOff Z K) (hS' : SplitOff Z K')
    (hd : ∀ B ∈ K, B ∉ K') {D : Multiset α} (h2 : 2 ≤ D.card) (hD : ∃ B ∈ K, D ≤ B) :
    ¬ ∃ B' ∈ K', D ≤ B' := by
  rintro ⟨B', hB', hDB'⟩
  obtain ⟨B, hB, hDB⟩ := hD
  obtain ⟨R, hZ, hKR⟩ := hS
  obtain ⟨R', hZ', hKR'⟩ := hS'
  have hBZ : B ∈ Z := by rw [hZ]; exact Multiset.mem_add.mpr (Or.inl hB)
  have hBR' : B ∈ R' := by
    rw [hZ'] at hBZ
    rcases Multiset.mem_add.mp hBZ with h | h
    · exact absurd h (hd B hB)
    · exact h
  have h1 := hKR' B hBR' B' hB'
  have h3 : D.card ≤ (B ∩ B').card := Multiset.card_le_card (Multiset.le_inter hDB hDB')
  omega

omit [DecidableEq β] in
/-- Factors on two disjoint split-off components commute. -/
theorem actsOn_comm {K K' : Multiset (Multiset α)} (hS : SplitOff (nonunit x.blocks) K)
    (hS' : SplitOff (nonunit x.blocks) K') (hd : ∀ B ∈ K, B ∉ K')
    {a b : Set.Iic x ≃o Set.Iic x} (ha : ActsOn K a) (hb : ActsOn K' b) (z : Set.Iic x) :
    b (a z) = a (b z) := by
  classical
  have hd' : ∀ B ∈ K', B ∉ K := fun B hB hBK => hd B hBK hB
  obtain ⟨Fa, hFa, ha⟩ := ha
  obtain ⟨Fb, hFb, hb⟩ := hb
  apply iic_eq_of_nonunit
  have houta := actsOn_out hS hFa z
  have houtb := actsOn_out hS' hFb z
  set Z := nonunit z.1.blocks with hZdef
  have hZ2 : ∀ D ∈ Z, 2 ≤ D.card := two_le_of_nonunit _
  -- `F_a (z_K)` lies in neither part for `K'`, and symmetrically
  have hA0 : kPart K' (Fa (kPart K Z)) = 0 := by
    unfold kPart
    exact Multiset.filter_eq_nil.mpr fun D hD =>
      splitOff_sep hS hS' hd (houta D hD).1 (houta D hD).2
  have hA1 : rPart K' (Fa (kPart K Z)) = Fa (kPart K Z) := by
    unfold rPart
    exact Multiset.filter_eq_self.mpr fun D hD =>
      splitOff_sep hS hS' hd (houta D hD).1 (houta D hD).2
  have hB0 : kPart K (Fb (kPart K' Z)) = 0 := by
    unfold kPart
    exact Multiset.filter_eq_nil.mpr fun D hD =>
      splitOff_sep hS' hS hd' (houtb D hD).1 (houtb D hD).2
  have hB1 : rPart K (Fb (kPart K' Z)) = Fb (kPart K' Z) := by
    unfold rPart
    exact Multiset.filter_eq_self.mpr fun D hD =>
      splitOff_sep hS' hS hd' (houtb D hD).1 (houtb D hD).2
  have hkr : kPart K' (rPart K Z) = kPart K' Z := by
    unfold kPart rPart
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun D hD =>
      ⟨fun h => h.1, fun h => ⟨h, fun h' => splitOff_sep hS' hS hd' (hZ2 D hD) h h'⟩⟩
  have hkr' : kPart K (rPart K' Z) = kPart K Z := by
    unfold kPart rPart
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun D hD =>
      ⟨fun h => h.1, fun h => ⟨h, fun h' => splitOff_sep hS hS' hd (hZ2 D hD) h h'⟩⟩
  have hrr : rPart K' (rPart K Z) = rPart K (rPart K' Z) := by
    unfold rPart
    rw [Multiset.filter_filter, Multiset.filter_filter]
    exact Multiset.filter_congr fun D _ => And.comm
  rw [hb, ha, ha, hb]
  unfold kPart rPart at *
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add]
  rw [hA0, hA1, hB0, hB1, hkr, hkr', hrr]
  simp only [zero_add]
  abel

/-- Pairs `(K, a)` of the paper's shape: a small component split off from `x̄`, and an
automorphism of `↓x` acting on `↓K` alone. -/
def FactorOK (x : MultisetPartition s) (p : Multiset (Multiset α) × (Set.Iic x ≃o Set.Iic x)) :
    Prop :=
  NineKind p.1 ∧ SplitOff (nonunit x.blocks) p.1 ∧ ActsOn p.1 p.2

omit [DecidableEq β] in
/-- Inserting a factor `a` on `K` into a grouped list. -/
theorem insert_factor {K : Multiset (Multiset α)} (hNK : NineKind K)
    (hSK : SplitOff (nonunit x.blocks) K) {a : Set.Iic x ≃o Set.Iic x} (ha : ActsOn K a) :
    ∀ L : List (Multiset (Multiset α) × (Set.Iic x ≃o Set.Iic x)),
      (L.map Prod.fst).Nodup → (∀ p ∈ L, FactorOK x p) →
      ∃ L' : List (Multiset (Multiset α) × (Set.Iic x ≃o Set.Iic x)),
        (L'.map Prod.fst).Nodup ∧ (∀ p ∈ L', FactorOK x p) ∧
        (∀ K' ∈ L'.map Prod.fst, K' = K ∨ K' ∈ L.map Prod.fst) ∧
        ∀ z, compL (L'.map Prod.snd) z = compL (L.map Prod.snd) (a z)
  | [], _, _ => ⟨[(K, a)], by simp, by simpa using ⟨hNK, hSK, ha⟩, by simp,
      fun z => by simp [compL]⟩
  | (K1, b) :: L, hnd, hok => by
    have hok1 : FactorOK x (K1, b) := hok _ List.mem_cons_self
    by_cases hK : K1 = K
    · subst hK
      refine ⟨(K1, a.trans b) :: L, by simpa using hnd, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hNK, hSK, actsOn_trans hSK ha hok1.2.2⟩
        · exact hok p (List.mem_cons_of_mem _ hp)
      · intro K' hK'
        simp only [List.map_cons, List.mem_cons] at hK' ⊢
        tauto
      · intro z; rfl
    · have hnd' : (L.map Prod.fst).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
      have hK1L : K1 ∉ L.map Prod.fst := (List.nodup_cons.mp (by simpa using hnd)).1
      obtain ⟨L'', hnd'', hok'', hsub'', hcomp''⟩ :=
        insert_factor hNK hSK ha L hnd' (fun p hp => hok p (List.mem_cons_of_mem _ hp))
      have hdisj : ∀ B ∈ K, B ∉ K1 := by
        rcases nineKind_eq_or_disjoint hNK hSK hok1.1 hok1.2.1 with h | h
        · exact absurd h.symm hK
        · exact h
      refine ⟨(K1, b) :: L'', ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hnd''⟩
        rcases hsub'' K1 hm with h | h
        · exact hK h
        · exact hK1L h
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hok1
        · exact hok'' p hp
      · intro K' hK'
        simp only [List.map_cons, List.mem_cons] at hK' ⊢
        rcases hK' with h | h
        · exact Or.inr (Or.inl h)
        · rcases hsub'' K' h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')
      · intro z
        show compL (L''.map Prod.snd) (b z) = compL (L.map Prod.snd) (b (a z))
        rw [hcomp'', actsOn_comm hSK hok1.2.1 hdisj ha hok1.2.2 z]

omit [DecidableEq β] in
/-- Regrouping a list of factors, each on some small component, into one factor per component. -/
theorem regroup (αs : List (Set.Iic x ≃o Set.Iic x))
    (h : ∀ a ∈ αs, ∃ K, NineKind K ∧ SplitOff (nonunit x.blocks) K ∧ ActsOn K a) :
    ∃ L : List (Multiset (Multiset α) × (Set.Iic x ≃o Set.Iic x)),
      (L.map Prod.fst).Nodup ∧ (∀ p ∈ L, FactorOK x p) ∧
      ∀ z, compL (L.map Prod.snd) z = compL αs z := by
  induction αs with
  | nil => exact ⟨[], by simp, by simp, fun z => rfl⟩
  | cons a l ih =>
    obtain ⟨L, hnd, hok, hcomp⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨K, hNK, hSK, ha⟩ := h a List.mem_cons_self
    obtain ⟨L', hnd', hok', -, hcomp'⟩ := insert_factor hNK hSK ha L hnd hok
    refine ⟨L', hnd', hok', fun z => ?_⟩
    rw [hcomp', hcomp]
    rfl

/-- **Theorem 1.2** (paper 5), with one factor per component. For `x`, `y` in normal form, every
isomorphism `Φ : ↓x ≅ ↓y` is `Ψ ∘ a_1 ∘ ⋯ ∘ a_r` (the `a_i` applied first): `Ψ` is induced by a
gluing `ψ` from `x̄` to `ȳ`; the `K_i` are pairwise distinct small components of `x̄` of the nine
kinds, pairwise without common member; `a_i` acts on `↓K_i` alone (identity on the rest). -/
theorem theorem12' (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) :
    ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
      (Ψ : Set.Iic x ≃o Set.Iic y) (L : List (Multiset (Multiset α) × (Set.Iic x ≃o Set.Iic x))),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
      (∀ z, nonunit (Ψ z).1.blocks = (nonunit z.1.blocks).map ψ) ∧
      (∀ z, Φ z = Ψ (compL (L.map Prod.snd) z)) ∧
      (L.map Prod.fst).Nodup ∧
      (∀ p ∈ L, NineKind p.1 ∧ SplitOff (nonunit x.blocks) p.1 ∧ ActsOn p.1 p.2) ∧
      (∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.1 → ∀ B ∈ p.1, B ∉ q.1) := by
  obtain ⟨ψ, φ, Ψ, αs, hgl, hΨ, hΦ, hαs, -⟩ := theorem12 hxN hyN Φ
  obtain ⟨L, hnd, hok, hcomp⟩ := regroup αs (fun a ha => (hαs a ha).1)
  refine ⟨ψ, φ, Ψ, L, hgl, hΨ, fun z => by rw [hcomp, hΦ], hnd, hok, ?_⟩
  intro p hp q hq hne
  rcases nineKind_eq_or_disjoint (hok p hp).1 (hok p hp).2.1 (hok q hq).1 (hok q hq).2.1 with
    h | h
  · exact absurd h hne
  · exact h

end regroup

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.theorem12'
#print axioms OMA.S_oeis_a369713.regroup
#print axioms OMA.S_oeis_a369713.actsOn_trans
#print axioms OMA.S_oeis_a369713.actsOn_comm
