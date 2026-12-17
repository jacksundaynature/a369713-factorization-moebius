import ClassificationMulti3

/-!
# The automorphism group of an upper interval

Let `x` have at least three blocks.  If every automorphism of the upper interval above `x` is
induced by a map of the blocks (`IndAll x`), then the automorphism group is isomorphic to the group
`relGroup x` of permutations of the different blocks of `x` that preserve the multiplicities and the
relations `ΣS = ΣT` (`S + T` a proper sub-multiset of the blocks).

`IndAll x` holds when `x` has at least three different blocks and is not an exception
(`iso_induced_multi3`), and when `x` has at least six blocks (`iso_induced_six`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upperAutA

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- `ici_iso_of_rel` with the isomorphism described on the standard map. -/
theorem ici_iso_of_rel_spec (x : MultisetPartition s) (y : MultisetPartition t)
    (π : Multiset α → Multiset β) (hinj : ∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b)
    (hT : x.blocks.map π = y.blocks)
    (hrel : ∀ S T, S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) :
    ∃ Φ : Set.Ici x ≃o Set.Ici y, ∀ A : MultisetPartition x.blocks,
      Φ (upMap x A) = upMap y (ren π hT A) := by
  -- the inverse renaming
  obtain ⟨π', hπ'⟩ : ∃ π' : Multiset β → Multiset α, ∀ u ∈ y.blocks,
      π' u ∈ x.blocks ∧ π (π' u) = u := by
    refine ⟨fun u => Classical.epsilon (fun a => a ∈ x.blocks ∧ π a = u), fun u hu => ?_⟩
    rw [← hT] at hu
    obtain ⟨a, ha, hau⟩ := Multiset.mem_map.mp hu
    exact Classical.epsilon_spec (p := fun a => a ∈ x.blocks ∧ π a = u) ⟨a, ha, hau⟩
  have hπ'π : ∀ a ∈ x.blocks, π' (π a) = a := by
    intro a ha
    have hu : π a ∈ y.blocks := by rw [← hT]; exact Multiset.mem_map_of_mem _ ha
    exact hinj _ (hπ' _ hu).1 a ha (hπ' _ hu).2
  have hT' : y.blocks.map π' = x.blocks := by
    rw [← hT, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id x.blocks]
    exact Multiset.map_congr rfl (fun a ha => hπ'π a ha)
  have hrel' : ∀ S T, S + T ≤ y.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ y.blocks → S.sum = T.sum →
      (S.map π').sum = (T.map π').sum := by
    intro S T hST hS hT0 hne hs
    have back : ∀ K, K ≤ y.blocks → (K.map π').map π = K := by
      intro K hK
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id K]
      exact Multiset.map_congr rfl (fun u hu => (hπ' u (Multiset.mem_of_le hK hu)).2)
    have hSle : S ≤ y.blocks := le_trans (le_add_right le_rfl) hST
    have hTle : T ≤ y.blocks := le_trans (le_add_left le_rfl) hST
    have hle : S.map π' + T.map π' ≤ x.blocks := by
      rw [← Multiset.map_add, ← hT']; exact Multiset.map_le_map hST
    have hne' : S.map π' + T.map π' ≠ x.blocks := by
      intro h
      apply hne
      have := congrArg (Multiset.map π) h
      rw [Multiset.map_add, back S hSle, back T hTle, hT] at this
      exact this
    refine (hrel _ _ hle (by simpa using hS) (by simpa using hT0) hne').mpr ?_
    rw [back S hSle, back T hTle]; exact hs
  obtain ⟨eqF, monoF⟩ := desc x y π hT (fun S T a b c d e => (hrel S T a b c d).mp e)
  obtain ⟨eqG, monoG⟩ := desc y x π' hT' hrel'
  have rr : ∀ A : MultisetPartition x.blocks, ren π' hT' (ren π hT A) = A := by
    intro A
    apply MultisetPartition.ext
    show (A.blocks.map (Multiset.map π)).map (Multiset.map π') = A.blocks
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id A.blocks]
    apply Multiset.map_congr rfl
    intro G hG
    have hGW : G ≤ x.blocks := by rw [← A.sum_blocks]; exact Multiset.le_sum_of_mem hG
    show (G.map π).map π' = id G
    rw [Multiset.map_map]
    conv_rhs => rw [id, ← Multiset.map_id G]
    exact Multiset.map_congr rfl (fun a ha => hπ'π a (Multiset.mem_of_le hGW ha))
  have rr' : ∀ B : MultisetPartition y.blocks, ren π hT (ren π' hT' B) = B := by
    intro B
    apply MultisetPartition.ext
    show (B.blocks.map (Multiset.map π')).map (Multiset.map π) = B.blocks
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id B.blocks]
    apply Multiset.map_congr rfl
    intro G hG
    have hGW : G ≤ y.blocks := by rw [← B.sum_blocks]; exact Multiset.le_sum_of_mem hG
    show (G.map π').map π = id G
    rw [Multiset.map_map]
    conv_rhs => rw [id, ← Multiset.map_id G]
    exact Multiset.map_congr rfl (fun u hu => (hπ' u (Multiset.mem_of_le hGW hu)).2)
  have sx := upMap_surjective x
  have sy := upMap_surjective y
  let F : Set.Ici x → Set.Ici y := fun z => upMap y (ren π hT (Function.surjInv sx z))
  let G : Set.Ici y → Set.Ici x := fun z => upMap x (ren π' hT' (Function.surjInv sy z))
  have hF : ∀ A, F (upMap x A) = upMap y (ren π hT A) := fun A =>
    eqF _ _ (Function.surjInv_eq sx (upMap x A))
  have hG : ∀ B, G (upMap y B) = upMap x (ren π' hT' B) := fun B =>
    eqG _ _ (Function.surjInv_eq sy (upMap y B))
  have li : ∀ z, G (F z) = z := by
    intro z
    obtain ⟨A, rfl⟩ := sx z
    rw [hF, hG, rr]
  have ri : ∀ z, F (G z) = z := by
    intro z
    obtain ⟨B, rfl⟩ := sy z
    rw [hG, hF, rr']
  refine ⟨⟨⟨F, G, li, ri⟩, ?_⟩, hF⟩
  intro a b
  obtain ⟨A, rfl⟩ := sx a
  obtain ⟨B, rfl⟩ := sx b
  show F (upMap x A) ≤ F (upMap x B) ↔ upMap x A ≤ upMap x B
  rw [hF, hF]
  constructor
  · intro h
    have := monoG _ _ h
    rwa [rr, rr] at this
  · exact monoF A B

/-- An isomorphism of upper intervals is determined by its values on the standard map. -/
theorem iso_eq_of_upMap (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ Ψ : Set.Ici x ≃o Set.Ici y) (h : ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = Ψ (upMap x A)) :
    Φ = Ψ := by
  apply RelIso.ext
  intro z
  obtain ⟨A, rfl⟩ := upMap_surjective x z
  exact h A

theorem ren_blocks {W : Multiset (Multiset α)} {T : Multiset (Multiset β)} (π : Multiset α → Multiset β)
    (hT : W.map π = T) (A : MultisetPartition W) : (ren π hT A).blocks = A.blocks.map (Multiset.map π) :=
  rfl

/-- `ren` only depends on the values on the blocks. -/
theorem ren_congr {W : Multiset (Multiset α)} {T : Multiset (Multiset β)} {π π' : Multiset α → Multiset β}
    (hT : W.map π = T) (hT' : W.map π' = T) (h : ∀ a ∈ W, π a = π' a) (A : MultisetPartition W) :
    ren π hT A = ren π' hT' A := by
  apply MultisetPartition.ext
  rw [ren_blocks, ren_blocks]
  apply Multiset.map_congr rfl
  intro G hG
  have hGW : G ≤ W := by rw [← A.sum_blocks]; exact Multiset.le_sum_of_mem hG
  exact Multiset.map_congr rfl fun a ha => h a (Multiset.mem_of_le hGW ha)

end upperAutA

section upperAut

variable {α : Type*} [DecidableEq α] {s : Multiset α}

/-- The different blocks of `x`. -/
abbrev Blk (x : MultisetPartition s) := {a : Multiset α // a ∈ x.blocks}

/-- A permutation of the different blocks, extended by the identity. -/
def bext (x : MultisetPartition s) (σ : Equiv.Perm (Blk x)) (a : Multiset α) : Multiset α :=
  if h : a ∈ x.blocks then (σ ⟨a, h⟩).1 else a

theorem bext_of_mem (x : MultisetPartition s) (σ : Equiv.Perm (Blk x)) {a : Multiset α}
    (h : a ∈ x.blocks) : bext x σ a = (σ ⟨a, h⟩).1 := by
  simp [bext, h]

theorem bext_mem (x : MultisetPartition s) (σ : Equiv.Perm (Blk x)) {a : Multiset α}
    (h : a ∈ x.blocks) : bext x σ a ∈ x.blocks := by
  rw [bext_of_mem x σ h]; exact (σ ⟨a, h⟩).2

theorem bext_mul (x : MultisetPartition s) (σ τ : Equiv.Perm (Blk x)) :
    bext x (σ * τ) = bext x σ ∘ bext x τ := by
  funext a
  by_cases h : a ∈ x.blocks
  · rw [Function.comp_apply, bext_of_mem x _ h, bext_of_mem x σ (bext_mem x τ h)]
    simp only [Equiv.Perm.mul_apply]
    congr 2
    apply Subtype.ext
    exact (bext_of_mem x τ h).symm
  · simp [bext, h]

theorem bext_one (x : MultisetPartition s) : bext x 1 = id := by
  funext a
  by_cases h : a ∈ x.blocks <;> simp [bext, h]

theorem bext_inj (x : MultisetPartition s) (σ : Equiv.Perm (Blk x)) :
    ∀ a ∈ x.blocks, ∀ b ∈ x.blocks, bext x σ a = bext x σ b → a = b := by
  intro a ha b hb h
  rw [bext_of_mem x σ ha, bext_of_mem x σ hb] at h
  have := σ.injective (Subtype.ext h)
  exact congrArg Subtype.val this

/-- The relation condition of `upper_iso_iff_multi3`, for a map of the blocks of `x` to itself. -/
def RelSelf (x : MultisetPartition s) (π : Multiset α → Multiset α) : Prop :=
  ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
    (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)

/-- The hypotheses of the relation condition are kept by a map of the blocks onto themselves. -/
theorem relSelf_hyp (x : MultisetPartition s) {f : Multiset α → Multiset α}
    (hf : x.blocks.map f = x.blocks) {S T : Multiset (Multiset α)} (hST : S + T ≤ x.blocks)
    (hS : S ≠ 0) (hT : T ≠ 0) (hne : S + T ≠ x.blocks) :
    S.map f + T.map f ≤ x.blocks ∧ S.map f ≠ 0 ∧ T.map f ≠ 0 ∧ S.map f + T.map f ≠ x.blocks := by
  refine ⟨?_, by simpa using hS, by simpa using hT, ?_⟩
  · rw [← Multiset.map_add]; conv_rhs => rw [← hf]
    exact Multiset.map_le_map hST
  · intro h
    have hlt := Multiset.card_lt_card (lt_of_le_of_ne hST hne)
    have := congrArg Multiset.card h
    rw [← Multiset.map_add, Multiset.card_map] at this
    omega

theorem relSelf_comp (x : MultisetPartition s) {f g : Multiset α → Multiset α}
    (hf : x.blocks.map f = x.blocks) (rf : RelSelf x f) (rg : RelSelf x g) : RelSelf x (g ∘ f) := by
  intro S T hST hS hT hne
  obtain ⟨h1, h2, h3, h4⟩ := relSelf_hyp x hf hST hS hT hne
  rw [rf S T hST hS hT hne, rg _ _ h1 h2 h3 h4, Multiset.map_map, Multiset.map_map]

theorem relSelf_congr (x : MultisetPartition s) {f g : Multiset α → Multiset α}
    (h : ∀ a ∈ x.blocks, f a = g a) (rf : RelSelf x f) : RelSelf x g := by
  intro S T hST hS hT hne
  have e : ∀ K ≤ x.blocks, K.map f = K.map g := fun K hK =>
    Multiset.map_congr rfl fun a ha => h a (Multiset.mem_of_le hK ha)
  rw [← e S (le_trans (Multiset.le_add_right S T) hST), ← e T (le_trans (Multiset.le_add_left T S) hST)]
  exact rf S T hST hS hT hne

/-- Every automorphism of the upper interval is induced by a map of the blocks. -/
def IndAll (x : MultisetPartition s) : Prop :=
  ∀ Φ : Set.Ici x ≃o Set.Ici x, ∃ (π : Multiset α → Multiset α) (hπ : x.blocks.map π = x.blocks),
    (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
      ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap x (ren π hπ A)

theorem bext_map_inv (x : MultisetPartition s) (σ : Equiv.Perm (Blk x))
    (h : x.blocks.map (bext x σ) = x.blocks) : x.blocks.map (bext x σ⁻¹) = x.blocks := by
  conv_lhs => rw [← h]
  rw [Multiset.map_map, ← bext_mul, inv_mul_cancel, bext_one, Multiset.map_id]

/-- The permutations of the different blocks that preserve the multiplicities and the relations.
With two blocks `{a, b}` the exchange of `a` and `b` lies in `relGroup x` (there is no proper
relation) but acts as the identity on the upper interval, which has two elements; so the theorem
`upperAutEquiv` needs at least three blocks. -/
def relGroup (x : MultisetPartition s) : Subgroup (Equiv.Perm (Blk x)) where
  carrier := {σ | x.blocks.map (bext x σ) = x.blocks ∧ RelSelf x (bext x σ)}
  one_mem' := by
    refine ⟨by rw [bext_one, Multiset.map_id], ?_⟩
    intro S T _ _ _ _
    rw [bext_one, Multiset.map_id, Multiset.map_id]
  mul_mem' := by
    rintro σ τ ⟨hσ, rσ⟩ ⟨hτ, rτ⟩
    refine ⟨?_, ?_⟩
    · rw [bext_mul, ← Multiset.map_map, hτ, hσ]
    · rw [bext_mul]; exact relSelf_comp x hτ rτ rσ
  inv_mem' := by
    rintro σ ⟨hσ, rσ⟩
    have hi := bext_map_inv x σ hσ
    refine ⟨hi, ?_⟩
    intro S T hST hS hT hne
    obtain ⟨h1, h2, h3, h4⟩ := relSelf_hyp x hi hST hS hT hne
    have := rσ _ _ h1 h2 h3 h4
    rw [Multiset.map_map, Multiset.map_map, ← bext_mul, mul_inv_cancel, bext_one,
      Multiset.map_id, Multiset.map_id] at this
    exact this.symm

theorem mem_relGroup (x : MultisetPartition s) (σ : Equiv.Perm (Blk x)) :
    σ ∈ relGroup x ↔ x.blocks.map (bext x σ) = x.blocks ∧ RelSelf x (bext x σ) := Iff.rfl

/-- The automorphism induced by a permutation in `relGroup x`. -/
noncomputable def autOf (x : MultisetPartition s) (σ : relGroup x) : Set.Ici x ≃o Set.Ici x :=
  Classical.choose (ici_iso_of_rel_spec x x (bext x σ.1) (bext_inj x σ.1) σ.2.1 σ.2.2)

theorem autOf_upMap (x : MultisetPartition s) (σ : relGroup x) (A : MultisetPartition x.blocks) :
    autOf x σ (upMap x A) = upMap x (ren (bext x σ.1) σ.2.1 A) :=
  Classical.choose_spec (ici_iso_of_rel_spec x x (bext x σ.1) (bext_inj x σ.1) σ.2.1 σ.2.2) A

theorem autOf_mul (x : MultisetPartition s) (σ τ : relGroup x) :
    autOf x (σ * τ) = autOf x σ * autOf x τ := by
  apply iso_eq_of_upMap
  intro A
  rw [RelIso.mul_apply, autOf_upMap, autOf_upMap, autOf_upMap]
  congr 1
  apply MultisetPartition.ext
  rw [ren_blocks, ren_blocks, ren_blocks, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro G _
  simp only [Function.comp_apply, Multiset.map_map]
  rw [Subgroup.coe_mul, bext_mul]
  rfl

/-- The automorphisms induced by the permutations in `relGroup x`. -/
noncomputable def autHom (x : MultisetPartition s) : relGroup x →* (Set.Ici x ≃o Set.Ici x) :=
  MonoidHom.mk' (autOf x) (autOf_mul x)

theorem autHom_apply (x : MultisetPartition s) (σ : relGroup x) : autHom x σ = autOf x σ := rfl

/-- With at least three blocks, different permutations induce different automorphisms. -/
theorem autHom_injective (x : MultisetPartition s) (hk : 3 ≤ x.blocks.card) :
    Function.Injective (autHom x) := by
  rw [injective_iff_map_eq_one]
  intro σ h1
  rw [autHom_apply] at h1
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨a, ha⟩
  show σ.1 ⟨a, ha⟩ = ⟨a, ha⟩
  by_contra hne
  have hb : bext x σ.1 a ≠ a := by
    rw [bext_of_mem x σ.1 ha]; intro h; exact hne (Subtype.ext h)
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem ha
  have hR0 : R ≠ 0 := by
    intro h; rw [h] at hR; rw [hR] at hk; simp at hk
  let A : MultisetPartition x.blocks :=
    ⟨{a} ::ₘ R ::ₘ 0, by rw [hR]; simp [Multiset.singleton_add], by
      intro G hG
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hG
      rcases hG with rfl | rfl
      · exact Multiset.singleton_ne_zero a
      · exact hR0⟩
  have e := autOf_upMap x σ A
  rw [h1] at e
  change upMap x A = _ at e
  have e' : ((({a} ::ₘ R ::ₘ 0 : Multiset (Multiset (Multiset α)))).map Multiset.sum) =
      (({a} ::ₘ R ::ₘ 0 : Multiset (Multiset (Multiset α))).map
        (Multiset.map (bext x σ.1))).map Multiset.sum :=
    congrArg (fun z : Set.Ici x => z.1.blocks) e
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_singleton,
    Multiset.map_singleton] at e'
  rcases Multiset.cons_eq_cons.mp e' with ⟨h, -⟩ | ⟨-, cs, h2, -⟩
  · exact hb h.symm
  have hm : bext x σ.1 a ∈ R.sum ::ₘ (0 : Multiset (Multiset α)) := by
    rw [h2]; exact Multiset.mem_cons_self _ _
  have hs : bext x σ.1 a = R.sum := by simpa using hm
  have hbR : bext x σ.1 a ∈ R := by
    have := bext_mem x σ.1 ha
    rw [hR, Multiset.mem_cons] at this
    rcases this with h | h
    · exact absurd h hb
    · exact h
  obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hbR
  have hsum : R'.sum = 0 := by
    have := hs
    rw [hR', Multiset.sum_cons] at this
    exact (add_eq_left.mp this.symm)
  have hcard : R'.card ≠ 0 := by
    have := congrArg Multiset.card hR
    rw [hR', Multiset.card_cons, Multiset.card_cons] at this
    omega
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hcard)
  have hc0 : c = 0 := by
    have := Multiset.le_sum_of_mem hc
    rw [hsum] at this
    exact Multiset.le_zero.mp this
  exact x.blocks_ne_zero c (by rw [hR, hR']; simp [hc]) hc0

/-- If every automorphism is induced by a map of the blocks, every automorphism comes from
`relGroup x`. -/
theorem autHom_surjective (x : MultisetPartition s) (hI : IndAll x) :
    Function.Surjective (autHom x) := by
  intro Φ
  obtain ⟨π, hπ, hinj, main⟩ := hI Φ
  have hrel := rel_of_induced x x Φ π hπ main
  have mem : ∀ a ∈ x.blocks, π a ∈ x.blocks := fun a ha => by
    rw [← hπ]; exact Multiset.mem_map_of_mem _ ha
  let f : Blk x → Blk x := fun b => ⟨π b.1, mem b.1 b.2⟩
  have fbij : Function.Bijective f := by
    refine ⟨fun b c h => Subtype.ext (hinj b.1 b.2 c.1 c.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨u, hu⟩
    have hu' := hu
    rw [← hπ] at hu'
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hu'
    exact ⟨⟨a, ha⟩, rfl⟩
  let σ : Equiv.Perm (Blk x) := Equiv.ofBijective f fbij
  have agree : ∀ a ∈ x.blocks, bext x σ a = π a := fun a ha => by
    rw [bext_of_mem x σ ha]; rfl
  have hmap : x.blocks.map (bext x σ) = x.blocks := by
    conv_rhs => rw [← hπ]
    exact Multiset.map_congr rfl agree
  have hσ : σ ∈ relGroup x :=
    ⟨hmap, relSelf_congr x (fun a ha => (agree a ha).symm) hrel⟩
  refine ⟨⟨σ, hσ⟩, ?_⟩
  rw [autHom_apply]
  apply iso_eq_of_upMap
  intro A
  rw [autOf_upMap, main]
  congr 1
  exact ren_congr _ _ agree A

/-- **The automorphism group of an upper interval.**  Let `x` have at least three blocks, and let
every automorphism of the upper interval above `x` be induced by a map of the blocks.  Then the
automorphism group is isomorphic to the group of permutations of the different blocks of `x` that
preserve the multiplicities and the relations `ΣS = ΣT`. -/
noncomputable def upperAutEquiv (x : MultisetPartition s) (hk : 3 ≤ x.blocks.card)
    (hI : IndAll x) : (Set.Ici x ≃o Set.Ici x) ≃* relGroup x :=
  (MulEquiv.ofBijective (autHom x) ⟨autHom_injective x hk, autHom_surjective x hI⟩).symm

theorem upperAutEquiv_symm_apply (x : MultisetPartition s) (hk : 3 ≤ x.blocks.card)
    (hI : IndAll x) (σ : relGroup x) : (upperAutEquiv x hk hI).symm σ = autOf x σ := rfl

/-- The hypothesis `IndAll` holds with at least three different blocks, outside the exceptions. -/
theorem indAll_multi3 (x : MultisetPartition s) (h3 : 3 ≤ x.blocks.toFinset.card)
    (hE : ¬ Exc x.blocks) : IndAll x := fun Φ => iso_induced_multi3 x x h3 hE Φ

/-- **The automorphism group, at least three different blocks, outside the exceptions.** -/
noncomputable def upperAutEquiv_multi3 (x : MultisetPartition s)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hE : ¬ Exc x.blocks) :
    (Set.Ici x ≃o Set.Ici x) ≃* relGroup x :=
  upperAutEquiv x (le_trans h3 (Multiset.toFinset_card_le _)) (indAll_multi3 x h3 hE)

/-- The statement as a `Nonempty`, at least three different blocks, outside the exceptions. -/
theorem upper_aut_multi3 (x : MultisetPartition s) (h3 : 3 ≤ x.blocks.toFinset.card)
    (hE : ¬ Exc x.blocks) : Nonempty ((Set.Ici x ≃o Set.Ici x) ≃* relGroup x) :=
  ⟨upperAutEquiv_multi3 x h3 hE⟩

end upperAut

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.upperAutEquiv
#print axioms OMA.S_oeis_a369713.upper_aut_multi3
#print axioms OMA.S_oeis_a369713.upperAutEquiv_symm_apply
