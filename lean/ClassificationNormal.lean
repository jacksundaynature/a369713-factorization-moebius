import ClassificationBase

/-! # The normal form `N` of paper 5 (Definition 1.0′, Section 5, Proposition 5.5)

The sections `packTools`, `ruleR2` and `ruleR2main` below are copied verbatim from
`IntervalGluing.lean` (they are not in `ClassificationBase`). -/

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

/-! ## The normal form `N` (paper 5, Definition 1.0′, Section 5, Proposition 5.5) -/

namespace OMA.S_oeis_a369713

section normalForm

variable {α : Type*} [DecidableEq α]

theorem count_tb' {u v : α} {k e : ℕ} (huv : e = 0 ∨ u ≠ v) : (tb u v k e).count u = k := by
  rcases huv with rfl | huv
  · simp [tb]
  · exact count_tb huv k e

/-- **(N1) Normal form** (paper 5, Definition 1.0′; the shape of the output of `N`). A multiset
`Z` of monomials (for `x ∈ V_s`, `Z = x̄ = nonunit x.blocks`) is normal if (i) for `k ∈ {3, 4}`,
`e ≤ 1`, `u ≠ v` or `e = 0` (for `e = 0` the colour `v` plays no role), whenever `u^k v^e ∈ Z`, another member of `Z` (one copy of `u^k v^e` removed)
has `u`-degree `≥ 2` (rule R2 does not apply); and (ii) whenever `u²v ∈ Z` (`u ≠ v`), another
member of `Z` shares at least two elements with it (it is not isolated). -/
def IsNormal (Z : Multiset (Multiset α)) : Prop :=
  (∀ (u v : α) (k e : ℕ), (k = 3 ∨ k = 4) → e ≤ 1 → (e = 0 ∨ u ≠ v) → tb u v k e ∈ Z →
    ∃ C ∈ Z.erase (tb u v k e), 2 ≤ C.count u) ∧
  (∀ u v : α, u ≠ v → ({u, u, v} : Multiset α) ∈ Z →
    ∃ C ∈ Z.erase {u, u, v}, 2 ≤ (C ∩ {u, u, v}).card)

/-- Sanity check for one-colour types: `{u³}` and `{u⁴}` are never normal (no other colour is
needed for `e = 0`). -/
theorem not_isNormal_cube (u : α) : ¬ IsNormal ({Multiset.replicate 3 u} : Multiset (Multiset α)) := by
  intro h
  obtain ⟨C, hC, -⟩ := h.1 u u 3 0 (Or.inl rfl) (Nat.zero_le _) (Or.inl rfl) (by simp [tb])
  simp [tb] at hC

theorem not_isNormal_quartic (u : α) :
    ¬ IsNormal ({Multiset.replicate 4 u} : Multiset (Multiset α)) := by
  intro h
  obtain ⟨C, hC, -⟩ := h.1 u u 4 0 (Or.inr rfl) (Nat.zero_le _) (Or.inl rfl) (by simp [tb])
  simp [tb] at hC

/-- **(N2) One rewriting step**: rule R2 (`u^k v^e ↦ u², u^{k-1} v^e` when every other member has
`u`-degree `≤ 1`), or the product rule on an isolated `u²v` (`u²v ↦ u², uv` when every other member
shares at most one element with `u²v`). -/
inductive NStep : Multiset (Multiset α) → Multiset (Multiset α) → Prop
  | r2 (u v : α) (k e : ℕ) (hk : k = 3 ∨ k = 4) (he : e ≤ 1)
      (huv : e = 0 ∨ u ≠ v) (R : Multiset (Multiset α)) (hR : ∀ C ∈ R, C.count u ≤ 1) :
      NStep (tb u v k e ::ₘ R) ({u, u} ::ₘ tb u v (k - 1) e ::ₘ R)
  | iso (u v : α) (huv : u ≠ v) (R : Multiset (Multiset α))
      (hR : ∀ C ∈ R, (C ∩ {u, u, v}).card ≤ 1) :
      NStep ({u, u, v} ::ₘ R) ({u, u} ::ₘ {u, v} ::ₘ R)

/-- `Z` is normal exactly when no rewriting step applies. -/
theorem isNormal_iff_no_step (Z : Multiset (Multiset α)) :
    IsNormal Z ↔ ∀ Z', ¬ NStep Z Z' := by
  constructor
  · intro hN Z' h
    cases h with
    | r2 u v k e hk he huv R hR =>
      obtain ⟨C, hC, h2⟩ := hN.1 u v k e hk he huv (Multiset.mem_cons_self _ _)
      rw [Multiset.erase_cons_head] at hC
      have := hR C hC
      omega
    | iso u v huv R hR =>
      obtain ⟨C, hC, h2⟩ := hN.2 u v huv (Multiset.mem_cons_self _ _)
      rw [Multiset.erase_cons_head] at hC
      have := hR C hC
      omega
  · intro h
    constructor
    · intro u v k e hk he huv hT
      by_contra hne
      push Not at hne
      have hs := NStep.r2 u v k e hk he huv (Z.erase (tb u v k e))
        (fun C hC => by have := hne C hC; omega)
      rw [Multiset.cons_erase hT] at hs
      exact h _ hs
    · intro u v huv hT
      by_contra hne
      push Not at hne
      have hs := NStep.iso u v huv (Z.erase {u, u, v}) (fun C hC => by have := hne C hC; omega)
      rw [Multiset.cons_erase hT] at hs
      exact h _ hs

/-! ### (N3) Termination and existence -/

/-- The termination measure `∑_{D ∈ Z} |D|²`. -/
def nMeasure (Z : Multiset (Multiset α)) : ℕ := (Z.map (fun D => D.card ^ 2)).sum

theorem nStep_measure {Z Z' : Multiset (Multiset α)} (h : NStep Z Z') :
    nMeasure Z' < nMeasure Z := by
  cases h with
  | r2 u v k e hk he huv R hR =>
    simp only [nMeasure, Multiset.map_cons, Multiset.sum_cons, tb, Multiset.card_add,
      Multiset.card_replicate, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton]
    rcases hk with rfl | rfl <;> interval_cases e <;> norm_num <;> omega
  | iso u v huv R hR =>
    simp only [nMeasure, Multiset.map_cons, Multiset.sum_cons, Multiset.insert_eq_cons,
      Multiset.card_cons, Multiset.card_singleton]
    omega

/-- Every `Z` reaches a normal form in finitely many steps. -/
theorem exists_normal (Z : Multiset (Multiset α)) :
    ∃ Z', Relation.ReflTransGen NStep Z Z' ∧ IsNormal Z' := by
  induction hn : nMeasure Z using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    by_cases hN : IsNormal Z
    · exact ⟨Z, Relation.ReflTransGen.refl, hN⟩
    · obtain ⟨Z1, h1⟩ : ∃ Z1, NStep Z Z1 := by
        by_contra hc
        push Not at hc
        exact hN ((isNormal_iff_no_step Z).mpr hc)
      obtain ⟨Z', h', hN'⟩ := ih _ (hn ▸ nStep_measure h1) Z1 rfl
      exact ⟨Z', Relation.ReflTransGen.head h1 h', hN'⟩

/-- The steps keep the members non-unit. -/
theorem nStep_two_le {Z Z' : Multiset (Multiset α)} (h : NStep Z Z')
    (hZ : ∀ D ∈ Z, 2 ≤ D.card) : ∀ D ∈ Z', 2 ≤ D.card := by
  cases h with
  | r2 u v k e hk he huv R hR =>
    intro D hD
    simp only [Multiset.mem_cons] at hD
    rcases hD with rfl | rfl | hD
    · simp
    · simp only [tb, Multiset.card_add, Multiset.card_replicate]; omega
    · exact hZ D (Multiset.mem_cons_of_mem hD)
  | iso u v huv R hR =>
    intro D hD
    simp only [Multiset.mem_cons] at hD
    rcases hD with rfl | rfl | hD
    · simp
    · simp
    · exact hZ D (Multiset.mem_cons_of_mem hD)

theorem rtg_two_le {Z Z' : Multiset (Multiset α)} (h : Relation.ReflTransGen NStep Z Z')
    (hZ : ∀ D ∈ Z, 2 ≤ D.card) : ∀ D ∈ Z', 2 ≤ D.card := by
  induction h with
  | refl => exact hZ
  | tail _ hbc ih => exact nStep_two_le hbc ih

end normalForm

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section normalConfluence

variable {α : Type*} [DecidableEq α]

/-- A step at the member `A` with pieces `a1, a2` in the context `R`. -/
def NAt (A a1 a2 : Multiset α) (R : Multiset (Multiset α)) : Prop :=
  (∃ (u v : α) (k e : ℕ), (k = 3 ∨ k = 4) ∧ e ≤ 1 ∧ (e = 0 ∨ u ≠ v) ∧ A = tb u v k e ∧ a1 = {u, u} ∧
    a2 = tb u v (k - 1) e ∧ ∀ C ∈ R, C.count u ≤ 1) ∨
  (∃ u v : α, u ≠ v ∧ A = {u, u, v} ∧ a1 = {u, u} ∧ a2 = {u, v} ∧
    ∀ C ∈ R, (C ∩ {u, u, v}).card ≤ 1)

theorem nStep_iff_at {Z Z' : Multiset (Multiset α)} :
    NStep Z Z' ↔ ∃ A a1 a2 R, Z = A ::ₘ R ∧ Z' = a1 ::ₘ a2 ::ₘ R ∧ NAt A a1 a2 R := by
  constructor
  · intro h
    cases h with
    | r2 u v k e hk he huv R hR =>
      exact ⟨_, _, _, R, rfl, rfl, Or.inl ⟨u, v, k, e, hk, he, huv, rfl, rfl, rfl, hR⟩⟩
    | iso u v huv R hR =>
      exact ⟨_, _, _, R, rfl, rfl, Or.inr ⟨u, v, huv, rfl, rfl, rfl, hR⟩⟩
  · rintro ⟨A, a1, a2, R, rfl, rfl, ⟨u, v, k, e, hk, he, huv, rfl, rfl, rfl, hR⟩ |
      ⟨u, v, huv, rfl, rfl, rfl, hR⟩⟩
    · exact NStep.r2 u v k e hk he huv R hR
    · exact NStep.iso u v huv R hR

theorem uu_le_uuv (u v : α) : ({u, u} : Multiset α) ≤ {u, u, v} :=
  Multiset.cons_le_cons u (Multiset.cons_le_cons u (Multiset.zero_le _))

theorem uv_le_uuv (u v : α) : ({u, v} : Multiset α) ≤ {u, u, v} :=
  Multiset.cons_le_cons u (Multiset.le_cons_self _ u)

/-- The pieces are below the member. -/
theorem nAt_le {A a1 a2 : Multiset α} {R : Multiset (Multiset α)} (h : NAt A a1 a2 R) :
    a1 ≤ A ∧ a2 ≤ A := by
  rcases h with ⟨u, v, k, e, hk, he, huv, rfl, rfl, rfl, -⟩ | ⟨u, v, huv, rfl, rfl, rfl, -⟩
  · constructor
    · show Multiset.replicate 2 u ≤ tb u v k e
      exact (Multiset.replicate_le_replicate u |>.mpr (by omega)).trans (Multiset.le_add_right _ _)
    · unfold tb
      exact add_le_add (Multiset.replicate_le_replicate u |>.mpr (by omega)) le_rfl
  · exact ⟨uu_le_uuv u v, uv_le_uuv u v⟩

/-- The side condition only gets weaker when the context gets smaller. -/
theorem nAt_mono {A a1 a2 : Multiset α} {R R' : Multiset (Multiset α)} (h : NAt A a1 a2 R)
    (hR : ∀ C ∈ R', ∃ C' ∈ R, C ≤ C') : NAt A a1 a2 R' := by
  rcases h with ⟨u, v, k, e, hk, he, huv, hA, h1, h2, hc⟩ | ⟨u, v, huv, hA, h1, h2, hc⟩
  · refine Or.inl ⟨u, v, k, e, hk, he, huv, hA, h1, h2, fun C hC => ?_⟩
    obtain ⟨C', hC', hle⟩ := hR C hC
    exact (Multiset.count_le_of_le u hle).trans (hc C' hC')
  · refine Or.inr ⟨u, v, huv, hA, h1, h2, fun C hC => ?_⟩
    obtain ⟨C', hC', hle⟩ := hR C hC
    refine le_trans (Multiset.card_le_card ?_) (hc C' hC')
    exact Multiset.le_inter (Multiset.inter_le_left.trans hle) Multiset.inter_le_right

theorem count_tb_ne {u v w : α} (hw : w ≠ u) (k e : ℕ) : (tb u v k e).count w ≤ e := by
  simp only [tb, Multiset.count_add, Multiset.count_replicate]
  split_ifs <;> simp_all

theorem count_uuv (u v : α) (huv : u ≠ v) : ({u, u, v} : Multiset α).count u = 2 := by
  simp [huv]

theorem count_uuv_ne {u v w : α} (hw : w ≠ u) : ({u, u, v} : Multiset α).count w ≤ 1 := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> simp_all

/-- The pieces are determined by the member. -/
theorem nAt_det {A a1 a2 b1 b2 : Multiset α} {R R' : Multiset (Multiset α)}
    (h : NAt A a1 a2 R) (h' : NAt A b1 b2 R') : a1 = b1 ∧ a2 = b2 := by
  rcases h with ⟨u, v, k, e, hk, he, huv, rfl, rfl, rfl, -⟩ | ⟨u, v, huv, rfl, rfl, rfl, -⟩
  · rcases h' with ⟨u', v', k', e', hk', he', huv', hA, rfl, rfl, -⟩ |
      ⟨u', v', huv', hA, rfl, rfl, -⟩
    · have hu : u = u' := by
        by_contra hne
        have h1 := congrArg (Multiset.count u') hA
        rw [count_tb' huv'] at h1
        have := count_tb_ne (v := v) (Ne.symm hne) k e
        omega
      subst hu
      have hk : k = k' := by
        have h1 := congrArg (Multiset.count u) hA
        rwa [count_tb' huv, count_tb' huv'] at h1
      subst hk
      have hrep : Multiset.replicate e v = Multiset.replicate e' v' :=
        add_left_cancel (a := Multiset.replicate k u) hA
      exact ⟨rfl, by simp only [tb]; rw [hrep]⟩
    · exfalso
      have h1 := congrArg (Multiset.count u') hA
      rw [count_uuv u' v' huv'] at h1
      by_cases hu : u' = u
      · subst hu; rw [count_tb' huv] at h1; omega
      · have := count_tb_ne (v := v) hu k e; omega
  · rcases h' with ⟨u', v', k', e', hk', he', huv', hA, rfl, rfl, -⟩ |
      ⟨u', v', huv', hA, rfl, rfl, -⟩
    · exfalso
      have h1 := congrArg (Multiset.count u') hA
      rw [count_tb' huv'] at h1
      by_cases hu : u' = u
      · subst hu; rw [count_uuv u' v huv] at h1; omega
      · have := count_uuv_ne (v := v) hu; omega
    · have hu : u = u' := by
        by_contra hne
        have h1 := congrArg (Multiset.count u) hA
        rw [count_uuv u v huv] at h1
        have := count_uuv_ne (v := v') hne
        omega
      subst hu
      have hv : v = v' := by
        have h1 : ({v} : Multiset α) = {v'} :=
          (Multiset.cons_inj_right u).mp ((Multiset.cons_inj_right u).mp hA)
        exact Multiset.singleton_inj.mp h1
      subst hv
      exact ⟨rfl, rfl⟩

theorem cons_rot (a b c : Multiset α) (Q : Multiset (Multiset α)) :
    a ::ₘ b ::ₘ c ::ₘ Q = c ::ₘ a ::ₘ b ::ₘ Q := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]

/-- **Local confluence, in the diamond form**: two steps from the same `Z` are joined by one
step on each side (or coincide). -/
theorem nStep_diamond {Z B C : Multiset (Multiset α)} (h1 : NStep Z B) (h2 : NStep Z C) :
    ∃ D, Relation.ReflGen NStep B D ∧ Relation.ReflTransGen NStep C D := by
  rw [nStep_iff_at] at h1 h2
  obtain ⟨A, a1, a2, R, rfl, rfl, hA⟩ := h1
  obtain ⟨A', b1, b2, R', hZ, rfl, hA'⟩ := h2
  by_cases hAA : A = A'
  · subst hAA
    have hR := (Multiset.cons_inj_right A).mp hZ
    subst hR
    obtain ⟨rfl, rfl⟩ := nAt_det hA hA'
    exact ⟨_, Relation.ReflGen.refl, Relation.ReflTransGen.refl⟩
  · obtain ⟨-, Q, rfl, rfl⟩ := (Multiset.cons_eq_cons.mp hZ).resolve_left (fun h => hAA h.1)
    have hle1 := nAt_le hA
    have hle2 := nAt_le hA'
    refine ⟨a1 ::ₘ a2 ::ₘ b1 ::ₘ b2 ::ₘ Q, Relation.ReflGen.single ?_,
      Relation.ReflTransGen.single ?_⟩
    · rw [nStep_iff_at]
      refine ⟨A', b1, b2, a1 ::ₘ a2 ::ₘ Q, cons_rot _ _ _ _, ?_, ?_⟩
      · simp only [← Multiset.singleton_add]; abel
      · apply nAt_mono hA'
        intro C hC
        simp only [Multiset.mem_cons] at hC
        rcases hC with rfl | rfl | hC
        · exact ⟨A, Multiset.mem_cons_self _ _, hle1.1⟩
        · exact ⟨A, Multiset.mem_cons_self _ _, hle1.2⟩
        · exact ⟨C, Multiset.mem_cons_of_mem hC, le_rfl⟩
    · rw [nStep_iff_at]
      refine ⟨A, a1, a2, b1 ::ₘ b2 ::ₘ Q, cons_rot _ _ _ _, rfl, ?_⟩
      apply nAt_mono hA
      intro C hC
      simp only [Multiset.mem_cons] at hC
      rcases hC with rfl | rfl | hC
      · exact ⟨A', Multiset.mem_cons_self _ _, hle2.1⟩
      · exact ⟨A', Multiset.mem_cons_self _ _, hle2.2⟩
      · exact ⟨C, Multiset.mem_cons_of_mem hC, le_rfl⟩

/-- Confluence (Church–Rosser). -/
theorem nStep_confluent {Z B C : Multiset (Multiset α)} (hB : Relation.ReflTransGen NStep Z B)
    (hC : Relation.ReflTransGen NStep Z C) : Relation.Join (Relation.ReflTransGen NStep) B C :=
  Relation.church_rosser (fun _ _ _ => nStep_diamond) hB hC

theorem eq_of_isNormal_of_rtg {B D : Multiset (Multiset α)} (hN : IsNormal B)
    (h : Relation.ReflTransGen NStep B D) : B = D := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, -⟩
  · rfl
  · exact absurd hc ((isNormal_iff_no_step B).mp hN c)

/-- **(N4) Uniqueness**: all rewriting sequences from `Z` that end in a normal form end in the
same one. -/
theorem normal_unique {Z B C : Multiset (Multiset α)} (hB : Relation.ReflTransGen NStep Z B)
    (hNB : IsNormal B) (hC : Relation.ReflTransGen NStep Z C) (hNC : IsNormal C) : B = C := by
  obtain ⟨D, hBD, hCD⟩ := nStep_confluent hB hC
  rw [eq_of_isNormal_of_rtg hNB hBD, eq_of_isNormal_of_rtg hNC hCD]

/-- **(N5) The normal form `N(Z)`**: the unique normal form reachable from `Z`. -/
noncomputable def normalForm (Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  Classical.choose (exists_normal Z)

theorem normalForm_spec (Z : Multiset (Multiset α)) :
    Relation.ReflTransGen NStep Z (normalForm Z) ∧ IsNormal (normalForm Z) :=
  Classical.choose_spec (exists_normal Z)

/-- Every rewriting sequence from `Z` ending in a normal form ends in `N(Z)`. -/
theorem normalForm_eq {Z W : Multiset (Multiset α)} (h : Relation.ReflTransGen NStep Z W)
    (hW : IsNormal W) : normalForm Z = W :=
  normal_unique (normalForm_spec Z).1 (normalForm_spec Z).2 h hW

theorem isNormal_normalForm (Z : Multiset (Multiset α)) : IsNormal (normalForm Z) :=
  (normalForm_spec Z).2

theorem normalForm_idem (Z : Multiset (Multiset α)) :
    normalForm (normalForm Z) = normalForm Z :=
  normalForm_eq Relation.ReflTransGen.refl (isNormal_normalForm Z)

theorem isNormal_iff_normalForm_eq (Z : Multiset (Multiset α)) :
    IsNormal Z ↔ normalForm Z = Z :=
  ⟨fun h => normalForm_eq Relation.ReflTransGen.refl h,
    fun h => h ▸ isNormal_normalForm Z⟩

/-- `N` is constant along rewriting (in particular `N(Z) = N(Z')` when `Z, Z'` differ by one
application of R2 or of the product rule). -/
theorem normalForm_rtg {Z Z' : Multiset (Multiset α)} (h : Relation.ReflTransGen NStep Z Z') :
    normalForm Z = normalForm Z' :=
  normalForm_eq (h.trans (normalForm_spec Z').1) (isNormal_normalForm Z')

theorem normalForm_step {Z Z' : Multiset (Multiset α)} (h : NStep Z Z') :
    normalForm Z = normalForm Z' :=
  normalForm_rtg (Relation.ReflTransGen.single h)

end normalConfluence

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section normalIntervals

variable {α : Type*} [DecidableEq α]

/-! ### The product rule `V(u²v) ≅ ↓⟨u², uv⟩` (paper 5, Lemma 5.3), by a finite check on `Fin 2` -/

/-- Candidate non-unit models over `Fin 2`: at most two monomials dividing `u³v`. -/
def candU2 : Multiset (Multiset (Multiset (Fin 2))) :=
  let P : Multiset (Multiset (Fin 2)) :=
    ((tb (0 : Fin 2) 1 3 1).powerset.filter (fun D => 2 ≤ D.card)).dedup
  (({0} : Multiset (Multiset (Multiset (Fin 2)))) +
    P.map (fun D => ({D} : Multiset (Multiset (Fin 2)))) +
    (P ×ˢ P).map (fun p : Multiset (Fin 2) × Multiset (Fin 2) =>
      ({p.1, p.2} : Multiset (Multiset (Fin 2))))).dedup

/-- `{u²v} ↦ {u², uv}`, identity otherwise (over `Fin 2`, `u = 0`, `v = 1`). -/
def fU2 (N : Multiset (Multiset (Fin 2))) : Multiset (Multiset (Fin 2)) :=
  if N = {{0, 0, 1}} then {{0, 0}, {0, 1}} else N

def gU2 (N : Multiset (Multiset (Fin 2))) : Multiset (Multiset (Fin 2)) :=
  if N = {{0, 0}, {0, 1}} then {{0, 0, 1}} else N

def cXU2 : Multiset (Multiset (Multiset (Fin 2))) := candU2.filter (fun H => Pack H {{0, 0, 1}})

def cYU2 : Multiset (Multiset (Multiset (Fin 2))) :=
  candU2.filter (fun H => Pack H {{0, 0}, {0, 1}})

/-- The finite part of the product rule. -/
def U2Finite : Prop :=
  (∀ H ∈ cXU2, fU2 H ∈ cYU2 ∧ gU2 (fU2 H) = H ∧ ∀ D ∈ H, 2 ≤ D.card) ∧
  (∀ H ∈ cYU2, gU2 H ∈ cXU2 ∧ fU2 (gU2 H) = H ∧ ∀ D ∈ H, 2 ≤ D.card) ∧
  (∀ H ∈ cXU2, ∀ H' ∈ cXU2, (Pack H H' ↔ Pack (fU2 H) (fU2 H')))

theorem u2Finite : U2Finite := by
  unfold U2Finite
  decide

theorem two_card_le_card_sum {H : Multiset (Multiset α)} (hH : ∀ D ∈ H, 2 ≤ D.card) :
    2 * H.card ≤ H.sum.card := by
  induction H using Multiset.induction_on with
  | empty => simp
  | cons D H ih =>
    have h1 := hH D (Multiset.mem_cons_self D H)
    have h2 := ih (fun E hE => hH E (Multiset.mem_cons_of_mem hE))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
    omega

/-- Membership of a transported model in the finite candidate list. -/
theorem mem_candU2 {u v : α} (huv : u ≠ v) {H : Multiset (Multiset α)}
    (hblk : ∀ D ∈ H, 2 ≤ D.card ∧ D ≤ tb u v 3 1) (hcard : H.card ≤ 2) :
    H.map (Multiset.map (h2 u)) ∈ candU2 ∧
      (H.map (Multiset.map (h2 u))).map (Multiset.map (g2 u v)) = H := by
  have hl : ∀ D ∈ H, (D.map (h2 u)).map (g2 u v) = D := fun D hD =>
    lift_block huv D (fun a ha => mem_tb (Multiset.mem_of_le (hblk D hD).2 ha))
  have hlift : (H.map (Multiset.map (h2 u))).map (Multiset.map (g2 u v)) = H := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id H]
    exact Multiset.map_congr rfl (fun D hD => hl D hD)
  refine ⟨?_, hlift⟩
  have hP : ∀ D ∈ H, D.map (h2 u) ∈
      ((tb (0 : Fin 2) 1 3 1).powerset.filter (fun D => 2 ≤ D.card)).dedup := by
    intro D hD
    rw [Multiset.mem_dedup, Multiset.mem_filter, Multiset.mem_powerset]
    have hg := g2_injective huv (u := u) (v := v)
    constructor
    · rw [← Multiset.map_le_map_iff hg, hl D hD, tb_map]
      exact (hblk D hD).2
    · rw [Multiset.card_map]; exact (hblk D hD).1
  have hcard' : (H.map (Multiset.map (h2 u))).card ≤ 2 := by rw [Multiset.card_map]; omega
  unfold candU2
  simp only
  rw [Multiset.mem_dedup]
  have hP' : ∀ D ∈ H.map (Multiset.map (h2 u)),
      D ∈ ((tb (0 : Fin 2) 1 3 1).powerset.filter (fun D => 2 ≤ D.card)).dedup := by
    intro D hD
    obtain ⟨D', hD', rfl⟩ := Multiset.mem_map.mp hD
    exact hP D' hD'
  generalize H.map (Multiset.map (h2 u)) = H₀ at hP' hcard' ⊢
  rcases Nat.lt_or_ge H₀.card 1 with h0 | h1
  · have : H₀ = 0 := Multiset.card_eq_zero.mp (by omega)
    subst this
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
      (Or.inl (Multiset.mem_singleton_self _))))
  rcases Nat.lt_or_ge H₀.card 2 with h1' | h2'
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (show H₀.card = 1 by omega)
    refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
    exact Multiset.mem_map.mpr ⟨a, hP' a (Multiset.mem_singleton_self a), rfl⟩
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp (show H₀.card = 2 by omega)
    refine Multiset.mem_add.mpr (Or.inr ?_)
    refine Multiset.mem_map.mpr ⟨(a, b), Multiset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact hP' a (by simp)
    · exact hP' b (by simp)

/-- Every model packing into a transported `W₀` (with `W₀.sum ≤ u³v`) comes from the list. -/
theorem lift_candU2 {u v : α} (huv : u ≠ v) {W₀ : Multiset (Multiset (Fin 2))}
    (hW₀ : W₀.sum ≤ tb 0 1 3 1) {H : Multiset (Multiset α)} (h2c : ∀ D ∈ H, 2 ≤ D.card)
    (hp : Pack H (W₀.map (Multiset.map (g2 u v)))) :
    ∃ H₀ ∈ candU2.filter (fun H => Pack H W₀), H₀.map (Multiset.map (g2 u v)) = H := by
  have hs : H.sum ≤ tb u v 3 1 := by
    refine hp.sum_le.trans ?_
    rw [psum_map_map, ← tb_map]
    exact Multiset.map_le_map hW₀
  have hc4 : (tb u v 3 1).card = 4 := by simp [tb]
  have hcard : H.card ≤ 2 := by
    have := two_card_le_card_sum h2c
    have := Multiset.card_le_card hs
    omega
  have hblk : ∀ D ∈ H, 2 ≤ D.card ∧ D ≤ tb u v 3 1 :=
    fun D hD => ⟨h2c D hD, (Multiset.le_sum_of_mem hD).trans hs⟩
  obtain ⟨hm, hl⟩ := mem_candU2 huv hblk hcard
  refine ⟨_, Multiset.mem_filter.mpr ⟨hm, ?_⟩, hl⟩
  rw [← pack_map_iff (g2 u v) (h2 u) (h2_g2 huv), hl]
  exact hp

/-- **The product rule on one block** (paper 5, Lemma 5.3): `[0̂, x] ≅ [0̂, y]` when `x̄ = ⟨u²v⟩`
and `ȳ = ⟨u², uv⟩`. -/
theorem iic_iso_u2v {u v : α} (huv : u ≠ v) {s t : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition t) (hx : nonunit x.blocks = {{u, u, v}})
    (hy : nonunit y.blocks = {{u, u}, {u, v}}) : Nonempty (Set.Iic x ≃o Set.Iic y) := by
  obtain ⟨hfX, hfY, hfP⟩ := u2Finite
  have hg := g2_injective huv (u := u) (v := v)
  set Φ : Multiset (Multiset (Fin 2)) → Multiset (Multiset α) :=
    fun H₀ => H₀.map (Multiset.map (g2 u v)) with hΦ
  have hΦinj : Function.Injective Φ := Multiset.map_injective (Multiset.map_injective hg)
  have hX : ({{u, u, v}} : Multiset (Multiset α)) = Φ {{0, 0, 1}} := by simp [hΦ, g2]
  have hY : ({{u, u}, {u, v}} : Multiset (Multiset α)) = Φ {{0, 0}, {0, 1}} := by
    simp [hΦ, g2]
  let F : Multiset (Multiset α) → Multiset (Multiset α) :=
    fun N => if N = {{u, u, v}} then {{u, u}, {u, v}} else N
  let G : Multiset (Multiset α) → Multiset (Multiset α) :=
    fun N => if N = {{u, u}, {u, v}} then {{u, u, v}} else N
  have hFΦ : ∀ H₀, F (Φ H₀) = Φ (fU2 H₀) := by
    intro H₀
    simp only [F, fU2]
    rw [hX, hY]
    by_cases h : H₀ = {{0, 0, 1}}
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun h' => h (hΦinj h')), if_neg h]
  have hGΦ : ∀ H₀, G (Φ H₀) = Φ (gU2 H₀) := by
    intro H₀
    simp only [G, gU2]
    rw [hX, hY]
    by_cases h : H₀ = {{0, 0}, {0, 1}}
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun h' => h (hΦinj h')), if_neg h]
  have hpk : ∀ H₀ H₀' : Multiset (Multiset (Fin 2)), Pack (Φ H₀) (Φ H₀') ↔ Pack H₀ H₀' :=
    fun _ _ => pack_map_iff (g2 u v) (h2 u) (h2_g2 huv)
  have hcardΦ : ∀ H₀ : Multiset (Multiset (Fin 2)), (∀ D ∈ H₀, 2 ≤ D.card) →
      ∀ D ∈ Φ H₀, 2 ≤ D.card := by
    intro H₀ h D hD
    obtain ⟨D₀, hD₀, rfl⟩ := Multiset.mem_map.mp hD
    rw [Multiset.card_map]; exact h D₀ hD₀
  have hdomX : ∀ N, NM x N → ∃ H₀ ∈ cXU2, Φ H₀ = N := by
    rintro N ⟨h2c, hp⟩
    rw [hx, hX] at hp
    exact lift_candU2 huv (by decide) h2c hp
  have hdomY : ∀ N, NM y N → ∃ H₀ ∈ cYU2, Φ H₀ = N := by
    rintro N ⟨h2c, hp⟩
    rw [hy, hY] at hp
    exact lift_candU2 huv (by decide) h2c hp
  have hNMX : ∀ H₀ ∈ cXU2, NM x (Φ H₀) := by
    intro H₀ hH₀
    refine ⟨hcardΦ H₀ (hfX H₀ hH₀).2.2, ?_⟩
    rw [hx, hX, hpk]
    exact (Multiset.mem_filter.mp hH₀).2
  have hNMY : ∀ H₀ ∈ cYU2, NM y (Φ H₀) := by
    intro H₀ hH₀
    refine ⟨hcardΦ H₀ (hfY H₀ hH₀).2.2, ?_⟩
    rw [hy, hY, hpk]
    exact (Multiset.mem_filter.mp hH₀).2
  obtain ⟨Θ, -⟩ := iic_iso_of_nm x y F G
    (fun N hN => by
      obtain ⟨H₀, hH₀, rfl⟩ := hdomX N hN
      rw [hFΦ]; exact hNMY _ (hfX H₀ hH₀).1)
    (fun N hN => by
      obtain ⟨H₀, hH₀, rfl⟩ := hdomY N hN
      rw [hGΦ]; exact hNMX _ (hfY H₀ hH₀).1)
    (fun N hN => by
      obtain ⟨H₀, hH₀, rfl⟩ := hdomX N hN
      rw [hFΦ, hGΦ, (hfX H₀ hH₀).2.1])
    (fun N hN => by
      obtain ⟨H₀, hH₀, rfl⟩ := hdomY N hN
      rw [hGΦ, hFΦ, (hfY H₀ hH₀).2.1])
    (fun N N' hN hN' hp => by
      obtain ⟨H₀, hH₀, rfl⟩ := hdomX N hN
      obtain ⟨H₀', hH₀', rfl⟩ := hdomX N' hN'
      rw [hFΦ, hFΦ, hpk, ← hfP H₀ hH₀ H₀' hH₀', ← hpk]
      exact hp)
    (fun N N' hN hN' hp => by
      obtain ⟨H₀, hH₀, rfl⟩ := hdomY N hN
      obtain ⟨H₀', hH₀', rfl⟩ := hdomY N' hN'
      rw [hGΦ, hGΦ, hpk, hfP _ (hfY H₀ hH₀).1 _ (hfY H₀' hH₀').1, (hfY H₀ hH₀).2.1,
        (hfY H₀' hH₀').2.1, ← hpk]
      exact hp)
  exact ⟨Θ⟩

/-! ### (N2) Each step keeps the lower interval -/

theorem two_le_of_nonunit {s : Multiset α} (x : MultisetPartition s) :
    ∀ D ∈ nonunit x.blocks, 2 ≤ D.card := fun _ hD => (Multiset.mem_filter.mp hD).2

theorem ne_zero_of_two_le_all {Z : Multiset (Multiset α)} (h : ∀ D ∈ Z, 2 ≤ D.card) :
    ∀ D ∈ Z, D ≠ 0 := by
  intro D hD h0
  have := h D hD
  rw [h0] at this
  simp at this

theorem nonunit_ofBlocks {Z : Multiset (Multiset α)} (h : ∀ D ∈ Z, 2 ≤ D.card) :
    nonunit (ofBlocks Z (ne_zero_of_two_le_all h)).blocks = Z :=
  Multiset.filter_eq_self.mpr h

/-- **Renaming colours** by a map with a left inverse keeps the lower interval: if
`ȳ = x̄` renamed by `f`, then `[0̂, x] ≅ [0̂, y]` (Theorem I with `ψ = map f`). -/
theorem iic_iso_map {β : Type*} [DecidableEq β] (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a)
    {s : Multiset α} {t : Multiset β} (x : MultisetPartition s) (y : MultisetPartition t)
    (hy : nonunit y.blocks = (nonunit x.blocks).map (Multiset.map f)) :
    Nonempty (Set.Iic x ≃o Set.Iic y) := by
  have hf : Function.Injective f := Function.LeftInverse.injective hgf
  have hgf' : ∀ D : Multiset α, (D.map f).map g = D := fun D => by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id D]
    exact Multiset.map_congr rfl (fun a _ => hgf a)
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
    rwa [hgf'] at this
  have hψφ : ∀ E, InM y E → (E.map g).map f = E := by
    intro E hE
    obtain ⟨B, -, hEB⟩ := hyB E hE
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id E]
    apply Multiset.map_congr rfl
    intro b hb
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hEB hb)
    simp [hgf]
  obtain ⟨Θ, -⟩ := theoremI x y (Multiset.map f) (Multiset.map g) hψ hφ (fun D _ => hgf' D) hψφ
    (fun T _ G _ => by rw [psum_map_map, Multiset.map_le_map_iff hf]) hy.symm
  exact ⟨Θ⟩

/-- Rule R2 for `e = 0` without a second colour: rename the colours into `Option α` (the new
colour `none` serves as `v`), apply `ruleR2` there and rename back. -/
theorem r2_zero_iic_iso (u v : α) (k : ℕ) (hk : k = 3 ∨ k = 4) (R : Multiset (Multiset α))
    (hR : ∀ C ∈ R, C.count u ≤ 1) {s t : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition t) (hx : nonunit x.blocks = tb u v k 0 ::ₘ R)
    (hy : nonunit y.blocks = {u, u} ::ₘ tb u v (k - 1) 0 ::ₘ R) :
    Nonempty (Set.Iic x ≃o Set.Iic y) := by
  let f : α → Option α := some
  let g : Option α → α := fun o => o.getD u
  have hgf : ∀ a, g (f a) = a := fun _ => rfl
  let M : Multiset (Multiset α) → Multiset (Multiset (Option α)) :=
    fun Z => Z.map (Multiset.map f)
  have hO2 : ∀ Z : Multiset (Multiset α), (∀ D ∈ Z, 2 ≤ D.card) → ∀ D ∈ M Z, 2 ≤ D.card := by
    intro Z hZ D hD
    obtain ⟨D', hD', rfl⟩ := Multiset.mem_map.mp hD
    rw [Multiset.card_map]
    exact hZ D' hD'
  have hRO : ∀ C ∈ M R, C.count (some u) ≤ 1 := by
    intro C hC
    obtain ⟨C', hC', rfl⟩ := Multiset.mem_map.mp hC
    rw [Multiset.count_map_eq_count' _ _ (Option.some_injective α)]
    exact hR C' hC'
  have eX : M (tb u v k 0 ::ₘ R) = tb (some u) none k 0 ::ₘ M R := by
    simp [M, tb, f, Multiset.map_replicate]
  have eY : M ({u, u} ::ₘ tb u v (k - 1) 0 ::ₘ R) =
      {some u, some u} ::ₘ tb (some u) none (k - 1) 0 ::ₘ M R := by
    simp [M, tb, f, Multiset.map_replicate]
  have hX2 := hO2 _ (two_le_of_nonunit x)
  have hY2 := hO2 _ (two_le_of_nonunit y)
  obtain ⟨e1⟩ := iic_iso_map f g hgf x (ofBlocks _ (ne_zero_of_two_le_all hX2))
    (nonunit_ofBlocks hX2)
  obtain ⟨e3⟩ := iic_iso_map f g hgf y (ofBlocks _ (ne_zero_of_two_le_all hY2))
    (nonunit_ofBlocks hY2)
  obtain ⟨Θ, -⟩ := ruleR2 (ofBlocks _ (ne_zero_of_two_le_all hX2))
    (ofBlocks _ (ne_zero_of_two_le_all hY2)) (some u) none (Option.some_ne_none u) k 0 hk
    (Nat.zero_le _) (M R) hRO (by show M (nonunit x.blocks) = _; rw [hx, eX])
    (by show M (nonunit y.blocks) = _; rw [hy, eY])
  exact ⟨(e1.trans Θ).trans e3.symm⟩

/-- Iso of an order iso on the first factor of a product. -/
def prodIsoLeft {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (e : P ≃o Q) : P × R ≃o Q × R where
  toEquiv := e.toEquiv.prodCongr (Equiv.refl R)
  map_rel_iff' := by
    intro a b
    simp [Prod.le_def]

/-- **(N2)** One rewriting step does not change the lower interval: if `x̄ = Z`, `ȳ = Z'` and
`Z → Z'`, then `[0̂, x] ≅ [0̂, y]` (rule R2: `ruleR2`; product rule: `splitIso` and
`iic_iso_u2v`). -/
theorem nStep_iic_iso {Z Z' : Multiset (Multiset α)} (h : NStep Z Z') {s t : Multiset α}
    (x : MultisetPartition s) (y : MultisetPartition t) (hx : nonunit x.blocks = Z)
    (hy : nonunit y.blocks = Z') : Nonempty (Set.Iic x ≃o Set.Iic y) := by
  have h2 : ∀ D ∈ Z, 2 ≤ D.card := hx ▸ two_le_of_nonunit x
  have h2' : ∀ D ∈ Z', 2 ≤ D.card := hy ▸ two_le_of_nonunit y
  obtain ⟨e1, -⟩ := iic_iso_of_nonunit_eq x (ofBlocks Z (ne_zero_of_two_le_all h2))
    (hx.trans (nonunit_ofBlocks h2).symm)
  obtain ⟨e3, -⟩ := iic_iso_of_nonunit_eq y (ofBlocks Z' (ne_zero_of_two_le_all h2'))
    (hy.trans (nonunit_ofBlocks h2').symm)
  suffices hm : Nonempty (Set.Iic (ofBlocks Z (ne_zero_of_two_le_all h2)) ≃o
      Set.Iic (ofBlocks Z' (ne_zero_of_two_le_all h2'))) by
    obtain ⟨e2⟩ := hm
    exact ⟨(e1.trans e2).trans e3.symm⟩
  clear e1 e3 hx hy
  cases h with
  | r2 u v k e hk he huv R hR =>
    rcases huv with rfl | huv
    · exact r2_zero_iic_iso u v k hk R hR _ _ (nonunit_ofBlocks h2) (nonunit_ofBlocks h2')
    · obtain ⟨Θ, -⟩ := ruleR2 (ofBlocks _ (ne_zero_of_two_le_all h2))
        (ofBlocks _ (ne_zero_of_two_le_all h2')) u v huv k e hk he R hR rfl rfl
      exact ⟨Θ⟩
  | iso u v huv R hR =>
    have hA2 : ∀ D ∈ ({{u, u, v}} : Multiset (Multiset α)), 2 ≤ D.card := by simp
    have hB2 : ∀ D ∈ ({{u, u}, {u, v}} : Multiset (Multiset α)), 2 ≤ D.card := by simp
    have hR2 : ∀ D ∈ R, 2 ≤ D.card := fun D hD => h2 D (Multiset.mem_cons_of_mem hD)
    let xA := ofBlocks _ (ne_zero_of_two_le_all hA2)
    let yB := ofBlocks _ (ne_zero_of_two_le_all hB2)
    let xR := ofBlocks _ (ne_zero_of_two_le_all hR2)
    have hxy : (ofBlocks _ (ne_zero_of_two_le_all h2)).blocks = xA.blocks + xR.blocks := by
      show _ ::ₘ R = {_} + R
      rw [Multiset.singleton_add]
    have hyy : (ofBlocks _ (ne_zero_of_two_le_all h2')).blocks = yB.blocks + xR.blocks := by
      show ({u, u} : Multiset α) ::ₘ {u, v} ::ₘ R = ({{u, u}, {u, v}} : Multiset (Multiset α)) + R
      rw [show ({{u, u}, {u, v}} : Multiset (Multiset α)) = {u, u} ::ₘ {{u, v}} from rfl,
        Multiset.cons_add, Multiset.singleton_add]
    have hX : ∀ A ∈ xA.blocks, ∀ B ∈ xR.blocks, (A ∩ B).card ≤ 1 := by
      intro A hA B hB
      have hA' : A = {u, u, v} := Multiset.mem_singleton.mp hA
      subst hA'
      rw [Multiset.inter_comm]
      exact hR B hB
    have hY : ∀ A ∈ yB.blocks, ∀ B ∈ xR.blocks, (A ∩ B).card ≤ 1 := by
      intro A hA B hB
      have hle : A ≤ {u, u, v} := by
        have hA' : A = {u, u} ∨ A = {u, v} := by
          have hA'' : A ∈ ({{u, u}, {u, v}} : Multiset (Multiset α)) := hA
          simpa using hA''
        rcases hA' with rfl | rfl
        · exact uu_le_uuv u v
        · exact uv_le_uuv u v
      refine le_trans (Multiset.card_le_card ?_) (hR B hB)
      exact Multiset.le_inter Multiset.inter_le_right (Multiset.inter_le_left.trans hle)
    obtain ⟨eAB⟩ := iic_iso_u2v huv xA yB (nonunit_ofBlocks hA2) (nonunit_ofBlocks hB2)
    exact ⟨(splitIso _ xA xR hxy hX).symm.trans
      ((prodIsoLeft eAB).trans (splitIso _ yB xR hyy hY))⟩

/-- Rewriting sequences keep the lower interval. -/
theorem rtg_iic_iso {Z Z' : Multiset (Multiset α)} (h : Relation.ReflTransGen NStep Z Z')
    {s t : Multiset α} (x : MultisetPartition s) (y : MultisetPartition t)
    (hx : nonunit x.blocks = Z) (hy : nonunit y.blocks = Z') :
    Nonempty (Set.Iic x ≃o Set.Iic y) := by
  have hZ : ∀ D ∈ Z, 2 ≤ D.card := hx ▸ two_le_of_nonunit x
  induction h generalizing t with
  | refl =>
    obtain ⟨Θ, -⟩ := iic_iso_of_nonunit_eq x y (hx.trans hy.symm)
    exact ⟨Θ⟩
  | @tail b c hab hbc ih =>
    have hb := rtg_two_le hab hZ
    obtain ⟨e1⟩ := ih (ofBlocks b (ne_zero_of_two_le_all hb)) (nonunit_ofBlocks hb)
    obtain ⟨e2⟩ := nStep_iic_iso hbc _ y (nonunit_ofBlocks hb) hy
    exact ⟨e1.trans e2⟩

/-- **(N3) Existence of normal forms, interval form**: every lower interval `[0̂, x]` is
isomorphic to `[0̂, y]` for some `y` (in some `V_t`, same colours) with `ȳ` normal. -/
theorem exists_normal_iic_iso {s : Multiset α} (x : MultisetPartition s) :
    ∃ (t : Multiset α) (y : MultisetPartition t), IsNormal (nonunit y.blocks) ∧
      Nonempty (Set.Iic x ≃o Set.Iic y) := by
  obtain ⟨Z', hZ', hN⟩ := exists_normal (nonunit x.blocks)
  have h2 := rtg_two_le hZ' (two_le_of_nonunit x)
  refine ⟨_, ofBlocks Z' (ne_zero_of_two_le_all h2), ?_, ?_⟩
  · rw [nonunit_ofBlocks h2]; exact hN
  · exact rtg_iic_iso hZ' x _ rfl (nonunit_ofBlocks h2)

/-- **(N5, interval form)** `[0̂, x] ≅ [0̂, y]` whenever `ȳ = N(x̄)`. -/
theorem iic_iso_normalForm {s t : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition t) (hy : nonunit y.blocks = normalForm (nonunit x.blocks)) :
    Nonempty (Set.Iic x ≃o Set.Iic y) :=
  rtg_iic_iso (normalForm_spec _).1 x y rfl hy

end normalIntervals

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section paperNormal

variable {α : Type*} [DecidableEq α]

/-! ### The normal form as defined in the paper (simultaneous splitting), and `N = normalForm`

Definition 1.0′: (1) replace every member that rule R2 can split (in `Z`) by its two pieces, all
simultaneously; then (2) replace every isolated `u²v` (in the result of (1)) by `u², uv`. -/

/-- The R2 part of a step at `A` (first disjunct of `NAt`). -/
def NR2 (A a1 a2 : Multiset α) (R : Multiset (Multiset α)) : Prop :=
  ∃ (u v : α) (k e : ℕ), (k = 3 ∨ k = 4) ∧ e ≤ 1 ∧ (e = 0 ∨ u ≠ v) ∧ A = tb u v k e ∧ a1 = {u, u} ∧
    a2 = tb u v (k - 1) e ∧ ∀ C ∈ R, C.count u ≤ 1

/-- The product-rule part of a step at `A` (second disjunct of `NAt`). -/
def NIso (A a1 a2 : Multiset α) (R : Multiset (Multiset α)) : Prop :=
  ∃ u v : α, u ≠ v ∧ A = {u, u, v} ∧ a1 = {u, u} ∧ a2 = {u, v} ∧
    ∀ C ∈ R, (C ∩ {u, u, v}).card ≤ 1

theorem nAt_iff {A a1 a2 : Multiset α} {R : Multiset (Multiset α)} :
    NAt A a1 a2 R ↔ NR2 A a1 a2 R ∨ NIso A a1 a2 R := Iff.rfl

open Classical in
/-- The two pieces of a member under a kind `K` of step (`{T}` if `K` never applies to `T`). -/
noncomputable def piecesOf (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (T : Multiset α) : Multiset (Multiset α) :=
  if h : ∃ p : Multiset α × Multiset α, ∃ R, K T p.1 p.2 R then
    {(Classical.choose h).1, (Classical.choose h).2} else {T}

open Classical in
/-- One simultaneous phase: every member to which `K` applies (in the context of all other
members of `Z`) is replaced by its pieces. -/
noncomputable def phase (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  (Z.filter (fun T => ∃ a1 a2, K T a1 a2 (Z.erase T))).bind (piecesOf K) +
    Z.filter (fun T => ¬ ∃ a1 a2, K T a1 a2 (Z.erase T))

/-- **The normal form of the paper** (Definition 1.0′): R2 splits simultaneously, then the
product rule on the isolated `u²v` simultaneously. -/
noncomputable def paperN (Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  phase NIso (phase NR2 Z)

theorem nr2_det {T a1 a2 b1 b2 : Multiset α} {R R' : Multiset (Multiset α)}
    (h : NR2 T a1 a2 R) (h' : NR2 T b1 b2 R') : a1 = b1 ∧ a2 = b2 :=
  nAt_det (Or.inl h) (Or.inl h')

theorem niso_det {T a1 a2 b1 b2 : Multiset α} {R R' : Multiset (Multiset α)}
    (h : NIso T a1 a2 R) (h' : NIso T b1 b2 R') : a1 = b1 ∧ a2 = b2 :=
  nAt_det (Or.inr h) (Or.inr h')

theorem piecesOf_eq (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (hdet : ∀ {T a1 a2 b1 b2 : Multiset α} {R R' : Multiset (Multiset α)},
      K T a1 a2 R → K T b1 b2 R' → a1 = b1 ∧ a2 = b2)
    {T a1 a2 : Multiset α} {R : Multiset (Multiset α)} (h : K T a1 a2 R) :
    piecesOf K T = {a1, a2} := by
  classical
  have hex : ∃ p : Multiset α × Multiset α, ∃ R, K T p.1 p.2 R := ⟨(a1, a2), R, h⟩
  unfold piecesOf
  rw [dif_pos hex]
  obtain ⟨R', hR'⟩ := Classical.choose_spec hex
  obtain ⟨e1, e2⟩ := hdet hR' h
  rw [e1, e2]

/-- Splitting the members of `A` one at a time (each side condition taken in the whole
multiset) is a rewriting sequence. -/
theorem rtg_multi (p : Multiset α → Multiset (Multiset α)) :
    ∀ A B : Multiset (Multiset α),
      (∀ T ∈ A, ∃ a1 a2, NAt T a1 a2 ((A + B).erase T) ∧ p T = {a1, a2}) →
      Relation.ReflTransGen NStep (A + B) (A.bind p + B) := by
  intro A
  induction A using Multiset.induction_on with
  | empty =>
    intro B _
    rw [zero_add, Multiset.zero_bind, zero_add]
  | cons T A ih =>
    intro B hA
    obtain ⟨a1, a2, hT, hp⟩ := hA T (Multiset.mem_cons_self _ _)
    have e0 : T ::ₘ A + B = T ::ₘ (A + B) := Multiset.cons_add _ _ _
    have hT' : NAt T a1 a2 (A + B) := by rwa [e0, Multiset.erase_cons_head] at hT
    have step : NStep (T ::ₘ (A + B)) (a1 ::ₘ a2 ::ₘ (A + B)) :=
      nStep_iff_at.mpr ⟨T, a1, a2, A + B, rfl, rfl, hT'⟩
    have e1 : a1 ::ₘ a2 ::ₘ (A + B) = A + (a1 ::ₘ a2 ::ₘ B) := by
      simp only [← Multiset.singleton_add]; abel
    have e2 : (T ::ₘ A).bind p + B = A.bind p + (a1 ::ₘ a2 ::ₘ B) := by
      rw [Multiset.cons_bind, hp, Multiset.insert_eq_cons]
      simp only [← Multiset.singleton_add]; abel
    rw [e0, e2]
    refine Relation.ReflTransGen.head step ?_
    rw [e1]
    apply ih
    intro T' hT'A
    obtain ⟨b1, b2, hb, hpb⟩ := hA T' (Multiset.mem_cons_of_mem hT'A)
    refine ⟨b1, b2, nAt_mono hb ?_, hpb⟩
    have hTmem : T ∈ (T ::ₘ A + B).erase T' := by
      by_cases hTT : T = T'
      · subst hTT
        rw [e0, Multiset.erase_cons_head]
        exact Multiset.mem_add.mpr (Or.inl hT'A)
      · rw [Multiset.mem_erase_of_ne hTT]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
    have hsub : (A + B).erase T' ≤ (T ::ₘ A + B).erase T' :=
      Multiset.erase_le_erase T' (by rw [e0]; exact Multiset.le_cons_self _ _)
    intro C hC
    rw [Multiset.erase_add_left_pos _ hT'A] at hC
    rcases Multiset.mem_add.mp hC with hC | hC
    · refine ⟨C, Multiset.mem_of_le hsub ?_, le_rfl⟩
      rw [Multiset.erase_add_left_pos _ hT'A]
      exact Multiset.mem_add.mpr (Or.inl hC)
    · simp only [Multiset.mem_cons] at hC
      rcases hC with rfl | rfl | hC
      · exact ⟨T, hTmem, (nAt_le hT').1⟩
      · exact ⟨T, hTmem, (nAt_le hT').2⟩
      · refine ⟨C, Multiset.mem_of_le hsub ?_, le_rfl⟩
        rw [Multiset.erase_add_left_pos _ hT'A]
        exact Multiset.mem_add.mpr (Or.inr hC)

theorem phase_rtg (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (hK : ∀ {A a1 a2 : Multiset α} {R : Multiset (Multiset α)}, K A a1 a2 R → NAt A a1 a2 R)
    (hdet : ∀ {T a1 a2 b1 b2 : Multiset α} {R R' : Multiset (Multiset α)},
      K T a1 a2 R → K T b1 b2 R' → a1 = b1 ∧ a2 = b2)
    (Z : Multiset (Multiset α)) : Relation.ReflTransGen NStep Z (phase K Z) := by
  classical
  unfold phase
  have h := rtg_multi (piecesOf K) (Z.filter (fun T => ∃ a1 a2, K T a1 a2 (Z.erase T)))
    (Z.filter (fun T => ¬ ∃ a1 a2, K T a1 a2 (Z.erase T))) (by
      intro T hT
      obtain ⟨-, a1, a2, hK'⟩ := Multiset.mem_filter.mp hT
      refine ⟨a1, a2, ?_, piecesOf_eq K hdet hK'⟩
      rw [Multiset.filter_add_not]
      exact hK hK')
  rwa [Multiset.filter_add_not] at h

theorem mem_phase (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (Z : Multiset (Multiset α)) {D : Multiset α} (hD : D ∈ phase K Z) :
    (∃ C ∈ Z, (∃ a1 a2, K C a1 a2 (Z.erase C)) ∧ D ∈ piecesOf K C) ∨
      (D ∈ Z ∧ ¬ ∃ a1 a2, K D a1 a2 (Z.erase D)) := by
  classical
  unfold phase at hD
  rcases Multiset.mem_add.mp hD with h | h
  · obtain ⟨C, hC, hDC⟩ := Multiset.mem_bind.mp h
    exact Or.inl ⟨C, (Multiset.mem_filter.mp hC).1, (Multiset.mem_filter.mp hC).2, hDC⟩
  · exact Or.inr (Multiset.mem_filter.mp h)

theorem piece_mem_phase (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (Z : Multiset (Multiset α)) {C D : Multiset α} (hC : C ∈ Z)
    (hS : ∃ a1 a2, K C a1 a2 (Z.erase C)) (hD : D ∈ piecesOf K C) : D ∈ phase K Z := by
  classical
  unfold phase
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_bind.mpr
    ⟨C, Multiset.mem_filter.mpr ⟨hC, hS⟩, hD⟩))

/-- A witness `C` of a non-applicable member `T'` survives the phase, itself or by its pieces. -/
theorem phase_transfer (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (Z : Multiset (Multiset α)) {T' C : Multiset α} (hT' : T' ∈ Z)
    (hnS : ¬ ∃ a1 a2, K T' a1 a2 (Z.erase T')) (hC : C ∈ Z.erase T') :
    C ∈ (phase K Z).erase T' ∨
      ((∃ a1 a2, K C a1 a2 (Z.erase C)) ∧ ∀ D ∈ piecesOf K C, D ∈ (phase K Z).erase T') := by
  classical
  have hT'f : T' ∈ Z.filter (fun T => ¬ ∃ a1 a2, K T a1 a2 (Z.erase T)) :=
    Multiset.mem_filter.mpr ⟨hT', hnS⟩
  unfold phase
  rw [Multiset.erase_add_right_pos _ hT'f]
  by_cases hS : ∃ a1 a2, K C a1 a2 (Z.erase C)
  · refine Or.inr ⟨hS, fun D hD => Multiset.mem_add.mpr (Or.inl (Multiset.mem_bind.mpr
      ⟨C, Multiset.mem_filter.mpr ⟨Multiset.mem_of_mem_erase hC, hS⟩, hD⟩))⟩
  · refine Or.inl (Multiset.mem_add.mpr (Or.inr ?_))
    by_cases hCT : C = T'
    · subst hCT
      rw [← Multiset.count_pos] at hC ⊢
      rw [Multiset.count_erase_self] at hC ⊢
      rw [Multiset.count_filter, if_pos hS]
      exact hC
    · rw [Multiset.mem_erase_of_ne hCT] at hC ⊢
      exact Multiset.mem_filter.mpr ⟨hC, hS⟩

theorem card_tb_ge {u v : α} {k e : ℕ} (hk : k = 3 ∨ k = 4) : 3 ≤ (tb u v k e).card := by
  simp only [tb, Multiset.card_add, Multiset.card_replicate]; omega

theorem count_uu (u : α) : ({u, u} : Multiset α).count u = 2 := by simp

theorem piece1_mem (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (hdet : ∀ {T a1 a2 b1 b2 : Multiset α} {R R' : Multiset (Multiset α)},
      K T a1 a2 R → K T b1 b2 R' → a1 = b1 ∧ a2 = b2)
    {Z : Multiset (Multiset α)} {C a1 a2 : Multiset α} (hC : C ∈ Z)
    (h : K C a1 a2 (Z.erase C)) : a1 ∈ phase K Z :=
  piece_mem_phase K Z hC ⟨a1, a2, h⟩ (by rw [piecesOf_eq K hdet h]; simp)

theorem mem_erase_swap {s : Multiset (Multiset α)} {C T : Multiset α} (hC : C ∈ s.erase T)
    (hT : T ∈ s) : T ∈ s.erase C := by
  by_cases h : T = C
  · subst h; exact hC
  · exact (Multiset.mem_erase_of_ne h).mpr hT

theorem ne_tb_of_card_two {u v : α} {k e : ℕ} (hk : k = 3 ∨ k = 4) {D : Multiset α}
    (hD : D.card = 2) : D ≠ tb u v k e := by
  intro h
  have := card_tb_ge (u := u) (v := v) (e := e) hk
  rw [← h] at this
  omega

/-- After the simultaneous R2 phase, rule R2 applies nowhere. -/
theorem phase_r2_no_r2 (Z : Multiset (Multiset α)) :
    ∀ T ∈ phase NR2 Z, ∀ b1 b2, ¬ NR2 T b1 b2 ((phase NR2 Z).erase T) := by
  intro T hT b1 b2 hb
  obtain ⟨u, v, k, e, hk, he, huv, rfl, rfl, rfl, hR⟩ := hb
  have key : ({u, u} : Multiset α) ∈ phase NR2 Z → False := by
    intro hm
    have := hR _ ((Multiset.mem_erase_of_ne (ne_tb_of_card_two hk (by simp))).mpr hm)
    rw [count_uu] at this
    omega
  rcases mem_phase NR2 Z hT with ⟨C, hCZ, ⟨a1, a2, hC⟩, hD⟩ | ⟨hTZ, hnS⟩
  · have hm1 := piece1_mem NR2 nr2_det hCZ hC
    rw [piecesOf_eq NR2 nr2_det hC] at hD
    obtain ⟨w, v', k', e', hk', he', hwv', rfl, rfl, rfl, -⟩ := hC
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
    rcases hD with h | h
    · exact ne_tb_of_card_two hk (by simp) h.symm
    · have hu : u = w := by
        by_contra hne
        have h1 := congrArg (Multiset.count u) h
        rw [count_tb' huv] at h1
        have := count_tb_ne (u := w) (v := v') (w := u) hne (k' - 1) e'
        rcases hk with rfl | rfl <;> omega
      subst hu
      exact key hm1
  · by_cases hall : ∀ C ∈ Z.erase (tb u v k e), C.count u ≤ 1
    · exact hnS ⟨_, _, u, v, k, e, hk, he, huv, rfl, rfl, rfl, hall⟩
    · push Not at hall
      obtain ⟨C, hC, hC2⟩ := hall
      rcases phase_transfer NR2 Z hTZ hnS hC with hC' | ⟨⟨a1, a2, hS⟩, hP⟩
      · have := hR C hC'
        omega
      · have hm1 := hP a1 (by rw [piecesOf_eq NR2 nr2_det hS]; simp)
        obtain ⟨w, v', k', e', hk', he', hwv', rfl, rfl, rfl, -⟩ := hS
        have hu : u = w := by
          by_contra hne
          have := count_tb_ne (u := w) (v := v') (w := u) hne k' e'
          omega
        subst hu
        have := hR _ hm1
        rw [count_uu] at this
        omega

/-- If R2 applies nowhere in `Z1`, then after the simultaneous product-rule phase R2 still
applies nowhere. -/
theorem phase_iso_no_r2 (Z1 : Multiset (Multiset α))
    (H1 : ∀ T ∈ Z1, ∀ b1 b2, ¬ NR2 T b1 b2 (Z1.erase T)) :
    ∀ T ∈ phase NIso Z1, ∀ b1 b2, ¬ NR2 T b1 b2 ((phase NIso Z1).erase T) := by
  intro T hT b1 b2 hb
  obtain ⟨u, v, k, e, hk, he, huv, rfl, rfl, rfl, hR⟩ := hb
  rcases mem_phase NIso Z1 hT with ⟨C, hCZ, ⟨a1, a2, hC⟩, hD⟩ | ⟨hTZ, hnS⟩
  · rw [piecesOf_eq NIso niso_det hC] at hD
    obtain ⟨w, v', hwv, rfl, rfl, rfl, -⟩ := hC
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
    rcases hD with h | h
    · exact ne_tb_of_card_two hk (by simp) h.symm
    · exact ne_tb_of_card_two hk (by simp) h.symm
  · by_cases hall : ∀ C ∈ Z1.erase (tb u v k e), C.count u ≤ 1
    · exact H1 _ hTZ _ _ ⟨u, v, k, e, hk, he, huv, rfl, rfl, rfl, hall⟩
    · push Not at hall
      obtain ⟨C, hC, hC2⟩ := hall
      rcases phase_transfer NIso Z1 hTZ hnS hC with hC' | ⟨⟨a1, a2, hS⟩, hP⟩
      · have := hR C hC'
        omega
      · have hm1 := hP a1 (by rw [piecesOf_eq NIso niso_det hS]; simp)
        obtain ⟨w, v', hwv, rfl, rfl, rfl, -⟩ := hS
        have hu : u = w := by
          by_contra hne
          have := count_uuv_ne (u := w) (v := v') (w := u) hne
          omega
        subst hu
        have := hR _ hm1
        rw [count_uu] at this
        omega

/-- After the simultaneous product-rule phase, no isolated `u²v` remains. -/
theorem phase_iso_no_iso (Z1 : Multiset (Multiset α)) :
    ∀ T ∈ phase NIso Z1, ∀ b1 b2, ¬ NIso T b1 b2 ((phase NIso Z1).erase T) := by
  intro T hT b1 b2 hb
  obtain ⟨u, v, huv, rfl, rfl, rfl, hR⟩ := hb
  rcases mem_phase NIso Z1 hT with ⟨C, hCZ, ⟨a1, a2, hC⟩, hD⟩ | ⟨hTZ, hnS⟩
  · rw [piecesOf_eq NIso niso_det hC] at hD
    obtain ⟨w, v', hwv, rfl, rfl, rfl, -⟩ := hC
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
    rcases hD with h | h
    · have := congrArg Multiset.card h; simp at this
    · have := congrArg Multiset.card h; simp at this
  · by_cases hall : ∀ C ∈ Z1.erase {u, u, v}, (C ∩ {u, u, v}).card ≤ 1
    · exact hnS ⟨_, _, u, v, huv, rfl, rfl, rfl, hall⟩
    · push Not at hall
      obtain ⟨C, hC, hC2⟩ := hall
      rcases phase_transfer NIso Z1 hTZ hnS hC with hC' | ⟨⟨a1, a2, hS⟩, -⟩
      · have := hR C hC'
        omega
      · obtain ⟨w, v', hwv, hCeq, -, -, hiso⟩ := hS
        have := hiso _ (mem_erase_swap hC hTZ)
        rw [← hCeq, Multiset.inter_comm] at this
        omega

/-- The paper's `N(Z)` is reached from `Z` by rewriting. -/
theorem paperN_rtg (Z : Multiset (Multiset α)) : Relation.ReflTransGen NStep Z (paperN Z) :=
  (phase_rtg NR2 Or.inl nr2_det Z).trans (phase_rtg NIso Or.inr niso_det _)

/-- The paper's `N(Z)` is normal. -/
theorem isNormal_paperN (Z : Multiset (Multiset α)) : IsNormal (paperN Z) := by
  rw [isNormal_iff_no_step]
  intro Z' h
  rw [nStep_iff_at] at h
  obtain ⟨A, a1, a2, R, hZ, -, hA⟩ := h
  have hAm : A ∈ paperN Z := by rw [hZ]; exact Multiset.mem_cons_self _ _
  have hR : R = (paperN Z).erase A := by rw [hZ, Multiset.erase_cons_head]
  rw [hR] at hA
  rcases hA with h | h
  · exact phase_iso_no_r2 _ (phase_r2_no_r2 Z) A hAm _ _ h
  · exact phase_iso_no_iso _ A hAm _ _ h

/-- **The paper's simultaneous definition agrees with `normalForm`.** Hence (by the results above)
the paper's `N` is well defined, idempotent, `IsNormal Z ↔ N Z = Z`, `N` is constant along
rewriting, and `[0̂, x] ≅ [0̂, y]` when `ȳ = N(x̄)`. -/
theorem normalForm_eq_paperN (Z : Multiset (Multiset α)) : normalForm Z = paperN Z :=
  normalForm_eq (paperN_rtg Z) (isNormal_paperN Z)

theorem paperN_idem (Z : Multiset (Multiset α)) : paperN (paperN Z) = paperN Z := by
  rw [← normalForm_eq_paperN, ← normalForm_eq_paperN, normalForm_idem]

/-- **Proposition 5.5, interval part, for the paper's `N`**: `[0̂, x] ≅ [0̂, y]` whenever
`ȳ = N(x̄)`. -/
theorem iic_iso_paperN {s t : Multiset α} (x : MultisetPartition s) (y : MultisetPartition t)
    (hy : nonunit y.blocks = paperN (nonunit x.blocks)) : Nonempty (Set.Iic x ≃o Set.Iic y) :=
  rtg_iic_iso (paperN_rtg _) x y rfl hy

end paperNormal

end OMA.S_oeis_a369713

/-! ### Axioms of the main results of this file -/

#print axioms OMA.S_oeis_a369713.ruleR2
#print axioms OMA.S_oeis_a369713.isNormal_iff_no_step
#print axioms OMA.S_oeis_a369713.nStep_measure
#print axioms OMA.S_oeis_a369713.exists_normal
#print axioms OMA.S_oeis_a369713.nStep_diamond
#print axioms OMA.S_oeis_a369713.nStep_confluent
#print axioms OMA.S_oeis_a369713.normal_unique
#print axioms OMA.S_oeis_a369713.normalForm_eq
#print axioms OMA.S_oeis_a369713.normalForm_idem
#print axioms OMA.S_oeis_a369713.isNormal_iff_normalForm_eq
#print axioms OMA.S_oeis_a369713.normalForm_step
#print axioms OMA.S_oeis_a369713.u2Finite
#print axioms OMA.S_oeis_a369713.iic_iso_u2v
#print axioms OMA.S_oeis_a369713.nStep_iic_iso
#print axioms OMA.S_oeis_a369713.rtg_iic_iso
#print axioms OMA.S_oeis_a369713.exists_normal_iic_iso
#print axioms OMA.S_oeis_a369713.iic_iso_normalForm
#print axioms OMA.S_oeis_a369713.paperN_rtg
#print axioms OMA.S_oeis_a369713.isNormal_paperN
#print axioms OMA.S_oeis_a369713.normalForm_eq_paperN
#print axioms OMA.S_oeis_a369713.paperN_idem
#print axioms OMA.S_oeis_a369713.iic_iso_paperN
#print axioms OMA.S_oeis_a369713.not_isNormal_cube
#print axioms OMA.S_oeis_a369713.not_isNormal_quartic
#print axioms OMA.S_oeis_a369713.iic_iso_map
#print axioms OMA.S_oeis_a369713.r2_zero_iic_iso
