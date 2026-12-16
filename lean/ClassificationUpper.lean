import ClassificationTheorem

/-!
# Corollary 2.5 and Proposition 2.6(ii) of paper 5

**Paper, Corollary 2.5.** If `x` and `y` have free block multisets, `[x, 1̂] ≅ [y, 1̂]` if and only
if `μ(x) = μ(y)` or `{μ(x), μ(y)} = {(2), (1,1)}`. If `W(x)` is free and `W(y)` is not but
`μ(x) = μ(y)`, the upper intervals are not isomorphic.

**Here.** `μ(x)` is `shape x.blocks` (the multiplicities of the distinct blocks, as a multiset).
* `cor25`: the equivalence, for `x ∈ V_s`, `y ∈ V_{s'}` with `s ≠ 0`, `s' ≠ 0` (in the paper
  `s` is a monomial, hence nonzero; for `s = 0` the statement fails: `[x, 1̂]` and `[y, 1̂]` are both
  one point for `x ∈ V_∅` and `y = 0̂ ∈ V_{(1)}`, while `μ(x) = ()` and `μ(y) = (1)`);
* `cor25_not_iso`: the second sentence (no hypothesis `s ≠ 0` needed).

**Paper, Proposition 2.6(ii).** The interval `[1|1|1|2, 5]` of `V_(5)` has six elements and is
isomorphic to no lower interval of any `V_t`. **Here**: `icc5_card`, `icc5_not_iso_lower_interval`
(for any colour type and any multiset `t`). The paper's proof is a finite comparison with the 44
lower intervals of rank 3; the proof here is structural instead: in `[1|1|1|2, 5]` the two elements
of rank 2 have the same lower covers (the two atoms) and are the only elements of rank 2; in a lower
interval, two such twins are `⟨u²v⟩, ⟨u², uv⟩` (`twins_classify`; `⟨u³⟩, ⟨u², u²⟩` has one atom
below, `⟨u⁴⟩` has rank 3), and every `z` of rank 3 covering both has a third element of rank 2
below it (`⟨u³⟩`, `⟨u², u²⟩` or `⟨uv, uv⟩`), see `no_twin_config`.
Ingredients: `upper_interval_tfae`/`upIso` (`[x, 1̂] ≅ V_W` for free `W`), shape recovery
`shape_eq_of_iso` for `|W| ≥ 3`, `exists_rename_of_shape` (equal shapes give a renaming of the
distinct blocks), and the cases `|W| ≤ 2` by hand (`V_W` has one element for `|W| = 1` and two
for `|W| = 2`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section cor25

variable {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]

/-- Removing all copies of `a` removes the multiplicity of `a` from the shape. -/
theorem shape_filter_ne {A : Multiset γ} {a : γ} (ha : a ∈ A) :
    shape (A.filter (· ≠ a)) = (shape A).erase (A.count a) := by
  rw [shape_eq_cons ha, Multiset.erase_cons_head]
  unfold shape
  have hd : (A.filter (· ≠ a)).dedup = A.dedup.erase a := by
    apply (Multiset.nodup_dedup _).ext ((Multiset.nodup_dedup A).erase a) |>.mpr
    intro c
    rw [Multiset.mem_dedup, Multiset.mem_filter, (Multiset.nodup_dedup A).mem_erase_iff,
      Multiset.mem_dedup]
    exact And.comm
  rw [hd]
  apply Multiset.map_congr rfl
  intro b hb
  have hne : b ≠ a := ((Multiset.nodup_dedup A).mem_erase_iff.mp hb).1
  exact Multiset.count_filter_of_pos hne

/-- Equal shapes: the second multiset is the first one renamed by a map injective on it. -/
theorem exists_rename_of_shape [Nonempty δ] :
    ∀ (n : ℕ) (A : Multiset γ) (B : Multiset δ), A.card = n → shape A = shape B →
      ∃ f : γ → δ, Set.InjOn f {a | a ∈ A} ∧ A.map f = B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hsh
  rcases Multiset.empty_or_exists_mem A with rfl | ⟨a, ha⟩
  · refine ⟨fun _ => Classical.arbitrary δ, fun _ h => absurd h (Multiset.notMem_zero _), ?_⟩
    have h0 : shape B = 0 := by rw [← hsh]; rfl
    have : B.card = 0 := by rw [← card_eq_sum_shape, h0]; rfl
    simp [Multiset.card_eq_zero.mp this]
  · have hc : A.count a ∈ shape B := by
      rw [← hsh, shape_eq_cons ha]; exact Multiset.mem_cons_self _ _
    obtain ⟨b, hbB, hbc⟩ := Multiset.mem_map.mp hc
    have hb : b ∈ B := Multiset.mem_dedup.mp hbB
    have hsh' : shape (A.filter (· ≠ a)) = shape (B.filter (· ≠ b)) := by
      rw [shape_filter_ne ha, shape_filter_ne hb, hsh, hbc]
    have hlt : (A.filter (· ≠ a)).card < n := by
      rw [← hn]
      have h1 : (A.filter (· = a)).card + (A.filter (· ≠ a)).card = A.card := by
        rw [← Multiset.card_add]; exact congrArg Multiset.card (Multiset.filter_add_not (· = a) A)
      have h2 : 0 < (A.filter (· = a)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨a, Multiset.mem_filter.mpr ⟨ha, rfl⟩⟩
      omega
    obtain ⟨f', hf', hmap'⟩ := ih _ hlt _ _ rfl hsh'
    refine ⟨fun c => if c = a then b else f' c, ?_, ?_⟩
    · have hfb : ∀ c ∈ A, c ≠ a → f' c ≠ b := by
        intro c hc hca hcb
        have : f' c ∈ B.filter (· ≠ b) := by
          rw [← hmap']; exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hc, hca⟩)
        exact (Multiset.mem_filter.mp this).2 hcb
      intro c hc c' hc' h
      simp only at h
      by_cases h1 : c = a <;> by_cases h2 : c' = a
      · rw [h1, h2]
      · rw [if_pos h1, if_neg h2] at h; exact absurd h.symm (hfb c' hc' h2)
      · rw [if_neg h1, if_pos h2] at h; exact absurd h (hfb c hc h1)
      · rw [if_neg h1, if_neg h2] at h
        exact hf' (Multiset.mem_filter.mpr ⟨hc, h1⟩) (Multiset.mem_filter.mpr ⟨hc', h2⟩) h
    · conv_lhs => rw [← Multiset.filter_add_not (· = a) A]
      conv_rhs => rw [← Multiset.filter_add_not (· = b) B]
      rw [Multiset.map_add, Multiset.filter_eq', Multiset.filter_eq', Multiset.map_replicate, if_pos rfl,
        hbc]
      congr 1
      rw [← hmap']
      apply Multiset.map_congr rfl
      intro c hc
      rw [if_neg (Multiset.mem_filter.mp hc).2]

theorem shape_card_one {W : Multiset γ} (h : W.card = 1) : shape W = {1} := by
  obtain ⟨B, rfl⟩ := Multiset.card_eq_one.mp h
  simp [shape]

theorem shape_card_two {W : Multiset γ} (h : W.card = 2) : shape W = {2} ∨ shape W = {1, 1} := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h
  by_cases hab : a = b
  · subst hab; left; simp [shape]
  · right
    simp [shape, hab, Ne.symm hab]

omit [DecidableEq γ] in
/-- `V_W` is a single point when `|W| = 1`. -/
theorem part_eq_of_card_one {W : Multiset γ} (h : W.card = 1) (P Q : MultisetPartition W) :
    P = Q := by
  have key : ∀ R : MultisetPartition W, R = botP W := by
    intro R
    apply eq_botP_of_card
    have h1 := card_blocks_le R
    have h0 : R.blocks.card ≠ 0 := by
      intro h0
      have hs := R.sum_blocks
      rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs
      rw [← hs] at h; simp at h
    omega
  rw [key P, key Q]

/-- The top element `1̂ = {W}` of `V_W`. -/
def topP (W : Multiset γ) (hW : W ≠ 0) : MultisetPartition W :=
  ⟨{W}, by simp, by simpa using hW⟩

omit [DecidableEq γ] in
/-- `V_W` has exactly the two elements `0̂ < 1̂` when `|W| = 2`. -/
theorem part_cases_two {W : Multiset γ} (h : W.card = 2) (hW : W ≠ 0) (P : MultisetPartition W) :
    P = botP W ∨ P = topP W hW := by
  have h1 := card_blocks_le P
  have h0 : P.blocks.card ≠ 0 := by
    intro h0
    have hs := P.sum_blocks
    rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs
    exact hW hs.symm
  rcases (show P.blocks.card = 1 ∨ P.blocks.card = 2 by omega) with h1 | h2
  · right
    obtain ⟨B, hB⟩ := Multiset.card_eq_one.mp h1
    apply MultisetPartition.ext
    have hs := P.sum_blocks
    rw [hB, Multiset.sum_singleton] at hs
    rw [hB, hs]; rfl
  · left; exact eq_botP_of_card P (by omega)

omit [DecidableEq γ] in
theorem botP_ne_topP {W : Multiset γ} (h : W.card = 2) (hW : W ≠ 0) : botP W ≠ topP W hW := by
  intro he
  have := congrArg (fun P : MultisetPartition W => P.blocks.card) he
  simp only [topP, Multiset.card_singleton] at this
  have hb : (botP W).blocks.card = W.card := Multiset.card_map _ _
  omega

omit [DecidableEq γ] [DecidableEq δ] in
/-- Two two-element multisets have isomorphic partition posets (both are chains `0̂ < 1̂`). -/
theorem iso_of_card_two {A : Multiset γ} {B : Multiset δ} (hA : A.card = 2) (hB : B.card = 2) :
    Nonempty (MultisetPartition A ≃o MultisetPartition B) := by
  classical
  have hA0 : A ≠ 0 := fun h => by simp [h] at hA
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  let f : MultisetPartition A → MultisetPartition B := fun P =>
    if P = botP A then botP B else topP B hB0
  let g : MultisetPartition B → MultisetPartition A := fun Q =>
    if Q = botP B then botP A else topP A hA0
  have hAn := botP_ne_topP hA hA0
  have hBn := botP_ne_topP hB hB0
  have hfg : ∀ Q, f (g Q) = Q := by
    intro Q
    rcases part_cases_two hB hB0 Q with rfl | rfl
    · simp [f, g]
    · simp [f, g, hBn.symm, hAn.symm]
  have hgf : ∀ P, g (f P) = P := by
    intro P
    rcases part_cases_two hA hA0 P with rfl | rfl
    · simp [f, g]
    · simp [f, g, hBn.symm, hAn.symm]
  have hle : ∀ {W : Multiset γ} (hW : W ≠ 0) (P : MultisetPartition W), P ≤ topP W hW := by
    intro W hW P
    show PRefines P.blocks {W}
    exact ⟨{P.blocks}, by simp, by simp [P.sum_blocks]⟩
  have hle' : ∀ {W : Multiset δ} (hW : W ≠ 0) (P : MultisetPartition W), P ≤ topP W hW := by
    intro W hW P
    show PRefines P.blocks {W}
    exact ⟨{P.blocks}, by simp, by simp [P.sum_blocks]⟩
  refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_⟩⟩
  intro P P'
  show f P ≤ f P' ↔ P ≤ P'
  rcases part_cases_two hA hA0 P with rfl | rfl <;>
    rcases part_cases_two hA hA0 P' with rfl | rfl
  · simp
  · simp only [f, if_pos rfl, if_neg hAn.symm]; exact ⟨fun _ => botP_le _, fun _ => botP_le _⟩
  · simp only [f, if_pos rfl, if_neg hAn.symm]
    refine ⟨fun h => absurd (le_antisymm h (botP_le _)) hBn.symm,
      fun h => absurd (le_antisymm h (botP_le _)) hAn.symm⟩
  · simp

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}

/-- **Corollary 2.5** (paper 5). For `x ∈ V_s`, `y ∈ V_{s'}` (`s, s'` nonzero) with free block
multisets, `[x, 1̂] ≅ [y, 1̂]` iff `μ(x) = μ(y)` or `{μ(x), μ(y)} = {(2), (1,1)}`. -/
theorem cor25 (x : MultisetPartition s) (y : MultisetPartition s') (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hx : Free x.blocks) (hy : Free y.blocks) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      shape x.blocks = shape y.blocks ∨
        (shape x.blocks = {2} ∧ shape y.blocks = {1, 1}) ∨
        (shape x.blocks = {1, 1} ∧ shape y.blocks = {2}) := by
  have hX0 : x.blocks.card ≠ 0 := by
    intro h; apply hs; rw [← x.sum_blocks, Multiset.card_eq_zero.mp h, Multiset.sum_zero]
  have hY0 : y.blocks.card ≠ 0 := by
    intro h; apply hs'; rw [← y.sum_blocks, Multiset.card_eq_zero.mp h, Multiset.sum_zero]
  -- `[x, 1̂] ≅ [y, 1̂]` iff `V_{W(x)} ≅ V_{W(y)}`
  have hiff : Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      Nonempty (MultisetPartition x.blocks ≃o MultisetPartition y.blocks) :=
    ⟨fun ⟨e⟩ => ⟨((upIso x hx).trans e).trans (upIso y hy).symm⟩,
      fun ⟨e⟩ => ⟨((upIso x hx).symm.trans e).trans (upIso y hy)⟩⟩
  rw [hiff]
  constructor
  · rintro ⟨e⟩
    by_cases h3 : 3 ≤ x.blocks.card
    · exact Or.inl (shape_eq_of_iso _ _ h3 e)
    by_cases h3' : 3 ≤ y.blocks.card
    · exact Or.inl (shape_eq_of_iso _ _ h3' e.symm).symm
    have hc : ∀ {W : Multiset (Multiset α)} {W' : Multiset (Multiset β)}, W.card = 1 →
        W'.card = 2 → (MultisetPartition W ≃o MultisetPartition W') → False := by
      intro W W' h1 h2 e
      have hW' : W' ≠ 0 := fun h => by simp [h] at h2
      apply botP_ne_topP h2 hW'
      exact e.symm.injective (part_eq_of_card_one h1 _ _)
    have hc' : ∀ {W : Multiset (Multiset β)} {W' : Multiset (Multiset α)}, W.card = 1 →
        W'.card = 2 → (MultisetPartition W ≃o MultisetPartition W') → False := by
      intro W W' h1 h2 e
      have hW' : W' ≠ 0 := fun h => by simp [h] at h2
      apply botP_ne_topP h2 hW'
      exact e.symm.injective (part_eq_of_card_one h1 _ _)
    rcases (show x.blocks.card = 1 ∨ x.blocks.card = 2 by omega) with h1 | h2 <;>
      rcases (show y.blocks.card = 1 ∨ y.blocks.card = 2 by omega) with h1' | h2'
    · exact Or.inl ((shape_card_one h1).trans (shape_card_one h1').symm)
    · exact (hc h1 h2' e).elim
    · exact (hc' h1' h2 e.symm).elim
    · rcases shape_card_two h2 with ha | ha <;> rcases shape_card_two h2' with hb | hb
      · exact Or.inl (ha.trans hb.symm)
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inr ⟨ha, hb⟩)
      · exact Or.inl (ha.trans hb.symm)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨f, hf, hmap⟩ := exists_rename_of_shape _ x.blocks y.blocks rfl h
      obtain ⟨g⟩ := multisetPartition_map_iso x.blocks f hf
      rw [hmap] at g
      exact ⟨g⟩
    · have ha : x.blocks.card = 2 := by rw [← card_eq_sum_shape, h1]; rfl
      have hb : y.blocks.card = 2 := by rw [← card_eq_sum_shape, h2]; rfl
      exact iso_of_card_two ha hb
    · have ha : x.blocks.card = 2 := by rw [← card_eq_sum_shape, h1]; rfl
      have hb : y.blocks.card = 2 := by rw [← card_eq_sum_shape, h2]; rfl
      exact iso_of_card_two ha hb

/-- **Corollary 2.5**, second sentence: if `W(x)` is free, `W(y)` is not, and `μ(x) = μ(y)`, then
`[x, 1̂]` and `[y, 1̂]` are not isomorphic. -/
theorem cor25_not_iso (x : MultisetPartition s) (y : MultisetPartition s') (hx : Free x.blocks)
    (hy : ¬ Free y.blocks) (h : shape x.blocks = shape y.blocks) :
    IsEmpty (Set.Ici x ≃o Set.Ici y) := by
  obtain ⟨f, hf, hmap⟩ := exists_rename_of_shape _ x.blocks y.blocks rfl h
  exact upper_interval_not_iso_of_rename x y hx hy f hf hmap

end cor25

/-! ### Proposition 2.6(ii): the interval `[1|1|1|2, 5]` of `V_(5)` -/

section prop26

/-- The multiset `u⁵` (one colour). -/
def s5 : Multiset (Fin 1) := {0, 0, 0, 0, 0}

/-- `1|1|1|2`. -/
def lo5 : MultisetPartition s5 := ⟨{{0}, {0}, {0}, {0, 0}}, by decide, by decide⟩
/-- `5`. -/
def hi5 : MultisetPartition s5 := ⟨{{0, 0, 0, 0, 0}}, by decide, by decide⟩
/-- `1|1|3`. -/
def a5 : MultisetPartition s5 := ⟨{{0}, {0}, {0, 0, 0}}, by decide, by decide⟩
/-- `1|2|2`. -/
def b5 : MultisetPartition s5 := ⟨{{0}, {0, 0}, {0, 0}}, by decide, by decide⟩
/-- `1|4`. -/
def c5 : MultisetPartition s5 := ⟨{{0}, {0, 0, 0, 0}}, by decide, by decide⟩
/-- `2|3`. -/
def d5 : MultisetPartition s5 := ⟨{{0, 0}, {0, 0, 0}}, by decide, by decide⟩

theorem lo5_le_a5 : lo5 ≤ a5 := by
  show PRefines _ _; exact ⟨{{{0}}, {{0}}, {{0}, {0, 0}}}, by decide, by decide⟩
theorem lo5_le_b5 : lo5 ≤ b5 := by
  show PRefines _ _; exact ⟨{{{0}}, {{0}, {0}}, {{0, 0}}}, by decide, by decide⟩
theorem a5_le_c5 : a5 ≤ c5 := by
  show PRefines _ _; exact ⟨{{{0}}, {{0}, {0, 0, 0}}}, by decide, by decide⟩
theorem a5_le_d5 : a5 ≤ d5 := by
  show PRefines _ _; exact ⟨{{{0}, {0}}, {{0, 0, 0}}}, by decide, by decide⟩
theorem b5_le_c5 : b5 ≤ c5 := by
  show PRefines _ _; exact ⟨{{{0}}, {{0, 0}, {0, 0}}}, by decide, by decide⟩
theorem b5_le_d5 : b5 ≤ d5 := by
  show PRefines _ _; exact ⟨{{{0, 0}}, {{0}, {0, 0}}}, by decide, by decide⟩
theorem c5_le_hi5 : c5 ≤ hi5 := by
  show PRefines _ _; exact ⟨{{{0}, {0, 0, 0, 0}}}, by decide, by decide⟩
theorem d5_le_hi5 : d5 ≤ hi5 := by
  show PRefines _ _; exact ⟨{{{0, 0}, {0, 0, 0}}}, by decide, by decide⟩

/-- The interval `[1|1|1|2, 5]` has the six elements `lo5, a5, b5, c5, d5, hi5`. -/
theorem icc5_cases (w : MultisetPartition s5) (h1 : lo5 ≤ w) :
    w = lo5 ∨ w = a5 ∨ w = b5 ∨ w = c5 ∨ w = d5 ∨ w = hi5 := by
  obtain ⟨P, hP⟩ := upMap_surjective lo5 ⟨w, h1⟩
  have hw : w.blocks = P.blocks.map Multiset.sum := by
    rw [← upMap_blocks, hP]
  have hlo : lo5.blocks.card = 4 := by decide
  have hle := card_blocks_le P
  have h0 : P.blocks.card ≠ 0 := by
    intro h0
    have hs := P.sum_blocks
    rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs
    revert hs; decide
  rcases (by omega : P.blocks.card = 4 ∨ P.blocks.card = 3 ∨ P.blocks.card = 2 ∨
      P.blocks.card = 1) with h | h | h | h
  · left
    have hb := eq_botP_of_card P (by omega)
    apply MultisetPartition.ext
    rw [hw, hb]; decide
  · obtain ⟨E, hE2, hPE⟩ := atom_form P (by omega)
    have hEle : E ≤ lo5.blocks :=
      le_of_mem_blocks P (by rw [hPE]; exact Multiset.mem_cons_self _ _)
    have hEmem : E ∈ Multiset.powersetCard 2 lo5.blocks :=
      Multiset.mem_powersetCard.mpr ⟨hEle, hE2⟩
    have key : ∀ E ∈ Multiset.powersetCard 2 lo5.blocks,
        (E ::ₘ singletons (lo5.blocks - E)).map Multiset.sum = a5.blocks ∨
          (E ::ₘ singletons (lo5.blocks - E)).map Multiset.sum = b5.blocks := by
      decide
    rcases key E hEmem with hk | hk
    · exact Or.inr (Or.inl (MultisetPartition.ext (by rw [hw, hPE, hk])))
    · exact Or.inr (Or.inr (Or.inl (MultisetPartition.ext (by rw [hw, hPE, hk]))))
  · obtain ⟨G, H, hGH⟩ := Multiset.card_eq_two.mp h
    have hs := P.sum_blocks
    rw [hGH] at hs
    have hG0 : G ≠ 0 := P.blocks_ne_zero G (by rw [hGH]; simp)
    have hH0 : H ≠ 0 := P.blocks_ne_zero H (by rw [hGH]; simp)
    have hsum : G + H = lo5.blocks := by simpa using hs
    have hH : H = lo5.blocks - G := by rw [← hsum, add_tsub_cancel_left]
    have hGmem : G ∈ lo5.blocks.powerset :=
      Multiset.mem_powerset.mpr (hsum ▸ Multiset.le_add_right G H)
    have key : ∀ G ∈ lo5.blocks.powerset, G ≠ 0 → lo5.blocks - G ≠ 0 →
        ({G, lo5.blocks - G} : Multiset (Multiset (Multiset (Fin 1)))).map Multiset.sum = c5.blocks ∨
          ({G, lo5.blocks - G} : Multiset (Multiset (Multiset (Fin 1)))).map Multiset.sum =
            d5.blocks := by
      decide
    rcases key G hGmem hG0 (hH ▸ hH0) with hk | hk
    · exact Or.inr (Or.inr (Or.inr (Or.inl (MultisetPartition.ext (by rw [hw, hGH, hH, hk])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (MultisetPartition.ext (by rw [hw, hGH, hH, hk]))))))
  · right; right; right; right; right
    obtain ⟨G, hG⟩ := Multiset.card_eq_one.mp h
    have hs := P.sum_blocks
    rw [hG, Multiset.sum_singleton] at hs
    apply MultisetPartition.ext
    rw [hw, hG, hs]; decide

/-- The interval `[1|1|1|2, 5]` has exactly six elements. -/
theorem icc5_card : Nat.card (Set.Icc lo5 hi5) = 6 := by
  let L : Fin 6 → MultisetPartition s5 := ![lo5, a5, b5, c5, d5, hi5]
  have hlo : ∀ w, lo5 ≤ w → w ≤ hi5 := by
    intro w hw
    rcases icc5_cases w hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lo5_le_a5.trans (a5_le_c5.trans c5_le_hi5)
    · exact a5_le_c5.trans c5_le_hi5
    · exact b5_le_c5.trans c5_le_hi5
    · exact c5_le_hi5
    · exact d5_le_hi5
    · exact le_rfl
  have hL : ∀ i, lo5 ≤ L i := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact lo5_le_a5
    · exact lo5_le_b5
    · exact lo5_le_a5.trans a5_le_c5
    · exact lo5_le_a5.trans a5_le_d5
    · exact lo5_le_a5.trans (a5_le_c5.trans c5_le_hi5)
  let g : Fin 6 → Set.Icc lo5 hi5 := fun i => ⟨L i, hL i, hlo _ (hL i)⟩
  have key : ∀ i j : Fin 6, (L i).blocks = (L j).blocks → i = j := by decide
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => key i j (congrArg (fun w : Set.Icc lo5 hi5 => w.1.blocks) h), ?_⟩
    rintro ⟨w, h1, h2⟩
    rcases icc5_cases w h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg)]
  simp

theorem covBy_icc5 {a b : Set.Icc lo5 hi5} : a ⋖ b ↔ a.1 ⋖ b.1 := by
  have h := Set.OrdConnected.apply_covBy_apply_iff
    (OrderEmbedding.subtype (fun v => v ∈ Set.Icc lo5 hi5)) (a := a) (b := b)
    (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
        exact Set.ordConnected_Icc)
  exact h.symm

variable {β : Type*} [DecidableEq β]

/-- If `Pack {A, B} {M, G}` with `|A| = |B| = |M| = 2`, then `M ∈ {A, B}` or `A + B ≤ G`. -/
theorem pack_pair_cases {A B M G : Multiset β} (hA : A.card = 2) (hB : B.card = 2)
    (hM : M.card = 2) (h : Pack {A, B} {M, G}) : M = A ∨ M = B ∨ A + B ≤ G := by
  obtain ⟨c, hc, hr⟩ := h
  rw [Multiset.insert_eq_cons] at hr
  obtain ⟨g1, u, hg1, hu, rfl⟩ := Multiset.rel_cons_right.mp hr
  obtain ⟨g2, u', hg2, hu', rfl⟩ := Multiset.rel_cons_right.mp hu
  rw [Multiset.rel_zero_right.mp hu'] at hc
  simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hc
  have hmem : ∀ X ∈ g1, X = A ∨ X = B := by
    intro X hX
    have : X ∈ ({A, B} : Multiset (Multiset β)) := by
      rw [← hc]; exact Multiset.mem_add.mpr (Or.inl hX)
    simpa using this
  have hcardM : ∀ X ∈ g1, X.card = 2 → X = M := by
    intro X hX h2
    have hXM : X ≤ M := (Multiset.le_sum_of_mem hX).trans hg1
    exact Multiset.eq_of_le_of_card_le hXM (by omega)
  by_cases hA1 : A ∈ g1
  · exact Or.inl (hcardM A hA1 hA).symm
  by_cases hB1 : B ∈ g1
  · exact Or.inr (Or.inl (hcardM B hB1 hB).symm)
  have hg10 : g1 = 0 := Multiset.eq_zero_of_forall_notMem fun X hX => by
    rcases hmem X hX with rfl | rfl
    · exact hA1 hX
    · exact hB1 hX
  subst hg10
  rw [zero_add] at hc
  right; right
  rw [hc] at hg2
  simpa using hg2

/-- The obstruction, in any `V_t`: below `z` there are no elements `P₁ ≠ P₂` (rank 1) and twins
`p` (simple), `q` (rank 2) with `P_i ⋖ q`, `p, q ⋖ z`, such that `p, q` are the only elements of
rank 2 below `z`. -/
theorem no_twin_config {t : Multiset β} {z P1 P2 p q : MultisetPartition t}
    (hP : P1 ≠ P2) (htw : Twins p q) (hps : IsSimple p) (h1q : P1 ⋖ q) (h2q : P2 ⋖ q)
    (hpz : p ⋖ z) (hqz : q ⋖ z) (hrz : rk z = 3)
    (hr2 : ∀ w, w ≤ z → rk w = 2 → w = p ∨ w = q) : False := by
  have hrp : rk p = 2 := by have := rk_covBy hpz; omega
  have hrq : rk q = 2 := by have := rk_covBy hqz; omega
  -- an element of rank 2 below `z` with given non-unit blocks
  have extra : ∀ N : Multiset (Multiset β), (∀ E ∈ N, 2 ≤ E.card) → Pack N (nonunit z.blocks) →
      N.sum.card - N.card = 2 → N = nonunit p.blocks ∨ N = nonunit q.blocks := by
    intro N hN hp hrk
    obtain ⟨w, hw, hwz⟩ := exists_elem_le z N hN hp
    rcases hr2 w hwz (by rw [rk_of_nonunit w hw]; exact hrk) with rfl | rfl
    · exact Or.inl hw.symm
    · exact Or.inr hw.symm
  obtain ⟨u, v, ⟨hp0, hq0⟩ | ⟨huv, hp1, hq1⟩ | ⟨hp2, -⟩⟩ := twins_classify htw hps
  · -- `q = ⟨u², u²⟩`: both atoms below `q` are `⟨u²⟩`
    have hatom : ∀ P : MultisetPartition t, P ⋖ q → nonunit P.blocks = {{u, u}} := by
      intro P hPq
      have hrP : rk P = 1 := by have := rk_covBy hPq; omega
      obtain ⟨E, hE2, hE⟩ := rank_one_form P hrP
      have hpk : Pack {E} (nonunit q.blocks) := by
        rw [← hE]; exact (le_iff_pack _ _).mp hPq.le
      rw [hq0] at hpk
      obtain ⟨F, hF, hEF⟩ := pack_single_iff.mp hpk
      have hFu : F = {u, u} := by simpa using hF
      rw [hFu] at hEF
      rw [hE, Multiset.eq_of_le_of_card_le hEF (by simp [hE2])]
    exact hP (eq_of_nonunit_eq ((hatom P1 h1q).trans (hatom P2 h2q).symm))
  · -- `p = ⟨u²v⟩`, `q = ⟨u², uv⟩`
    rcases simple_or_multi (show 1 ≤ rk z by omega) with hzs | hzm
    · obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp hzs
      have hD4 : D.card = 4 := by have := rk_single hD; omega
      have hpk : Pack (nonunit q.blocks) (nonunit z.blocks) := (le_iff_pack _ _).mp hqz.le
      rw [hq1, hD] at hpk
      have hle : ({u, u} : Multiset β) + {u, v} ≤ D := by simpa using hpk.sum_le
      have hDe : D = {u, u} + {u, v} := (Multiset.eq_of_le_of_card_le hle (by simp [hD4])).symm
      have hN : Pack {{u, u, u}} (nonunit z.blocks) := by
        rw [hD, hDe]
        exact pack_single_iff.mpr ⟨_, Multiset.mem_singleton_self _, by
          rw [Multiset.le_iff_count]; intro a
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            Multiset.singleton_add, Multiset.cons_add]
          split_ifs <;> omega⟩
      rcases extra _ (by simp) hN (by simp) with h | h
      · rw [hp1] at h
        have : v ∈ ({u, u, u} : Multiset β) := by
          rw [Multiset.singleton_inj.mp h]; simp
        simp at this; exact huv this.symm
      · rw [hq1] at h
        have := congrArg Multiset.card h
        simp at this
    · obtain ⟨M, hM2, hzM⟩ := simple_cov_multi hzm hp1 hpz
      have hpk : Pack (nonunit q.blocks) (nonunit z.blocks) := (le_iff_pack _ _).mp hqz.le
      rw [hq1, hzM] at hpk
      rcases pack_pair_cases (by simp) (by simp) hM2 hpk with hMu | hMv | hle
      · -- `z = ⟨u², u²v⟩` contains `⟨u², u²⟩`
        have hN : Pack {{u, u}, {u, u}} (nonunit z.blocks) := by
          rw [hzM, hMu]; exact pack_pair' le_rfl (by simp)
        rcases extra _ (by simp) hN (by simp) with h | h
        · rw [hp1] at h; have := congrArg Multiset.card h; simp at this
        · rw [hq1] at h
          have hm : ({u, v} : Multiset β) ∈ ({{u, u}, {u, u}} : Multiset (Multiset β)) := by
            rw [h]; simp
          have hm' : ({u, v} : Multiset β) = {u, u} := by simpa using hm
          have := congrArg (Multiset.count v) hm'
          simp [huv, Ne.symm huv] at this
      · -- `z = ⟨uv, u²v⟩` contains `⟨uv, uv⟩`
        have hN : Pack {{u, v}, {u, v}} (nonunit z.blocks) := by
          rw [hzM, hMv]
          refine pack_pair' le_rfl ?_
          rw [Multiset.le_iff_count]; intro a
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          split_ifs <;> omega
        rcases extra _ (by simp) hN (by simp) with h | h
        · rw [hp1] at h; have := congrArg Multiset.card h; simp at this
        · rw [hq1] at h
          have hm : ({u, u} : Multiset β) ∈ ({{u, v}, {u, v}} : Multiset (Multiset β)) := by
            rw [h]; simp
          have hm' : ({u, u} : Multiset β) = {u, v} := by simpa using hm
          have := congrArg (Multiset.count v) hm'
          simp [huv, Ne.symm huv] at this
      · have := Multiset.card_le_card hle
        simp at this
  · have := rk_single hp2
    simp at this; omega

/-- **Proposition 2.6(ii)** (paper 5): the interval `[1|1|1|2, 5]` of `V_(5)` is not order
isomorphic to any lower interval `[0̂, z]` of any `V_t` (any colour type, any multiset `t`). -/
theorem icc5_not_iso_lower_interval (t : Multiset β) (z : MultisetPartition t) :
    IsEmpty (Set.Iic z ≃o Set.Icc lo5 hi5) := by
  constructor
  intro e
  have hle : ∀ w : MultisetPartition s5, lo5 ≤ w → w ≤ hi5 := by
    intro w hw
    rcases icc5_cases w hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lo5_le_a5.trans (a5_le_c5.trans c5_le_hi5)
    · exact a5_le_c5.trans c5_le_hi5
    · exact b5_le_c5.trans c5_le_hi5
    · exact c5_le_hi5
    · exact d5_le_hi5
    · exact le_rfl
  let mk : ∀ w : MultisetPartition s5, lo5 ≤ w → Set.Icc lo5 hi5 := fun w h => ⟨w, h, hle w h⟩
  let f := e.symm
  have hlo : lo5 ≤ lo5 := le_rfl
  have ha : lo5 ≤ a5 := lo5_le_a5
  have hb : lo5 ≤ b5 := lo5_le_b5
  have hc : lo5 ≤ c5 := lo5_le_a5.trans a5_le_c5
  have hd : lo5 ≤ d5 := lo5_le_a5.trans a5_le_d5
  have hh : lo5 ≤ hi5 := hle lo5 le_rfl
  -- covers in `V_t` between images
  have cov : ∀ {v w : MultisetPartition s5} (hv : lo5 ≤ v) (hw : lo5 ≤ w), v ≤ w →
      v.blocks.card = w.blocks.card + 1 → (f (mk v hv)).1 ⋖ (f (mk w hw)).1 := by
    intro v w hv hw hvw hc
    rw [← covBy_iic, apply_covBy_apply_iff f, covBy_icc5]
    exact (covBy_iff_card _ _).mpr ⟨hvw, hc⟩
  have hbot : (f (mk lo5 hlo)).1 = botP t := by
    apply le_antisymm _ (botP_le _)
    have : mk lo5 hlo ≤ e ⟨botP t, botP_le z⟩ := (e ⟨botP t, botP_le z⟩).2.1
    have h2 : f (mk lo5 hlo) ≤ ⟨botP t, botP_le z⟩ := by simpa [f] using f.monotone this
    exact Subtype.coe_le_coe.mpr h2
  have htop : (f (mk hi5 hh)).1 = z := by
    apply le_antisymm (f (mk hi5 hh)).2
    have : e ⟨z, Set.mem_Iic.mpr le_rfl⟩ ≤ mk hi5 hh := (e ⟨z, Set.mem_Iic.mpr le_rfl⟩).2.2
    have h2 : (⟨z, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic z) ≤ f (mk hi5 hh) := by
      simpa [f] using f.monotone this
    exact Subtype.coe_le_coe.mpr h2
  have rk_of_cov : ∀ {a b : MultisetPartition t}, a ⋖ b → rk b = rk a + 1 := fun h => rk_covBy h
  have hrA : rk (f (mk a5 ha)).1 = 1 := by
    have := rk_of_cov (cov hlo ha lo5_le_a5 (by decide)); rw [hbot, rk_botP] at this; omega
  have hrB : rk (f (mk b5 hb)).1 = 1 := by
    have := rk_of_cov (cov hlo hb lo5_le_b5 (by decide)); rw [hbot, rk_botP] at this; omega
  have hrC : rk (f (mk c5 hc)).1 = 2 := by
    have := rk_of_cov (cov ha hc a5_le_c5 (by decide)); omega
  have hrD : rk (f (mk d5 hd)).1 = 2 := by
    have := rk_of_cov (cov ha hd a5_le_d5 (by decide)); omega
  have hrz : rk z = 3 := by
    have := rk_of_cov (cov hc hh c5_le_hi5 (by decide)); rw [htop] at this; omega
  have hne : ∀ {v w : MultisetPartition s5} (hv : lo5 ≤ v) (hw : lo5 ≤ w), v ≠ w →
      (f (mk v hv)).1 ≠ (f (mk w hw)).1 := by
    intro v w hv hw hvw h
    exact hvw (congrArg Subtype.val (f.injective (Subtype.ext h)))
  -- every element below `z` is the image of one of the six
  have hall : ∀ y : Set.Iic z, y.1 = (f (mk lo5 hlo)).1 ∨ y.1 = (f (mk a5 ha)).1 ∨
      y.1 = (f (mk b5 hb)).1 ∨ y.1 = (f (mk c5 hc)).1 ∨ y.1 = (f (mk d5 hd)).1 ∨
      y.1 = (f (mk hi5 hh)).1 := by
    intro y
    have hy : y = f (e y) := (f.apply_symm_apply y).symm.trans rfl
    have hmk : ∀ (w : MultisetPartition s5) (hw : lo5 ≤ w), (e y).1 = w → y.1 = (f (mk w hw)).1 := by
      intro w hw h
      have : e y = mk w hw := Subtype.ext h
      rw [hy, this]
    rcases icc5_cases (e y).1 (e y).2.1 with h | h | h | h | h | h
    · exact Or.inl (hmk _ hlo h)
    · exact Or.inr (Or.inl (hmk _ ha h))
    · exact Or.inr (Or.inr (Or.inl (hmk _ hb h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hmk _ hc h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk _ hd h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmk _ hh h)))))
  set P1 := (f (mk a5 ha)).1
  set P2 := (f (mk b5 hb)).1
  set Q1 := (f (mk c5 hc)).1
  set Q2 := (f (mk d5 hd)).1
  have hr2 : ∀ w, w ≤ z → rk w = 2 → w = Q1 ∨ w = Q2 := by
    intro w hwz hw2
    rcases hall ⟨w, hwz⟩ with h | h | h | h | h | h <;> simp only at h
    · rw [h, hbot, rk_botP] at hw2; omega
    · rw [h] at hw2; omega
    · rw [h] at hw2; omega
    · exact Or.inl h
    · exact Or.inr h
    · rw [h, htop] at hw2; omega
  -- the lower covers of `Q1` and `Q2` are `P1` and `P2`
  have hlc : ∀ (w : MultisetPartition t) {v : MultisetPartition s5} (hv : lo5 ≤ v),
      v.blocks.card = 2 → (w ⋖ (f (mk v hv)).1 ↔ w = P1 ∨ w = P2) := by
    intro w v hv hv2
    constructor
    · intro hcov
      have hwz : w ≤ z := hcov.le.trans (f (mk v hv)).2
      have hrv : rk (f (mk v hv)).1 = 2 := by
        rcases icc5_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hv2 (by decide) | exact hrC | exact hrD
      have hrw : rk w = 1 := by
        have := rk_of_cov hcov
        omega
      rcases hall ⟨w, hwz⟩ with h | h | h | h | h | h <;> simp only at h
      · rw [h, hbot, rk_botP] at hrw; omega
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hrw; omega
      · rw [h] at hrw; omega
      · rw [h, htop] at hrw; omega
    · rintro (rfl | rfl)
      · rcases icc5_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hv2 (by decide) | skip
        · exact cov ha hv a5_le_c5 (by decide)
        · exact cov ha hv a5_le_d5 (by decide)
      · rcases icc5_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hv2 (by decide) | skip
        · exact cov hb hv b5_le_c5 (by decide)
        · exact cov hb hv b5_le_d5 (by decide)
  have hP : P1 ≠ P2 := hne ha hb (fun h => by
    have := congrArg MultisetPartition.blocks h; revert this; decide)
  have hQ : Q1 ≠ Q2 := hne hc hd (fun h => by
    have := congrArg MultisetPartition.blocks h; revert this; decide)
  have htw : Twins Q1 Q2 := ⟨hQ, by omega, by omega, fun w => by
    rw [hlc w hc (by decide), hlc w hd (by decide)]⟩
  have h1 : P1 ⋖ Q1 := (hlc P1 hc (by decide)).mpr (Or.inl rfl)
  have h2 : P2 ⋖ Q1 := (hlc P2 hc (by decide)).mpr (Or.inr rfl)
  have h1' : P1 ⋖ Q2 := (hlc P1 hd (by decide)).mpr (Or.inl rfl)
  have h2' : P2 ⋖ Q2 := (hlc P2 hd (by decide)).mpr (Or.inr rfl)
  have hQ1z : Q1 ⋖ z := by rw [← htop]; exact cov hc hh c5_le_hi5 (by decide)
  have hQ2z : Q2 ⋖ z := by rw [← htop]; exact cov hd hh d5_le_hi5 (by decide)
  rcases twins_type htw with ⟨hs, -⟩ | ⟨-, hs⟩
  · exact no_twin_config hP htw hs h1' h2' hQ1z hQ2z hrz hr2
  · have htw' : Twins Q2 Q1 := ⟨hQ.symm, htw.2.2.1, htw.2.1, fun w => (htw.2.2.2 w).symm⟩
    exact no_twin_config hP htw' hs h1 h2 hQ2z hQ1z hrz (fun w hw hr => (hr2 w hw hr).symm)

end prop26

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.cor25
#print axioms OMA.S_oeis_a369713.cor25_not_iso
#print axioms OMA.S_oeis_a369713.icc5_not_iso_lower_interval
#print axioms OMA.S_oeis_a369713.icc5_card
