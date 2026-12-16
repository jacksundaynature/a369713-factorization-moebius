import ClassificationA
import Mathlib.Data.List.GetD

/-! # Local finite checks of Section 6 by a chain search (Propositions 6.8, 6.9)

For a source `t` (a concrete multiset of monomials in colours `Fin m`) and a maximal chain
`0̂ = C₀ ⋖ C₁ ⋖ ⋯ ⋖ C_r = t` through a distinguished element `C_p`, every isomorphism
`Φ : ↓t ≅ ↓y` sends the chain to a chain of covers in `↓y`. The images are followed step by step:
each upper cover merges two blocks (`merge_cases`), and each new colour is either an old one or
a fresh one. At each step the lower interval of the image must have the same size and the same
signatures (`sig2`) of the earlier chain elements. If no state survives to the top, no
isomorphism makes `C_p` non-simple. -/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section search

variable {K : ℕ}

/-- A search state: the images `W₀, …, W_j` of the chain (non-unit models in colours `Fin K`)
and the number `n` of colours used (the colours used are `< n`). -/
abbrev St (K : ℕ) := List (List (Multiset (Fin K))) × ℕ

/-- The colour choices: an old colour `i < n` or the fresh colour `n`. -/
def colChoices (n : ℕ) : List (Fin K × ℕ) :=
  (List.range (n + 1)).filterMap (fun i => if h : i < K then some (⟨i, h⟩, max n (i + 1)) else none)

/-- All upper covers of `W` (merge two members; add a colour to a member; add a pair). -/
def succW (W : List (Multiset (Fin K))) (n : ℕ) : List (List (Multiset (Fin K)) × ℕ) :=
  (W.flatMap fun D1 => (W.erase D1).map fun D2 => ((D1 + D2) :: (W.erase D1).erase D2, n)) ++
  (W.flatMap fun D1 => (colChoices n).map fun p => ((p.1 ::ₘ D1) :: W.erase D1, p.2)) ++
  ((colChoices n).flatMap fun p => (colChoices p.2).map fun q => ({p.1, q.1} :: W, q.2))

def succSt (st : St K) : List (St K) :=
  (succW (st.1.getD (st.1.length - 1) []) st.2).map (fun p => (st.1 ++ [p.1], p.2))

/-- Level-one signature computed on the underlying multiset of the model. -/
def sg1 {k : ℕ} (S : Multiset (Multiset (Multiset (Fin k)))) (z : Multiset (Multiset (Fin k))) :
    ℕ × ℕ :=
  ((S.filter (fun w => Pack w z)).card, (S.filter (fun w => Pack z w)).card)

def sg2 {k : ℕ} (S : Multiset (Multiset (Multiset (Fin k)))) (z : Multiset (Multiset (Fin k))) :
    (ℕ × ℕ) × Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ) :=
  (sg1 S z, (S.filter (fun w => Pack w z)).map (sg1 S), (S.filter (fun w => Pack z w)).map (sg1 S))

/-- The signature of `z` in the model of `L`, if `z` lies there. -/
def sigAt {k : ℕ} (L : List (Multiset (Fin k))) (z : Multiset (Multiset (Fin k))) :
    Option (ℕ × ℕ) :=
  if z ∈ modelSet L then some (sg1 (modelSet L).val z) else none

variable {m : ℕ}

/-- The test at level `j`. -/
def okAt (Cs : List (List (Multiset (Fin m)))) (pidx j : ℕ) (st : St K) : Prop :=
  (modelSet (st.1.getD j [])).card = (modelSet (Cs.getD j [])).card ∧
    (∀ i ∈ List.range (j + 1), sigAt (st.1.getD j []) (st.1.getD i [] : Multiset (Multiset (Fin K))) =
      sigAt (Cs.getD j []) (Cs.getD i [] : Multiset (Multiset (Fin m)))) ∧
    (j < pidx ∨ (st.1.getD pidx []).length ≠ 1)

instance (Cs : List (List (Multiset (Fin m)))) (pidx j : ℕ) (st : St K) :
    Decidable (okAt Cs pidx j st) := by unfold okAt; infer_instance

/-- The side condition on a state: colours `< n`, room for two fresh colours. -/
def goodSt (st : St K) : Prop := st.2 + 2 ≤ K ∧ ∀ W ∈ st.1, ∀ D ∈ W, ∀ a ∈ D, a.val < st.2

instance (st : St K) : Decidable (goodSt st) := by unfold goodSt; infer_instance

/-- One level of the certificate: every kept child of a state of `S` lies in `S'`, and the
states of `S'` leave room for two fresh colours. -/
def LevelOK (Cs : List (List (Multiset (Fin m)))) (pidx j : ℕ) (S S' : List (St K)) : Prop :=
  (∀ st ∈ S', st.2 + 2 ≤ K) ∧ ∀ st ∈ S, ∀ c ∈ succSt st, okAt Cs pidx (j + 1) c → c ∈ S'

/-- A cover step of the source chain, checked in the model of `T`. -/
def CovStep (T : List (Multiset (Fin m))) (C C' : List (Multiset (Fin m))) : Prop :=
  Pack (C : Multiset (Multiset (Fin m))) C' ∧ (C : Multiset (Multiset (Fin m))) ≠ C' ∧
    ∀ N ∈ modelSet T, Pack (C : Multiset (Multiset (Fin m))) N → Pack N C' →
      N = C ∨ N = C'

instance (T C C' : List (Multiset (Fin m))) : Decidable (CovStep T C C') := by
  unfold CovStep; infer_instance

/-- The facts on the source chain. -/
def ChainFacts (T : List (Multiset (Fin m))) (Cs : List (List (Multiset (Fin m)))) (pidx r : ℕ) :
    Prop :=
  Cs.getD 0 [] = [] ∧ pidx ≤ r ∧ 0 < r ∧
    (∀ C ∈ ([] :: Cs), (C : Multiset (Multiset (Fin m))) ∈ modelSet T) ∧
    ∀ j ∈ List.range r, CovStep T (Cs.getD j []) (Cs.getD (j + 1) [])

instance (T : List (Multiset (Fin m))) (Cs : List (List (Multiset (Fin m)))) (pidx r : ℕ) :
    Decidable (ChainFacts T Cs pidx r) := by unfold ChainFacts; infer_instance

end search


/-! ## Soundness of the chain search -/

section framework

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {K m : ℕ}

def InjPre (F : Fin K → β) (n : ℕ) : Prop :=
  ∀ a b : Fin K, a.val < n → b.val < n → F a = F b → a = b

def ColsLt (W : List (Multiset (Fin K))) (n : ℕ) : Prop := ∀ D ∈ W, ∀ a ∈ D, a.val < n

theorem mem_colChoices {n : ℕ} (i : Fin K) (hi : i.val ≤ n) :
    (i, max n (i.val + 1)) ∈ colChoices (K := K) n := by
  unfold colChoices
  rw [List.mem_filterMap]
  exact ⟨i.val, List.mem_range.mpr (by omega), by simp [i.isLt]⟩

theorem colChoices_spec {n : ℕ} {p : Fin K × ℕ} (h : p ∈ colChoices (K := K) n) :
    p.1.val ≤ n ∧ p.2 = max n (p.1.val + 1) := by
  unfold colChoices at h
  rw [List.mem_filterMap] at h
  obtain ⟨a, ha, hp⟩ := h
  rw [List.mem_range] at ha
  split_ifs at hp with h1
  obtain rfl := Option.some.inj hp
  exact ⟨by simp; omega, rfl⟩

theorem col_step (F : Fin K → β) (n : ℕ) (hn : n < K) (hF : InjPre F n) (d : β) :
    ∃ i : Fin K, i.val ≤ n ∧ ∃ F' : Fin K → β, F' i = d ∧ (∀ a : Fin K, a.val < n → F' a = F a) ∧
      InjPre F' (max n (i.val + 1)) := by
  by_cases h : ∃ a : Fin K, a.val < n ∧ F a = d
  · obtain ⟨a, ha, hFa⟩ := h
    refine ⟨a, ha.le, F, hFa, fun _ _ => rfl, ?_⟩
    rw [show max n (a.val + 1) = n by omega]
    exact hF
  · have h' : ∀ a : Fin K, a.val < n → F a ≠ d := fun a ha e => h ⟨a, ha, e⟩
    let i : Fin K := ⟨n, hn⟩
    have hne : ∀ a : Fin K, a.val < n → a ≠ i := fun a ha e => by
      rw [e] at ha; simp [i] at ha
    refine ⟨i, le_rfl, Function.update F i d, Function.update_self _ _ _, fun a ha => ?_, ?_⟩
    · exact Function.update_of_ne (hne a ha) _ _
    · have hmx : max n (i.val + 1) = n + 1 := by simp [i]
      rw [hmx]
      intro a b ha hb hab
      have hlt : ∀ c : Fin K, c.val < n + 1 → c ≠ i → c.val < n := fun c hc hci => by
        have : c.val ≠ n := fun e => hci (Fin.ext e)
        omega
      by_cases hai : a = i <;> by_cases hbi : b = i
      · rw [hai, hbi]
      · rw [hai, Function.update_self, Function.update_of_ne hbi] at hab
        exact absurd hab.symm (h' b (hlt b hb hbi))
      · rw [hbi, Function.update_self, Function.update_of_ne hai] at hab
        exact absurd hab (h' a (hlt a ha hai))
      · rw [Function.update_of_ne hai, Function.update_of_ne hbi] at hab
        exact hF a b (hlt a ha hai) (hlt b hb hbi) hab

theorem map_agree {F F' : Fin K → β} {n : ℕ} (h : ∀ a : Fin K, a.val < n → F' a = F a)
    {D : Multiset (Fin K)} (hD : ∀ a ∈ D, a.val < n) : D.map F' = D.map F :=
  Multiset.map_congr rfl (fun a ha => h a (hD a ha))

theorem mapW_agree {F F' : Fin K → β} {n : ℕ} (h : ∀ a : Fin K, a.val < n → F' a = F a)
    {W : Multiset (Multiset (Fin K))} (hW : ∀ D ∈ W, ∀ a ∈ D, a.val < n) :
    W.map (Multiset.map F') = W.map (Multiset.map F) :=
  Multiset.map_congr rfl (fun D hD => map_agree h (hW D hD))

/-- **One step of the search** is complete: every upper cover of an element with model `W`
has a model among `succW W n`, with an extension of the colouring. -/
theorem step_exists (W : List (Multiset (Fin K))) (n : ℕ) (hn : n + 2 ≤ K) (hWc : ColsLt W n)
    (F : Fin K → β) (hF : InjPre F n) {t : Multiset β} {w z : MultisetPartition t} (hcov : w ⋖ z)
    (hw : nonunit w.blocks = (W : Multiset (Multiset (Fin K))).map (Multiset.map F)) :
    ∃ p ∈ succW W n, ∃ F' : Fin K → β, InjPre F' p.2 ∧ (∀ a : Fin K, a.val < n → F' a = F a) ∧
      nonunit z.blocks = (p.1 : Multiset (Multiset (Fin K))).map (Multiset.map F') := by
  have hWc' : ∀ D ∈ (W : Multiset (Multiset (Fin K))), ∀ a ∈ D, a.val < n :=
    fun D hD => hWc D (Multiset.mem_coe.mp hD)
  rcases merge_cases_L hcov with ⟨P, Q, N, h1, h2⟩ | ⟨P, d, N, h1, h2⟩ | ⟨c, d, h2⟩
  · have hP : P ∈ (W : Multiset (Multiset (Fin K))).map (Multiset.map F) := by
      rw [← hw, h1]; exact Multiset.mem_cons_self _ _
    obtain ⟨D1, hD1, rfl⟩ := Multiset.mem_map.mp hP
    have e1 : ((W : Multiset (Multiset (Fin K))).erase D1).map (Multiset.map F) = Q ::ₘ N := by
      rw [Multiset.map_erase_of_mem _ _ hD1, ← hw, h1, Multiset.erase_cons_head]
    have hQ : Q ∈ ((W : Multiset (Multiset (Fin K))).erase D1).map (Multiset.map F) := by
      rw [e1]; exact Multiset.mem_cons_self _ _
    obtain ⟨D2, hD2, rfl⟩ := Multiset.mem_map.mp hQ
    have e2 : (((W : Multiset (Multiset (Fin K))).erase D1).erase D2).map (Multiset.map F) = N := by
      rw [Multiset.map_erase_of_mem _ _ hD2, e1, Multiset.erase_cons_head]
    refine ⟨((D1 + D2) :: (W.erase D1).erase D2, n), ?_, F, hF, fun _ _ => rfl, ?_⟩
    · apply List.mem_append_left; apply List.mem_append_left
      refine List.mem_flatMap.mpr ⟨D1, Multiset.mem_coe.mp hD1, List.mem_map.mpr ⟨D2, ?_, rfl⟩⟩
      rw [← Multiset.mem_coe, ← Multiset.coe_erase]; exact hD2
    · rw [h2, ← e2, ← Multiset.cons_coe, Multiset.map_cons, Multiset.coe_erase, Multiset.coe_erase,
        Multiset.map_add]
  · have hP : P ∈ (W : Multiset (Multiset (Fin K))).map (Multiset.map F) := by
      rw [← hw, h1]; exact Multiset.mem_cons_self _ _
    obtain ⟨D1, hD1, rfl⟩ := Multiset.mem_map.mp hP
    have e1 : ((W : Multiset (Multiset (Fin K))).erase D1).map (Multiset.map F) = N := by
      rw [Multiset.map_erase_of_mem _ _ hD1, ← hw, h1, Multiset.erase_cons_head]
    obtain ⟨i, hi, F', hF'i, hag, hinj⟩ := col_step F n (by omega) hF d
    refine ⟨((i ::ₘ D1) :: W.erase D1, max n (i.val + 1)), ?_, F', hinj, hag, ?_⟩
    · apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨D1, Multiset.mem_coe.mp hD1,
        List.mem_map.mpr ⟨_, mem_colChoices i hi, rfl⟩⟩
    · have hrest : ∀ D ∈ (W : Multiset (Multiset (Fin K))).erase D1, ∀ a ∈ D, a.val < n :=
        fun D hD => hWc' D (Multiset.mem_of_mem_erase hD)
      rw [h2, ← e1, ← mapW_agree hag hrest, ← map_agree hag (hWc' D1 hD1), ← Multiset.cons_coe,
        Multiset.map_cons, Multiset.coe_erase, Multiset.map_cons, hF'i]
  · obtain ⟨i, hi, F1, hF1i, hag1, hinj1⟩ := col_step F n (by omega) hF c
    have hn1 : max n (i.val + 1) < K := max_lt (by omega) (by omega)
    obtain ⟨j, hj, F2, hF2j, hag2, hinj2⟩ := col_step F1 (max n (i.val + 1)) hn1 hinj1 d
    have hag : ∀ a : Fin K, a.val < n → F2 a = F a := fun a ha =>
      (hag2 a (lt_max_of_lt_left ha)).trans (hag1 a ha)
    have hF2i : F2 i = c := by
      rw [hag2 i (lt_max_of_lt_right (Nat.lt_succ_self _)), hF1i]
    refine ⟨({i, j} :: W, max (max n (i.val + 1)) (j.val + 1)), ?_, F2, hinj2, hag, ?_⟩
    · apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨_, mem_colChoices i hi,
        List.mem_map.mpr ⟨_, mem_colChoices j hj, rfl⟩⟩
    · rw [h2, hw, ← mapW_agree hag hWc', ← Multiset.cons_coe, Multiset.map_cons]
      simp [hF2i, hF2j]

theorem succW_cols {W : List (Multiset (Fin K))} {n : ℕ} (hWc : ColsLt W n)
    {p : List (Multiset (Fin K)) × ℕ} (hp : p ∈ succW W n) : ColsLt p.1 p.2 ∧ n ≤ p.2 := by
  unfold succW at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨D1, hD1, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨D2, hD2, rfl⟩ := List.mem_map.mp hp
      refine ⟨fun D hD a ha => ?_, le_rfl⟩
      rcases List.mem_cons.mp hD with rfl | hD
      · rcases Multiset.mem_add.mp ha with ha | ha
        · exact hWc D1 hD1 a ha
        · exact hWc D2 (List.mem_of_mem_erase hD2) a ha
      · exact hWc D (List.mem_of_mem_erase (List.mem_of_mem_erase hD)) a ha
    · obtain ⟨D1, hD1, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hq1, hq2⟩ := colChoices_spec hq
      refine ⟨fun D hD a ha => ?_, by simp only [hq2]; exact le_max_left _ _⟩
      simp only [hq2]
      rcases List.mem_cons.mp hD with rfl | hD
      · rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact lt_max_of_lt_right (Nat.lt_succ_self _)
        · exact lt_max_of_lt_left (hWc D1 hD1 a ha)
      · exact lt_max_of_lt_left (hWc D (List.mem_of_mem_erase hD) a ha)
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hp
    obtain ⟨hq1, hq2⟩ := colChoices_spec hq
    obtain ⟨hq1', hq2'⟩ := colChoices_spec hq'
    refine ⟨fun D hD a ha => ?_, ?_⟩
    · simp only [hq2']
      rcases List.mem_cons.mp hD with rfl | hD
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · rw [hq2] at hq1' ⊢
          exact lt_max_of_lt_left (lt_max_of_lt_right (Nat.lt_succ_self _))
        · exact lt_max_of_lt_right (Nat.lt_succ_self _)
      · rw [hq2]
        exact lt_max_of_lt_left (lt_max_of_lt_left (hWc D hD a ha))
    · simp only [hq2', hq2]
      exact (le_max_left _ _).trans (le_max_left _ _)


open Classical in
/-- A left inverse of `F` on the colours `< n`. -/
noncomputable def gOf [NeZero K] (F : Fin K → β) (n : ℕ) (b : β) : Fin K :=
  if h : ∃ a : Fin K, a.val < n ∧ F a = b then h.choose else 0

theorem gOf_spec [NeZero K] {F : Fin K → β} {n : ℕ} (hF : InjPre F n) (a : Fin K) (ha : a.val < n) :
    gOf F n (F a) = a := by
  have h : ∃ a' : Fin K, a'.val < n ∧ F a' = F a := ⟨a, ha, rfl⟩
  unfold gOf
  rw [dif_pos h]
  exact hF _ _ h.choose_spec.1 ha h.choose_spec.2

theorem mapF_inj [NeZero K] {F : Fin K → β} {n : ℕ} (hF : InjPre F n)
    {N N' : Multiset (Multiset (Fin K))} (hN : ∀ D ∈ N, ∀ a ∈ D, a.val < n)
    (hN' : ∀ D ∈ N', ∀ a ∈ D, a.val < n)
    (h : N.map (Multiset.map F) = N'.map (Multiset.map F)) : N = N' := by
  have key : ∀ M : Multiset (Multiset (Fin K)), (∀ D ∈ M, ∀ a ∈ D, a.val < n) →
      (M.map (Multiset.map F)).map (Multiset.map (gOf F n)) = M := by
    intro M hM
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id M]
    refine Multiset.map_congr rfl (fun D hD => ?_)
    simp only [Function.comp_apply, Multiset.map_map, id]
    conv_rhs => rw [← Multiset.map_id D]
    exact Multiset.map_congr rfl (fun a ha => gOf_spec hF a (hM D hD a ha))
  rw [← key N hN, ← key N' hN', h]

theorem mapG_inj {m : ℕ} {G : Fin m → α} {g : α → Fin m} (hg : ∀ a, g (G a) = a)
    {N N' : Multiset (Multiset (Fin m))}
    (h : N.map (Multiset.map G) = N'.map (Multiset.map G)) : N = N' :=
  Multiset.map_injective (Multiset.map_injective (Function.LeftInverse.injective hg)) h

/-- Colours of the elements of a model come from `L`. -/
theorem model_cols {k : ℕ} {L : List (Multiset (Fin k))} {n : ℕ} (hL : ColsLt L n)
    {N : Multiset (Multiset (Fin k))} (hN : N ∈ modelSet L) : ∀ D ∈ N, ∀ a ∈ D, a.val < n := by
  intro D hD a ha
  have hs := (mem_modelSet.mp hN).2.sum_le
  have h1 : a ∈ N.sum := Multiset.mem_join.mpr ⟨D, hD, ha⟩
  obtain ⟨D', hD', ha'⟩ := Multiset.mem_join.mp (Multiset.mem_of_le hs h1)
  exact hL D' (Multiset.mem_coe.mp hD') a ha'

/-- The restriction of `Φ` to the lower interval of `c`. -/
def iicRes {P Q : Type*} [PartialOrder P] [PartialOrder Q] {x : P} {y : Q}
    (Φ : Set.Iic x ≃o Set.Iic y) (c : Set.Iic x) : Set.Iic c.1 ≃o Set.Iic (Φ c).1 :=
  (iicIic c).symm.trans ((iicRestrict Φ c).trans (iicIic (Φ c)))

theorem iicRes_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q] {x : P} {y : Q}
    (Φ : Set.Iic x ≃o Set.Iic y) (c a : Set.Iic x) (h : a.1 ≤ c.1) :
    (iicRes Φ c ⟨a.1, h⟩).1 = (Φ a).1 := rfl

theorem covBy_val {P : Type*} [PartialOrder P] {y : P} {a b : Set.Iic y} (h : a ⋖ b) :
    a.1 ⋖ b.1 := by
  refine ⟨h.1, fun c h1 h2 => ?_⟩
  exact h.2 (show a < ⟨c, h2.le.trans b.2⟩ from h1) (show (⟨c, h2.le.trans b.2⟩ : Set.Iic y) < b from h2)

theorem card_filter_attach {M : Type*} [DecidableEq M] (S : Finset M) (p : M → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun w : {N // N ∈ S} => p w.1)).card = (S.val.filter p).card := by
  rw [show (S.val.filter p).card = (S.filter p).card from rfl]
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_filter.mpr ⟨a.2, ha⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    exact ⟨⟨b, hb1⟩, by simp [hb2], rfl⟩

theorem sg1_eq {k : ℕ} (L : List (Multiset (Fin k))) (z : {N // N ∈ modelSet L}) :
    sg1 (modelSet L).val z.1 = sig1 (PR L) z := by
  unfold sg1 sig1
  refine Prod.ext ?_ ?_
  · convert (card_filter_attach (modelSet L) (fun w => Pack w z.1)).symm using 2; rfl
  · convert (card_filter_attach (modelSet L) (fun w => Pack z.1 w)).symm using 2; rfl

theorem sigAt_eq {k : ℕ} (L : List (Multiset (Fin k))) (z : {N // N ∈ modelSet L}) :
    sigAt L z.1 = some (sig1 (PR L) z) := by
  unfold sigAt
  rw [if_pos z.2, sg1_eq]


/-- **Soundness of the chain search.** If the certificate levels `Ss` start at the empty model,
are closed under the kept successors, and end empty, then every isomorphism from `↓t` keeps the
chain element `C_pidx` simple. -/
theorem chain_sound [NeZero K] (T : List (Multiset (Fin m)))
    (Cs : List (List (Multiset (Fin m)))) (pidx r : ℕ) (Ss : List (List (St K)))
    (hfacts : ChainFacts T Cs pidx r) (hK : 2 ≤ K) (hS0 : Ss.getD 0 [] = [([[]], 0)])
    (hlev : ∀ j < r, LevelOK Cs pidx j (Ss.getD j []) (Ss.getD (j + 1) []))
    (hSr : Ss.getD r [] = [])
    (G : Fin m → α) (g : α → Fin m) (hg : ∀ a, g (G a) = a) {s : Multiset α}
    (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin m))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks =
      (Cs.getD pidx [] : Multiset (Multiset (Fin m))).map (Multiset.map G)) :
    IsSimple (Φ z).1 := by
  obtain ⟨hC0, hpr, hr0, hmem, hcovs⟩ := hfacts
  by_contra hns
  obtain ⟨ex, hex, hexn⟩ := concretize T G g (fun _ _ a _ => hg a) x hx
  have hmemD : ∀ i, (Cs.getD i [] : Multiset (Multiset (Fin m))) ∈ modelSet T := by
    intro i
    by_cases hi : i < Cs.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (by omega)]; exact hmem _ (List.mem_cons_self)
  let c : ℕ → Set.Iic x := fun i => ex.symm ⟨_, hmemD i⟩
  have hcex : ∀ i, (ex (c i)).1 = (Cs.getD i [] : Multiset (Multiset (Fin m))) :=
    fun i => by simp [c]
  have hcn : ∀ i, nonunit (c i).1.blocks =
      (Cs.getD i [] : Multiset (Multiset (Fin m))).map (Multiset.map G) :=
    fun i => by rw [hexn, hcex]
  have hzc : z = c pidx :=
    ex.injective (Subtype.ext (by rw [hcex]; exact mapG_inj hg ((hexn z).symm.trans hz)))
  -- the source chain is a chain of covers
  have hcovc : ∀ j < r, c j ⋖ c (j + 1) := by
    intro j hj
    obtain ⟨hp, hne, hbt⟩ := hcovs j (List.mem_range.mpr hj)
    have hle : c j ≤ c (j + 1) := by rw [hex, hcex, hcex]; exact hp
    refine ⟨lt_of_le_of_ne hle (fun e => hne ?_), fun q h1 h2 => ?_⟩
    · have := congrArg (fun q => (ex q).1) e
      simpa [hcex] using this
    · have hq1 : Pack (Cs.getD j [] : Multiset (Multiset (Fin m))) (ex q).1 := by
        rw [← hcex, ← hex]; exact h1.le
      have hq2 : Pack (ex q).1 (Cs.getD (j + 1) [] : Multiset (Multiset (Fin m))) := by
        rw [← hcex, ← hex]; exact h2.le
      rcases hbt _ (ex q).2 hq1 hq2 with e | e
      · have : q = c j := ex.injective (Subtype.ext (by rw [e, hcex]))
        exact absurd h1 (by rw [this]; exact lt_irrefl _)
      · have : q = c (j + 1) := ex.injective (Subtype.ext (by rw [e, hcex]))
        exact absurd h2 (by rw [this]; exact lt_irrefl _)
  have hcovy : ∀ j < r, (Φ (c j)).1 ⋖ (Φ (c (j + 1))).1 := fun j hj =>
    covBy_val ((apply_covBy_apply_iff Φ).mpr (hcovc j hj))
  have hmono : ∀ i k, i ≤ k → k ≤ r → c i ≤ c k := by
    intro i k hik hkr
    induction k with
    | zero => rw [Nat.le_zero.mp hik]
    | succ k ih =>
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact (ih (by omega) (by omega)).trans (hcovc k (by omega)).le
      · rw [show i = k + 1 by omega]
  -- `β` is inhabited
  have hβ : Nonempty β := by
    by_contra hne
    have h0 : ∀ p : MultisetPartition t, p.blocks = 0 := by
      intro p
      apply Multiset.eq_zero_of_forall_notMem
      intro B hB
      obtain ⟨b, -⟩ := Multiset.exists_mem_of_ne_zero (p.blocks_ne_zero B hB)
      exact hne ⟨b⟩
    have hall : ∀ p q : MultisetPartition t, p = q := by
      intro p q; apply MultisetPartition.ext; rw [h0, h0]
    exact (hcovy 0 hr0).lt.ne (hall _ _)
  -- the invariant along the search
  let Inv : ℕ → St K → Prop := fun j st =>
    st.1.length = j + 1 ∧ st.2 + 2 ≤ K ∧ (∀ W ∈ st.1, ColsLt W st.2) ∧
      ∃ F : Fin K → β, InjPre F st.2 ∧ ∀ i ≤ j,
        nonunit (Φ (c i)).1.blocks =
          (st.1.getD i [] : Multiset (Multiset (Fin K))).map (Multiset.map F)
  have key : ∀ j ≤ r, ∃ st ∈ Ss.getD j [], Inv j st := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨([[]], 0), by rw [hS0]; exact List.mem_singleton_self _, rfl, by simpa using hK,
        ?_, ?_⟩
      · intro W hW D hD
        rw [List.mem_singleton.mp hW] at hD
        simp at hD
      · refine ⟨fun _ => Classical.choice hβ, fun a _ ha => absurd ha (Nat.not_lt_zero _), ?_⟩
        intro i hi
        rw [Nat.le_zero.mp hi]
        have hc0 : nonunit (c 0).1.blocks = 0 := by rw [hcn, hC0]; rfl
        let b : Set.Iic y := ⟨botP t, botP_le y⟩
        have hbot : ∀ q : Set.Iic x, c 0 ≤ q := fun q => by
          show (c 0).1 ≤ q.1
          rw [le_iff_pack, hc0]
          have := (le_iff_pack (botP s) q.1).mp (botP_le _)
          rwa [nonunit_botP] at this
        have h1 : Φ (c 0) ≤ b := by
          rw [← Φ.apply_symm_apply b]; exact Φ.monotone (hbot _)
        have h2 : Pack (nonunit (Φ (c 0)).1.blocks)
            (([] : List (Multiset β)) : Multiset (Multiset β)) := by
          rw [Multiset.coe_nil, ← nonunit_botP t]; exact (le_iff_pack _ _).mp h1
        have h3 : nonunit (Φ (c 0)).1.blocks = 0 := (pack_iff_packL _ _).mp h2
        rw [h3]; rfl
    | succ j ih =>
      intro hj
      obtain ⟨st, hst, hlen, hn, hcols, F, hF, himg⟩ := ih (by omega)
      have hjl : j < st.1.length := by omega
      have hgetmem : ∀ i < st.1.length, st.1.getD i [] ∈ st.1 := fun i hi => by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      obtain ⟨p, hp, F', hF', hag, hpz⟩ := step_exists (st.1.getD j []) st.2 hn
        (hcols _ (hgetmem j hjl)) F hF (hcovy j (by omega)) (himg j le_rfl)
      obtain ⟨hpc, hpn⟩ := succW_cols (hcols _ (hgetmem j hjl)) hp
      let ch : St K := (st.1 ++ [p.1], p.2)
      have hch : ch ∈ succSt st := by
        unfold succSt
        rw [show st.1.length - 1 = j by omega]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      have hgi : ∀ i ≤ j, ch.1.getD i [] = st.1.getD i [] := fun i hi =>
        List.getD_append _ _ _ _ (by omega)
      have hgl : ch.1.getD (j + 1) [] = p.1 := by
        show (st.1 ++ [p.1]).getD (j + 1) [] = p.1
        rw [List.getD_append_right _ _ _ _ (by omega), hlen]; simp
      have hcolsC : ∀ W' ∈ ch.1, ColsLt W' ch.2 := by
        intro W' hW'
        rcases List.mem_append.mp hW' with h | h
        · intro D hD a ha; exact lt_of_lt_of_le (hcols W' h D hD a ha) hpn
        · rw [List.mem_singleton.mp h]; exact hpc
      have hchlen : ch.1.length = j + 2 := by simp [ch, hlen]
      have hcolsI : ∀ i ≤ j + 1, ∀ D ∈ (ch.1.getD i [] : Multiset (Multiset (Fin K))),
          ∀ a ∈ D, a.val < ch.2 := by
        intro i hi D hD
        have : ch.1.getD i [] ∈ ch.1 := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        exact hcolsC _ this D (Multiset.mem_coe.mp hD)
      have himg' : ∀ i ≤ j + 1, nonunit (Φ (c i)).1.blocks =
          (ch.1.getD i [] : Multiset (Multiset (Fin K))).map (Multiset.map F') := by
        intro i hi
        rcases Nat.lt_or_ge i (j + 1) with h | h
        · rw [hgi i (by omega), himg i (by omega), mapW_agree hag]
          intro D hD a ha
          exact hcols _ (hgetmem i (by omega)) D (Multiset.mem_coe.mp hD) a ha
        · rw [show i = j + 1 by omega, hgl]; exact hpz
      have hok : okAt Cs pidx (j + 1) ch := by
        have hWk : ColsLt (ch.1.getD (j + 1) []) ch.2 := by rw [hgl]; exact hpc
        obtain ⟨exK, hexK, hexKn⟩ := concretize (Cs.getD (j + 1) []) G g (fun _ _ a _ => hg a)
          (c (j + 1)).1 (hcn (j + 1))
        obtain ⟨eyK, heyK, heyKn⟩ := concretize (ch.1.getD (j + 1) []) F' (gOf F' ch.2)
          (fun D hD a ha => gOf_spec hF' a (hWk D hD a ha)) (Φ (c (j + 1))).1 (himg' (j + 1) le_rfl)
        let Ψ := iicRes Φ (c (j + 1))
        let E : {N // N ∈ modelSet (Cs.getD (j + 1) [])} ≃
            {N // N ∈ modelSet (ch.1.getD (j + 1) [])} :=
          exK.symm.trans (Ψ.toEquiv.trans eyK)
        have hE : ∀ a b, PR _ (E a) (E b) ↔ PR _ a b := by
          intro a b
          show Pack (eyK (Ψ (exK.symm a))).1 (eyK (Ψ (exK.symm b))).1 ↔ Pack a.1 b.1
          rw [← heyK, Ψ.le_iff_le, hexK]
          simp
        have hval : ∀ i ≤ j + 1, ∃ a : {N // N ∈ modelSet (Cs.getD (j + 1) [])},
            a.1 = (Cs.getD i [] : Multiset (Multiset (Fin m))) ∧
              (E a).1 = (ch.1.getD i [] : Multiset (Multiset (Fin K))) := by
          intro i hi
          let ai : Set.Iic (c (j + 1)).1 := ⟨(c i).1, hmono i (j + 1) hi hj⟩
          refine ⟨exK ai, mapG_inj hg ((hexKn ai).symm.trans (hcn i)), ?_⟩
          have hEa : E (exK ai) = eyK (Ψ ai) := by simp [E]
          rw [hEa]
          refine mapF_inj hF' (model_cols hWk (eyK (Ψ ai)).2) (hcolsI i hi) ?_
          rw [← heyKn]
          exact himg' i hi
        refine ⟨?_, ?_, ?_⟩
        · have := Fintype.card_congr E
          simpa using this.symm
        · intro i hi
          obtain ⟨a, ha1, ha2⟩ := hval i (by have := List.mem_range.mp hi; omega)
          rw [← ha1, ← ha2, sigAt_eq, sigAt_eq, sig1_map (PR _) (PR _) E hE]
        · by_cases hpk : pidx ≤ j + 1
          · right
            intro hl1
            apply hns
            rw [hzc]
            unfold IsSimple
            rw [himg' pidx hpk, Multiset.card_map, Multiset.coe_card, hl1]
          · left; omega
      have hmemS := (hlev j (by omega)).2 st hst ch hch hok
      exact ⟨ch, hmemS, hchlen, (hlev j (by omega)).1 ch hmemS, hcolsC, F', hF', himg'⟩
  obtain ⟨st, hst, -⟩ := key r le_rfl
  rw [hSr] at hst
  exact List.not_mem_nil hst

end framework


/-! ## The 23 sources of Proposition 6.9 (and 6.8)

Each `SrcNN.main`: every isomorphism from `↓t` (any target) keeps `⟨u²v⟩` simple. -/

namespace Src01

/-- Source `u2v,u3` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 0}, {0, 0, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0, 0}, {0, 0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src01

namespace Src02

/-- Source `u2v,uvw` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 3)) := [{0, 0, 1}, {0, 1, 2}]

abbrev Cs : List (List (Multiset (Fin 3))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 2}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, List.forall_mem_cons.mpr ⟨lev3_4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 3 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 3))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src02

namespace Src03

/-- Source `u2v,u2w2` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 5. -/
abbrev T : List (Multiset (Fin 3)) := [{0, 0, 1}, {0, 0, 2, 2}]

abbrev Cs : List (List (Multiset (Fin 3))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0, 1}, {0, 0, 2}], [{0, 0, 1}, {0, 0, 2, 2}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 1}]], 2)] : List (St 8))

abbrev S5 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 1}]], 2) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4 : LevelOK Cs 2 4 S4 S5 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev4_0, List.forall_mem_cons.mpr ⟨lev4_1, List.forall_mem_cons.mpr ⟨lev4_2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 3 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 3))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 5 [S0, S1, S2, S3, S4, S5] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3, lev4]

end Src03

namespace Src04

/-- Source `u2v,uv3` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 5. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 1, 1, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 1}], [{0, 0, 1}, {0, 1, 1, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}], [{1, 1, 2}, {0, 1, 1}]], 3)] : List (St 8))

abbrev S5 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, List.forall_mem_cons.mpr ⟨lev3_4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}], [{1, 1, 2}, {0, 1, 1}]], 3) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4 : LevelOK Cs 2 4 S4 S5 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev4_0, List.forall_mem_cons.mpr ⟨lev4_1, List.forall_mem_cons.mpr ⟨lev4_2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 5 [S0, S1, S2, S3, S4, S5] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3, lev4]

end Src04

namespace Src05

/-- Source `u2v,u2wa` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 5. -/
abbrev T : List (Multiset (Fin 4)) := [{0, 0, 1}, {0, 0, 2, 3}]

abbrev Cs : List (List (Multiset (Fin 4))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0, 1}, {0, 0, 2}], [{0, 0, 1}, {0, 0, 2, 3}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 1}]], 2)] : List (St 8))

abbrev S5 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 1}]], 2) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4 : LevelOK Cs 2 4 S4 S5 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev4_0, List.forall_mem_cons.mpr ⟨lev4_1, List.forall_mem_cons.mpr ⟨lev4_2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 4 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 4))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 5 [S0, S1, S2, S3, S4, S5] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3, lev4]

end Src05

namespace Src06

/-- Source `u2v,u2,u2` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0}, {0, 0}, {0, 0, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0}, {0, 0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src06

namespace Src07

/-- Source `u2v,u2,uv` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0}, {0, 0, 1}, {0, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src07

namespace Src08

/-- Source `u2v,u2,uv2` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0}, {0, 0, 1}, {0, 1, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src08

namespace Src09

/-- Source `u2v,u2,u2w` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 3)) := [{0, 0}, {0, 0, 1}, {0, 0, 2}]

abbrev Cs : List (List (Multiset (Fin 3))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0}, {0, 0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 3 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 3))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src09

namespace Src10

/-- Source `u2v,u2,u2v` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0}, {0, 0, 1}, {0, 0, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0}, {0, 0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src10

namespace Src11

/-- Source `u2v,uv,uv` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 1}, {0, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0, 1}, {0, 1}], [{0, 0, 1}, {0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, List.forall_mem_cons.mpr ⟨lev3_4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src11

namespace Src12

/-- Source `u2v,uv,uv2` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 1}, {0, 1, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0, 1}, {0, 1}], [{0, 0, 1}, {0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, List.forall_mem_cons.mpr ⟨lev3_4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src12

namespace Src13

/-- Source `u2v,uv,u2w` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 3)) := [{0, 0, 1}, {0, 0, 2}, {0, 1}]

abbrev Cs : List (List (Multiset (Fin 3))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 3 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 3))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src13

namespace Src14

/-- Source `u2v,uv,u2v` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 0, 1}, {0, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src14

namespace Src15

/-- Source `u2v,uv2,uv2` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 1, 1}, {0, 1, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0, 1}, {0, 1}], [{0, 0, 1}, {0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, List.forall_mem_cons.mpr ⟨lev3_4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src15

namespace Src16

/-- Source `u2v,uv2,u2w` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 3)) := [{0, 0, 1}, {0, 0, 2}, {0, 1, 1}]

abbrev Cs : List (List (Multiset (Fin 3))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 3 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 3))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src16

namespace Src17

/-- Source `u2v,uv2,u2v` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 0, 1}, {0, 1, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0, 1}, {0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src17

namespace Src18

/-- Source `u2v,u2w,u2w` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 3)) := [{0, 0, 1}, {0, 0, 2}, {0, 0, 2}]

abbrev Cs : List (List (Multiset (Fin 3))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0}, {0, 0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 3 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 3))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src18

namespace Src19

/-- Source `u2v,u2w,u2v` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 3)) := [{0, 0, 1}, {0, 0, 1}, {0, 0, 2}]

abbrev Cs : List (List (Multiset (Fin 3))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0}, {0, 0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 3 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 3))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src19

namespace Src20

/-- Source `u2v,u2v,u2v` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 0, 1}, {0, 0, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0}, {0, 0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src20

namespace Src21

/-- Source `u2v,u2w,u2a` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 4. -/
abbrev T : List (Multiset (Fin 4)) := [{0, 0, 1}, {0, 0, 2}, {0, 0, 3}]

abbrev Cs : List (List (Multiset (Fin 4))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0}, {0, 0}, {0, 0, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 4 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 4))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 4 [S0, S1, S2, S3, S4] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3]

end Src21

namespace Src22

/-- Source `u2v,uv2,v2` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 5. -/
abbrev T : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 1, 1}, {1, 1}]

abbrev Cs : List (List (Multiset (Fin 2))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 1}], [{0, 0, 1}, {0, 1, 1}, {1, 1}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}], [{1, 1, 2}, {0, 1, 1}]], 3)] : List (St 8))

abbrev S5 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, List.forall_mem_cons.mpr ⟨lev3_4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {1, 1}], [{1, 1, 2}, {0, 1, 1}]], 3) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4 : LevelOK Cs 2 4 S4 S5 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev4_0, List.forall_mem_cons.mpr ⟨lev4_1, List.forall_mem_cons.mpr ⟨lev4_2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 5 [S0, S1, S2, S3, S4, S5] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3, lev4]

end Src22

namespace Src23

/-- Source `u2v,u2w,uw` (colours `u, v, w, a` = `0, 1, 2, 3`); chain to rank 5. -/
abbrev T : List (Multiset (Fin 3)) := [{0, 0, 1}, {0, 0, 2}, {0, 2}]

abbrev Cs : List (List (Multiset (Fin 3))) :=
  [[], [{0, 0}], [{0, 0, 1}], [{0, 0}, {0, 0, 1}], [{0, 0, 1}, {0, 0, 2}], [{0, 0, 1}, {0, 0, 2}, {0, 2}]]

abbrev S0 : List (St 8) :=
  ([([[]], 0)] : List (St 8))

abbrev S1 : List (St 8) :=
  ([([[], [{0, 0}]], 1),
    ([[], [{0, 1}]], 2)] : List (St 8))

abbrev S2 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 1}, {0, 0}]], 2),
    ([[], [{0, 0}], [{1, 2}, {0, 0}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}]], 2),
    ([[], [{0, 1}], [{0, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{1, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 2}, {0, 1}]], 3),
    ([[], [{0, 1}], [{2, 3}, {0, 1}]], 4)] : List (St 8))

abbrev S3 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2),
    ([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2)] : List (St 8))

abbrev S4 : List (St 8) :=
  ([([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3),
    ([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2),
    ([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 1}]], 2)] : List (St 8))

abbrev S5 : List (St 8) :=
  ([] : List (St 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ChainFacts T Cs 2 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0_0 : ∀ c ∈ succSt (([[]], 0) : St 8), okAt Cs 2 1 c → c ∈ S1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev0 : LevelOK Cs 2 0 S0 S1 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev0_0, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_0 : ∀ c ∈ succSt (([[], [{0, 0}]], 1) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1_1 : ∀ c ∈ succSt (([[], [{0, 1}]], 2) : St 8), okAt Cs 2 2 c → c ∈ S2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev1 : LevelOK Cs 2 1 S1 S2 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev1_0, List.forall_mem_cons.mpr ⟨lev1_1, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_2 : ∀ c ∈ succSt (([[], [{0, 0}], [{1, 2}, {0, 0}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_4 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_5 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_6 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_7 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 2}, {0, 1}]], 3) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2_8 : ∀ c ∈ succSt (([[], [{0, 1}], [{2, 3}, {0, 1}]], 4) : St 8), okAt Cs 2 3 c → c ∈ S3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev2 : LevelOK Cs 2 2 S2 S3 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev2_0, List.forall_mem_cons.mpr ⟨lev2_1, List.forall_mem_cons.mpr ⟨lev2_2, List.forall_mem_cons.mpr ⟨lev2_3, List.forall_mem_cons.mpr ⟨lev2_4, List.forall_mem_cons.mpr ⟨lev2_5, List.forall_mem_cons.mpr ⟨lev2_6, List.forall_mem_cons.mpr ⟨lev2_7, List.forall_mem_cons.mpr ⟨lev2_8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_1 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3_3 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}]], 2) : St 8), okAt Cs 2 4 c → c ∈ S4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev3 : LevelOK Cs 2 3 S3 S4 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev3_0, List.forall_mem_cons.mpr ⟨lev3_1, List.forall_mem_cons.mpr ⟨lev3_2, List.forall_mem_cons.mpr ⟨lev3_3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_0 : ∀ c ∈ succSt (([[], [{0, 0}], [{0, 1}, {0, 0}], [{0, 0, 1}, {0, 0}], [{0, 0, 2}, {0, 0, 1}]], 3) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_1 : ∀ c ∈ succSt (([[], [{0, 1}], [{0, 0}, {0, 1}], [{0, 0, 1}, {0, 1}], [{0, 1, 1}, {0, 0, 1}]], 2) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4_2 : ∀ c ∈ succSt (([[], [{0, 1}], [{1, 1}, {0, 1}], [{0, 1, 1}, {0, 1}], [{0, 0, 1}, {0, 1, 1}]], 2) : St 8), okAt Cs 2 5 c → c ∈ S5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lev4 : LevelOK Cs 2 4 S4 S5 :=
  ⟨by decide +kernel, List.forall_mem_cons.mpr ⟨lev4_0, List.forall_mem_cons.mpr ⟨lev4_1, List.forall_mem_cons.mpr ⟨lev4_2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 3 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 3))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 := by
  refine chain_sound (K := 8) T Cs 2 5 [S0, S1, S2, S3, S4, S5] facts (by decide) rfl ?_ rfl G
    (Function.invFun G) (Function.leftInverse_invFun hG) x hx y Φ z (by rw [hz]; simp)
  intro j hj
  interval_cases j
  exacts [lev0, lev1, lev2, lev3, lev4]

end Src23

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.Src01.main
#print axioms OMA.S_oeis_a369713.Src02.main
#print axioms OMA.S_oeis_a369713.Src03.main
#print axioms OMA.S_oeis_a369713.Src04.main
#print axioms OMA.S_oeis_a369713.Src05.main
#print axioms OMA.S_oeis_a369713.Src06.main
#print axioms OMA.S_oeis_a369713.Src07.main
#print axioms OMA.S_oeis_a369713.Src08.main
#print axioms OMA.S_oeis_a369713.Src09.main
#print axioms OMA.S_oeis_a369713.Src10.main
#print axioms OMA.S_oeis_a369713.Src11.main
#print axioms OMA.S_oeis_a369713.Src12.main
#print axioms OMA.S_oeis_a369713.Src13.main
#print axioms OMA.S_oeis_a369713.Src14.main
#print axioms OMA.S_oeis_a369713.Src15.main
#print axioms OMA.S_oeis_a369713.Src16.main
#print axioms OMA.S_oeis_a369713.Src17.main
#print axioms OMA.S_oeis_a369713.Src18.main
#print axioms OMA.S_oeis_a369713.Src19.main
#print axioms OMA.S_oeis_a369713.Src20.main
#print axioms OMA.S_oeis_a369713.Src21.main
#print axioms OMA.S_oeis_a369713.Src22.main
#print axioms OMA.S_oeis_a369713.Src23.main
#print axioms OMA.S_oeis_a369713.chain_sound
