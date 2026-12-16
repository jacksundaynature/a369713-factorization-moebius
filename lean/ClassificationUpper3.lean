import ClassificationUpper2

/-!
# Upper intervals: rigidity for distinct blocks without `a + b = c`

* `rigid`: an isomorphism `[x, 1̂] ≅ [y, 1̂]`, where the blocks of `x` are pairwise different,
  at least three, and no block is the sum of two others, gives a bijection of the blocks that
  carries exactly the proper relations.
* `rigid_cor`: with at least four blocks, the blocks of `y` have the same two properties.
* `ici_iso_of_rel`: conversely (any multiplicities), a bijection of the blocks carrying exactly
  the proper relations gives an isomorphism of the upper intervals.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper3a

variable {α : Type*} [DecidableEq α]

/-- No relation `a + b = c` among distinct blocks. -/
def No21 (W : Multiset (Multiset α)) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a ≠ b → a + b ≠ c

theorem sum_le_sum_of_le' {P Q : Multiset (Multiset α)} (h : P ≤ Q) : P.sum ≤ Q.sum := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

theorem card_lt_add {a b : Multiset α} (hb : b ≠ 0) : a.card < (a + b).card := by
  rw [Multiset.card_add]
  have := Multiset.card_pos.mpr hb
  omega

theorem add_ne_left' {a b : Multiset α} (hb : b ≠ 0) : a + b ≠ a := fun e => by
  have := card_lt_add (a := a) hb
  rw [e] at this
  omega

theorem perm3 (a b c : Multiset α) :
    (a ::ₘ b ::ₘ ({c} : Multiset (Multiset α))) = c ::ₘ a ::ₘ {b} := by
  simp only [← Multiset.singleton_add]
  abel

/-- **K1.** If `Y + {t₁, t₂, a+b} = M + {t₁+t₂, a, b}` and `Y ≠ M`, then `a` or `b` occurs more often
in `Y` than in `M`. -/
theorem k1 {Y M : Multiset (Multiset α)} {t1 t2 a b : Multiset α}
    (E : Y + (t1 ::ₘ t2 ::ₘ {a + b}) = M + ((t1 + t2) ::ₘ a ::ₘ {b}))
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : Y ≠ M) :
    M.count a < Y.count a ∨ M.count b < Y.count b := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have nab : a + b ≠ a := add_ne_left' hb
  have nba : a + b ≠ b := by rw [add_comm]; exact add_ne_left' ha
  suffices key : (t1 ::ₘ t2 ::ₘ ({a + b} : Multiset (Multiset α))) = (t1 + t2) ::ₘ a ::ₘ {b} by
    rw [key] at E
    exact hne (add_right_cancel E)
  have ca := congrArg (Multiset.count a) E
  have cb := congrArg (Multiset.count b) E
  simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton] at ca cb
  by_cases hab : a = b
  · subst hab
    have e1 : a = t1 := by
      by_contra e; simp only [e, nab.symm, if_false, if_true] at ca; split_ifs at ca <;> omega
    have e2 : a = t2 := by
      by_contra e; simp only [e, nab.symm, if_false, if_true] at ca; split_ifs at ca <;> omega
    subst e1; subst e2
    exact perm3 _ _ _
  · have ea : a = t1 ∨ a = t2 := by
      by_contra e
      push Not at e
      simp only [e.1, e.2, if_false, hab, nab.symm, if_true] at ca
      split_ifs at ca <;> omega
    have eb : b = t1 ∨ b = t2 := by
      by_contra e
      push Not at e
      simp only [e.1, e.2, if_false, Ne.symm hab, nba.symm, if_true] at cb
      split_ifs at cb <;> omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · exact absurd rfl hab
    · exact perm3 _ _ _
    · rw [Multiset.cons_swap, add_comm]
      exact perm3 _ _ _
    · exact absurd rfl hab

/-- Two different members of the blocks of a partition of a `Nodup` multiset are disjoint. -/
theorem not_mem_of_ne {W : Multiset (Multiset α)} (hW : W.Nodup) (B : MultisetPartition W)
    {H H' : Multiset (Multiset α)} (hH : H ∈ B.blocks) (hH' : H' ∈ B.blocks) (hne : H ≠ H')
    {v : Multiset α} (hv : v ∈ H) : v ∉ H' := by
  intro hv'
  have hle : H + H' ≤ W := by
    rw [← B.sum_blocks, ← Multiset.cons_erase hH, Multiset.sum_cons]
    exact add_le_add le_rfl (Multiset.le_sum_of_mem ((Multiset.mem_erase_of_ne hne.symm).mpr hH'))
  have := Multiset.nodup_iff_count_le_one.mp (Multiset.nodup_of_le hle hW) v
  rw [Multiset.count_add] at this
  have := Multiset.count_pos.mpr hv
  have := Multiset.count_pos.mpr hv'
  omega

omit [DecidableEq α] in
theorem mem_W {W : Multiset (Multiset α)} (B : MultisetPartition W) {H : Multiset (Multiset α)}
    (hH : H ∈ B.blocks) {v : Multiset α} (hv : v ∈ H) : v ∈ W := by
  rw [← B.sum_blocks]; exact mem_sum_of_mem hH hv

theorem nodup_of_mem {W : Multiset (Multiset α)} (hW : W.Nodup) (B : MultisetPartition W)
    {H : Multiset (Multiset α)} (hH : H ∈ B.blocks) : H.Nodup := by
  apply Multiset.nodup_of_le _ hW
  rw [← B.sum_blocks]; exact Multiset.le_sum_of_mem hH

/-- The equation obtained from one lower cover (split of the group `G = P + Q`). -/
theorem split_eq {W : Multiset (Multiset α)} (A : MultisetPartition W)
    (Y : Multiset (Multiset α))
    (hY : ∀ B : MultisetPartition W, B ⋖ A → ∃ t1 t2 R, B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧
      Y = (t1 + t2) ::ₘ R)
    {G P Q : Multiset (Multiset α)} (hG : G ∈ A.blocks) (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : G = P + Q) :
    ∃ t1 t2 R, P.sum ::ₘ Q.sum ::ₘ (A.blocks.erase G).map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧
      Y + (t1 ::ₘ t2 ::ₘ {P.sum + Q.sum}) =
        A.blocks.map Multiset.sum + ((t1 + t2) ::ₘ P.sum ::ₘ {Q.sum}) := by
  have hA : A.blocks = (P + Q) ::ₘ A.blocks.erase G := by rw [← hPQ, Multiset.cons_erase hG]
  obtain ⟨B, hB, hcov⟩ := exists_cover_of_split A hP hQ hA
  obtain ⟨t1, t2, R, hMB, hYR⟩ := hY B hcov
  rw [hB] at hMB
  simp only [Multiset.map_cons] at hMB
  refine ⟨t1, t2, R, hMB, ?_⟩
  rw [hA, Multiset.map_cons, hYR, Multiset.sum_add]
  calc (t1 + t2) ::ₘ R + (t1 ::ₘ t2 ::ₘ {P.sum + Q.sum})
      = {t1 + t2} + {P.sum + Q.sum} + (t1 ::ₘ t2 ::ₘ R) := by
        simp only [← Multiset.singleton_add]; abel
    _ = {t1 + t2} + {P.sum + Q.sum} +
          (P.sum ::ₘ Q.sum ::ₘ (A.blocks.erase G).map Multiset.sum) := by rw [hMB]
    _ = (P.sum + Q.sum) ::ₘ Multiset.map Multiset.sum (A.blocks.erase G) +
          ((t1 + t2) ::ₘ P.sum ::ₘ {Q.sum}) := by
        simp only [← Multiset.singleton_add]; abel

end upper3a

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper3b

variable {α : Type*} [DecidableEq α]

theorem blocks_nodup {W : Multiset (Multiset α)} (hW : W.Nodup) (B : MultisetPartition W) :
    B.blocks.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro H
  by_contra h
  push Not at h
  have hr : Multiset.replicate 2 H ≤ B.blocks := Multiset.le_count_iff_replicate_le.mp h
  have hle : H + H ≤ W := by
    rw [← B.sum_blocks]
    have := sum_le_sum_of_le' hr
    simpa [Multiset.sum_replicate, two_nsmul] using this
  have hH : H ∈ B.blocks := Multiset.count_pos.mp (by omega)
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero (B.blocks_ne_zero H hH)
  have := Multiset.nodup_iff_count_le_one.mp (Multiset.nodup_of_le hle hW) v
  rw [Multiset.count_add] at this
  have := Multiset.count_pos.mpr hv
  omega

theorem card_sum_eq {β : Type*} (S : Multiset (Multiset β)) :
    S.sum.card = (S.map Multiset.card).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem sum_card_small {β : Type*} (S : Multiset (Multiset β))
    (h : ∀ G ∈ S, 1 ≤ G.card ∧ G.card ≤ 2) :
    (S.map Multiset.card).sum = S.card + (S.filter (fun G => G.card = 2)).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have ih' := ih (fun G hG => h G (Multiset.mem_cons_of_mem hG))
    rw [Multiset.filter_cons]
    split_ifs with h2 <;>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.card_add,
        Multiset.card_singleton, Multiset.card_zero] <;> omega

theorem three_le {β : Type*} [DecidableEq β] {D : Multiset β} {u v w : β} (hu : u ∈ D) (hv : v ∈ D)
    (hw : w ∈ D) (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) : 3 ≤ D.card := by
  have hn : (u ::ₘ v ::ₘ ({w} : Multiset β)).Nodup := by simp [h1, h2, h3]
  have hle := (Multiset.le_iff_subset hn).mpr (by
    intro z hz; simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption)
  simpa using Multiset.card_le_card hle

theorem four_le {β : Type*} [DecidableEq β] {D : Multiset β} {u v w z : β} (hu : u ∈ D) (hv : v ∈ D)
    (hw : w ∈ D) (hz : z ∈ D) (h1 : u ≠ v) (h2 : u ≠ w) (h3 : u ≠ z) (h4 : v ≠ w) (h5 : v ≠ z)
    (h6 : w ≠ z) : 4 ≤ D.card := by
  have hn : (u ::ₘ v ::ₘ w ::ₘ ({z} : Multiset β)).Nodup := by simp [h1, h2, h3, h4, h5, h6]
  have hle := (Multiset.le_iff_subset hn).mpr (by
    intro y hy; simp only [Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption)
  simpa using Multiset.card_le_card hle

theorem mem_sub_of_lt {β : Type*} [DecidableEq β] {Y M : Multiset β} {v : β}
    (h : M.count v < Y.count v) : v ∈ Y - M := by
  rw [← Multiset.count_pos, Multiset.count_sub]; omega

/-- **Lemma 5 (core, multiset form).** `W` without repetition and without relations `a + b = c`.
If `Y` is obtained by one merge from the group sums of every lower cover of `A` (rank `≥ 2`),
then `Y` is the multiset of group sums of `A`. -/
theorem h5_core {W : Multiset (Multiset α)} (hW : W.Nodup) (h0 : ∀ w ∈ W, w ≠ 0) (h21 : No21 W)
    (A : MultisetPartition W) (hrk : A.blocks.card + 2 ≤ W.card) (Y : Multiset (Multiset α))
    (hY : ∀ B : MultisetPartition W, B ⋖ A → ∃ t1 t2 R, B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧
      Y = (t1 + t2) ::ₘ R) :
    Y = A.blocks.map Multiset.sum := by
  by_contra hne
  set M := A.blocks.map Multiset.sum with hM
  have memW : ∀ G ∈ A.blocks, ∀ v ∈ G, v ∈ W := fun G hG v hv => mem_W A hG hv
  have sne : ∀ G ∈ A.blocks, ∀ P, P ≠ 0 → P ≤ G → P.sum ≠ 0 := fun G hG P hP hPG =>
    sum_ne_zero_of_ne_zero (fun D hD => h0 D (memW G hG D (Multiset.mem_of_le hPG hD))) hP
  have key : ∀ G ∈ A.blocks, ∀ P Q, P ≠ 0 → Q ≠ 0 → G = P + Q → ∃ t1 t2 R,
      (P.sum ::ₘ Q.sum ::ₘ (A.blocks.erase G).map Multiset.sum = t1 ::ₘ t2 ::ₘ R) ∧
      (M.count P.sum < Y.count P.sum ∨ M.count Q.sum < Y.count Q.sum) ∧
      Y - M ≤ (t1 + t2) ::ₘ P.sum ::ₘ {Q.sum} ∧
      Y + (t1 ::ₘ t2 ::ₘ {P.sum + Q.sum}) = M + ((t1 + t2) ::ₘ P.sum ::ₘ {Q.sum}) := by
    intro G hG P Q hP hQ hPQ
    obtain ⟨t1, t2, R, hMB, E⟩ := split_eq A Y hY hG hP hQ hPQ
    refine ⟨t1, t2, R, hMB, k1 E (sne G hG P hP (by rw [hPQ]; exact le_add_right le_rfl))
      (sne G hG Q hQ (by rw [hPQ]; exact le_add_left le_rfl)) hne, ?_, E⟩
    rw [tsub_le_iff_left, ← E]
    exact le_add_right le_rfl
  by_cases hbig : ∃ G ∈ A.blocks, 3 ≤ G.card
  · -- a group with at least three elements
    obtain ⟨G, hG, h3⟩ := hbig
    have hGn := nodup_of_mem hW A hG
    obtain ⟨g1, hg1⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
    obtain ⟨G1, hG1⟩ := Multiset.exists_cons_of_mem hg1
    have c1 : 2 ≤ G1.card := by rw [hG1, Multiset.card_cons] at h3; omega
    obtain ⟨g2, hg2⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G1.card by omega)
    obtain ⟨G2, hG2⟩ := Multiset.exists_cons_of_mem hg2
    have c2 : 1 ≤ G2.card := by rw [hG2, Multiset.card_cons] at c1; omega
    obtain ⟨g3, hg3⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G2.card by omega)
    obtain ⟨G3, hG3⟩ := Multiset.exists_cons_of_mem hg3
    have hGe : G = g1 ::ₘ g2 ::ₘ g3 ::ₘ G3 := by rw [hG1, hG2, hG3]
    have hn := hGn
    rw [hGe] at hn
    simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
    have n12 : g1 ≠ g2 := hn.1.1
    have n13 : g1 ≠ g3 := hn.1.2.1
    have n23 : g2 ≠ g3 := hn.2.1.1
    have mG : ∀ v, v ∈ g1 ::ₘ g2 ::ₘ g3 ::ₘ G3 → v ≠ 0 := fun v hv =>
      h0 v (memW G hG v (by rw [hGe]; exact hv))
    have p1 : 0 < g1.card := Multiset.card_pos.mpr (mG g1 (by simp))
    have p2 : 0 < g2.card := Multiset.card_pos.mpr (mG g2 (by simp))
    have p3 : 0 < g3.card := Multiset.card_pos.mpr (mG g3 (by simp))
    set c := G3.sum
    set b1 := g2 + (g3 + c)
    set b2 := g1 + (g3 + c)
    set b3 := g1 + (g2 + c)
    obtain ⟨t1, t2, R1, -, x1, le1, -⟩ := key G hG {g1} (g2 ::ₘ g3 ::ₘ G3) (by simp) (by simp)
      (by rw [hGe]; simp only [← Multiset.singleton_add]; try abel)
    obtain ⟨u1, u2, R2, -, x2, le2, -⟩ := key G hG {g2} (g1 ::ₘ g3 ::ₘ G3) (by simp) (by simp)
      (by rw [hGe]; simp only [← Multiset.singleton_add]; try abel)
    obtain ⟨v1, v2, R3, -, x3, le3, -⟩ := key G hG {g3} (g1 ::ₘ g2 ::ₘ G3) (by simp) (by simp)
      (by rw [hGe]; simp only [← Multiset.singleton_add]; try abel)
    simp only [Multiset.sum_singleton, Multiset.sum_cons] at x1 x2 x3 le1 le2 le3
    have cb1 : b1.card = g2.card + g3.card + c.card := by simp [b1]; omega
    have cb2 : b2.card = g1.card + g3.card + c.card := by simp [b2]; omega
    have cb3 : b3.card = g1.card + g2.card + c.card := by simp [b3]; omega
    have s12 : g1 + b1 = g2 + b2 := by simp only [b1, b2]; abel
    have s13 : g1 + b1 = g3 + b3 := by simp only [b1, b3]; abel
    have s23 : g2 + b2 = g3 + b3 := by simp only [b2, b3]; abel
    have ne_card : ∀ u w : Multiset α, u.card ≠ w.card → u ≠ w := fun u w h e => h (by rw [e])
    have q1 : g1 ≠ b2 := ne_card _ _ (by omega)
    have q2 : b1 ≠ g2 := ne_card _ _ (by omega)
    have q3 : b1 ≠ b2 := fun e => n12 (add_right_cancel (by rw [s12, e]))
    have q4 : g1 ≠ b3 := ne_card _ _ (by omega)
    have q5 : b1 ≠ g3 := ne_card _ _ (by omega)
    have q6 : b1 ≠ b3 := fun e => n13 (add_right_cancel (by rw [s13, e]))
    have q7 : g2 ≠ b3 := ne_card _ _ (by omega)
    have q8 : b2 ≠ g3 := ne_card _ _ (by omega)
    have q9 : b2 ≠ b3 := fun e => n23 (add_right_cancel (by rw [s23, e]))
    set D := Y - M
    have hD3 : 3 ≤ D.card := by
      rcases x1 with h1 | h1 <;> rcases x2 with h2 | h2 <;> rcases x3 with h3 | h3 <;>
        exact three_le (mem_sub_of_lt h1) (mem_sub_of_lt h2) (mem_sub_of_lt h3)
          (by assumption) (by assumption) (by assumption)
    have e1 := Multiset.eq_of_le_of_card_le le1 (by simp; omega)
    have e2 := Multiset.eq_of_le_of_card_le le2 (by simp; omega)
    have e3 := Multiset.eq_of_le_of_card_le le3 (by simp; omega)
    have m1 : g1 ∈ D := by rw [e1]; simp [b1, c]
    have m2 : g2 ∈ D := by rw [e2]; simp [b2, c]
    have m3 : g3 ∈ D := by rw [e3]; simp [b3, c]
    have mb1 : b1 ∈ D := by rw [e1]; simp [b1, c]
    have mb2 : b2 ∈ D := by rw [e2]; simp [b2, c]
    have hD : D.card = 3 := by rw [e1]; simp
    have hb1 : b1 = g1 := by
      by_contra h
      have := four_le m1 m2 m3 mb1 n12 n13 (Ne.symm h) n23 (Ne.symm q2) (Ne.symm q5)
      omega
    have hb2 : b2 = g2 := by
      by_contra h
      have := four_le m1 m2 m3 mb2 n12 n13 q1 n23 (Ne.symm h) (Ne.symm q8)
      omega
    have := congrArg Multiset.card hb1
    have := congrArg Multiset.card hb2
    omega
  · push Not at hbig
    have hsmall : ∀ G ∈ A.blocks, 1 ≤ G.card ∧ G.card ≤ 2 := fun G hG =>
      ⟨Multiset.card_pos.mpr (A.blocks_ne_zero G hG), by have := hbig G hG; omega⟩
    set F := A.blocks.filter (fun G => G.card = 2) with hF
    have hFc : 2 ≤ F.card := by
      have h1 := card_sum_eq A.blocks
      rw [A.sum_blocks, sum_card_small A.blocks hsmall, ← hF] at h1
      omega
    have hFn : F.Nodup := Multiset.Nodup.filter _ (blocks_nodup hW A)
    have memF : ∀ P ∈ F, P ∈ A.blocks ∧ P.card = 2 := fun P hP => Multiset.mem_filter.mp hP
    obtain ⟨P1, hP1F⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < F.card by omega)
    have hcF : 0 < (F.erase P1).card := by
      rw [Multiset.card_erase_of_mem hP1F, Nat.pred_eq_sub_one]; omega
    obtain ⟨P2, hP2F'⟩ := Multiset.card_pos_iff_exists_mem.mp hcF
    obtain ⟨hne12, hP2F⟩ := (hFn.mem_erase_iff).mp hP2F'
    obtain ⟨hP1, c1⟩ := memF P1 hP1F
    obtain ⟨hP2, c2⟩ := memF P2 hP2F
    -- splitting a pair gives a block with surplus
    have pairK : ∀ P ∈ A.blocks, P.card = 2 → ∃ v ∈ P, M.count v < Y.count v := by
      intro P hP cP
      obtain ⟨g, h, rfl⟩ := Multiset.card_eq_two.mp cP
      obtain ⟨-, -, -, -, x, -, -⟩ := key _ hP {g} {h} (by simp) (by simp) (by simp)
      simp only [Multiset.sum_singleton] at x
      rcases x with x | x
      · exact ⟨g, by simp, x⟩
      · exact ⟨h, by simp, x⟩
    -- the value of a group with at most two elements is not a block of another pair
    have sum_ne : ∀ H ∈ A.blocks, ∀ P ∈ A.blocks, P.card = 2 → ∀ v ∈ P, H.sum ≠ v := by
      intro H hH P hP cP v hv e
      by_cases hHP : H = P
      · subst hHP
        obtain ⟨p, q, rfl⟩ := Multiset.card_eq_two.mp cP
        have hp0 : p ≠ 0 := h0 p (memW _ hH p (by simp))
        have hq0 : q ≠ 0 := h0 q (memW _ hH q (by simp))
        have := congrArg Multiset.card e
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
          Multiset.card_add] at this
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hv
        have := Multiset.card_pos.mpr hp0
        have := Multiset.card_pos.mpr hq0
        rcases hv with rfl | rfl <;> omega
      · have hvH : v ∉ H := not_mem_of_ne hW A hP hH (Ne.symm hHP) hv
        rcases hsmall H hH with ⟨hc1, hc2⟩
        rcases (show H.card = 1 ∨ H.card = 2 by omega) with c | c
        · obtain ⟨w, rfl⟩ := Multiset.card_eq_one.mp c
          simp only [Multiset.sum_singleton] at e
          subst e; simp at hvH
        · obtain ⟨p, q, rfl⟩ := Multiset.card_eq_two.mp c
          have hpq : p ≠ q := by
            have := nodup_of_mem hW A hH
            simpa using this
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at e
          exact h21 p (memW _ hH p (by simp)) q (memW _ hH q (by simp)) v (memW P hP v hv) hpq e
    -- the merged value of the split of `P1`
    obtain ⟨g1, h1, hP1e⟩ := Multiset.card_eq_two.mp c1
    have hgh : g1 ≠ h1 := by
      have := nodup_of_mem hW A hP1; rw [hP1e] at this; simpa using this
    have hP1s : P1 = {g1} + {h1} := by rw [hP1e]; simp [Multiset.singleton_add]
    obtain ⟨t1, t2, R, hMB, -, -, E1⟩ := key P1 hP1 {g1} {h1} (by simp) (by simp) hP1s
    simp only [Multiset.sum_singleton] at hMB E1
    have tv : ∀ P ∈ A.blocks, P ≠ P1 → P.card = 2 → ∀ v ∈ P, M.count v < Y.count v →
        t1 + t2 = v := by
      intro P hP hPP cP v hv hlt
      have g1m : g1 ∈ P1 := by rw [hP1e]; simp
      have h1m : h1 ∈ P1 := by rw [hP1e]; simp
      have ng : v ≠ g1 := fun e => not_mem_of_ne hW A hP1 hP (Ne.symm hPP) g1m (e ▸ hv)
      have nh : v ≠ h1 := fun e => not_mem_of_ne hW A hP1 hP (Ne.symm hPP) h1m (e ▸ hv)
      have ngh : v ≠ g1 + h1 := fun e =>
        h21 g1 (memW _ hP1 g1 g1m) h1 (memW _ hP1 h1 h1m) v (memW P hP v hv) hgh e.symm
      have nt : ∀ t ∈ t1 ::ₘ t2 ::ₘ R, v ≠ t := by
        intro t ht e
        rw [← hMB] at ht
        simp only [Multiset.mem_cons, Multiset.mem_map] at ht
        rcases ht with rfl | rfl | ⟨H, hH, rfl⟩
        · exact ng e
        · exact nh e
        · exact sum_ne H (Multiset.mem_of_mem_erase hH) P hP cP v hv e.symm
      have nt1 := nt t1 (by simp)
      have nt2 := nt t2 (by simp)
      have cv := congrArg (Multiset.count v) E1
      simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton, nt1, nt2,
        ngh, ng, nh, if_false] at cv
      by_contra hc
      simp only [Ne.symm hc, if_false] at cv
      omega
    obtain ⟨v, hv2, hlt⟩ := pairK P2 hP2 c2
    have htv := tv P2 hP2 hne12 c2 v hv2 hlt
    -- the two merged groups
    set L : Multiset (Multiset (Multiset α)) := {g1} ::ₘ {h1} ::ₘ A.blocks.erase P1 with hL
    have hLmap : L.map Multiset.sum = t1 ::ₘ t2 ::ₘ R := by
      rw [← hMB, hL]; simp only [Multiset.map_cons, Multiset.sum_singleton]
    have hLsum : L.sum = W := by
      have hs : A.blocks.sum = ({g1} + {h1}) + (A.blocks.erase P1).sum := by
        rw [← hP1s, ← Multiset.sum_cons, Multiset.cons_erase hP1]
      rw [← A.sum_blocks, hs, hL]
      simp only [Multiset.sum_cons, add_assoc]
    obtain ⟨H1, hH1, eH1, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hLmap
    obtain ⟨H2, hH2, eH2, -⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hrest
    have hHH : H1 + H2 ≤ W := by
      have hLe : L = H1 ::ₘ H2 ::ₘ (L.erase H1).erase H2 := by
        rw [Multiset.cons_erase hH2, Multiset.cons_erase hH1]
      rw [← hLsum, hLe, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc]
      exact le_add_right le_rfl
    have hHn := Multiset.nodup_of_le hHH hW
    have memL : ∀ H ∈ L, (H.card = 1) ∨ (H ∈ A.blocks ∧ H ≠ P1 ∧ H.card = 2) := by
      intro H hH
      simp only [hL, Multiset.mem_cons] at hH
      rcases hH with rfl | rfl | hH
      · simp
      · simp
      · have hHA := Multiset.mem_of_mem_erase hH
        have hHP : H ≠ P1 := ((blocks_nodup hW A).mem_erase_iff.mp hH).1
        rcases hsmall H hHA with ⟨a, b⟩
        rcases (show H.card = 1 ∨ H.card = 2 by omega) with c | c
        · exact Or.inl c
        · exact Or.inr ⟨hHA, hHP, c⟩
    have hH2L : H2 ∈ L := Multiset.mem_of_mem_erase hH2
    have vW : v ∈ W := memW P2 hP2 v hv2
    -- a pair among the merged groups is impossible
    have no_pair : ∀ H ∈ A.blocks, H ≠ P1 → H.card = 2 → ∀ t, H.sum + t = v → False := by
      intro H hH hHP cH t e
      by_cases hH2 : H = P2
      · subst hH2
        obtain ⟨p, q, hpq⟩ := Multiset.card_eq_two.mp cH
        rw [hpq] at hv2
        have hp0 : p ≠ 0 := h0 p (memW _ hH p (by rw [hpq]; simp))
        have hq0 : q ≠ 0 := h0 q (memW _ hH q (by rw [hpq]; simp))
        have := congrArg Multiset.card e
        rw [hpq] at this
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
          Multiset.card_add] at this
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hv2
        have := Multiset.card_pos.mpr hp0
        have := Multiset.card_pos.mpr hq0
        rcases hv2 with rfl | rfl <;> omega
      · obtain ⟨v', hv', hlt'⟩ := pairK H hH cH
        have := tv H hH hHP cH v' hv' hlt'
        rw [htv] at this
        subst this
        exact not_mem_of_ne hW A hP2 hH (Ne.symm hH2) hv2 hv'
    rcases memL H1 hH1 with d1 | ⟨hA1, hP11, d1⟩
    · rcases memL H2 hH2L with d2 | ⟨hA2, hP12, d2⟩
      · obtain ⟨w1, rfl⟩ := Multiset.card_eq_one.mp d1
        obtain ⟨w2, rfl⟩ := Multiset.card_eq_one.mp d2
        simp only [Multiset.sum_singleton] at eH1 eH2
        have hw : w1 ≠ w2 := by simpa using hHn
        exact h21 w1 (Multiset.mem_of_le hHH (by simp)) w2 (Multiset.mem_of_le hHH (by simp))
          v vW hw (by rw [eH1, eH2, htv])
      · exact no_pair H2 hA2 hP12 d2 t1 (by rw [eH2, add_comm, htv])
    · exact no_pair H1 hA1 hP11 d1 t2 (by rw [eH1, htv])

end upper3b

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper3c

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The rank in an upper interval. -/
def fI (x : MultisetPartition s) : Set.Ici x → ℕ := fun y => x.blocks.card - y.1.blocks.card

theorem covBy_ici_iff (x : MultisetPartition s) (a b : Set.Ici x) : a ⋖ b ↔ a.1 ⋖ b.1 := by
  constructor
  · intro h
    refine ⟨h.1, fun c h1 h2 => h.2 (c := ⟨c, le_trans a.2 h1.le⟩) h1 h2⟩
  · intro h
    exact ⟨h.1, fun c h1 h2 => h.2 h1 h2⟩

theorem fI_cov (x : MultisetPartition s) : ∀ a b : Set.Ici x, a ⋖ b → fI x b = fI x a + 1 := by
  intro a b h
  have hamb := (covBy_ici_iff x a b).mp h
  have h1 := ((covBy_iff_card _ _).mp hamb).2
  have h2 := card_le_of_le (show x ≤ a.1 from a.2)
  simp only [fI]
  omega

theorem fI_ex (x : MultisetPartition s) : ∀ b : Set.Ici x, fI x b ≠ 0 → ∃ a, a ⋖ b := by
  intro b hb
  obtain ⟨P, hP⟩ := upMap_surjective x b
  have hPb : P.blocks.card = b.1.blocks.card := by
    rw [← hP]; exact (rk_upFun x P).symm
  have hrk : rk P ≠ 0 := by
    unfold rk; simp only [fI] at hb; omega
  obtain ⟨P', hP'⟩ := rk_ne_zero hrk
  have hamb : (upMap x P').1 ⋖ (upMap x P).1 := by
    rw [covBy_iff_card]
    refine ⟨(upMap x).monotone hP'.le, ?_⟩
    show (upFun x P').blocks.card = (upFun x P).blocks.card + 1
    rw [rk_upFun, rk_upFun]
    exact ((covBy_iff_card _ _).mp hP').2
  refine ⟨upMap x P', ?_⟩
  rw [← hP]
  exact (covBy_ici_iff x _ _).mpr hamb

theorem fI_iso (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∀ p, fI y (Φ p) = fI x p :=
  rank_iso _ _ (fI_cov x) (fI_ex x) (fI_cov y) (fI_ex y) Φ

theorem ne_zero_of_card (x : MultisetPartition s) (h : 1 ≤ x.blocks.card) : s ≠ 0 := by
  intro h0
  subst h0
  have := eq_zero_of_sum_eq_zero x.blocks_ne_zero x.sum_blocks
  rw [this] at h
  simp at h

theorem card_le_of_ici_iso (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (hk : 2 ≤ x.blocks.card) :
    t ≠ 0 ∧ x.blocks.card = y.blocks.card := by
  have hs := ne_zero_of_card x (by omega)
  let xtop : Set.Ici x := ⟨oneBlock s hs, le_oneBlock hs x⟩
  have ht : t ≠ 0 := by
    intro h0
    subst h0
    have e := subsingleton_zero (Φ ⟨x, Set.mem_Ici.mpr le_rfl⟩).1 (Φ xtop).1
    have e2 := congrArg (fun y : Set.Ici x => y.1.blocks.card) (Φ.injective (Subtype.ext e))
    simp only [xtop, oneBlock, Multiset.card_singleton] at e2
    omega
  refine ⟨ht, ?_⟩
  let ytop : Set.Ici y := ⟨oneBlock t ht, le_oneBlock ht y⟩
  have htop : Φ xtop = ytop := by
    apply le_antisymm
    · exact le_oneBlock ht _
    · have := Φ.monotone (show Φ.symm ytop ≤ xtop from le_oneBlock hs _)
      rwa [OrderIso.apply_symm_apply] at this
  have := fI_iso x y Φ xtop
  rw [htop] at this
  simp only [fI, xtop, ytop, oneBlock, Multiset.card_singleton] at this
  have hT : 1 ≤ y.blocks.card := by
    rcases Nat.eq_zero_or_pos y.blocks.card with h0 | h0
    · exfalso; apply ht
      rw [← y.sum_blocks, Multiset.card_eq_zero.mp h0]; simp
    · exact h0
  omega

/-- The number of atoms of an upper interval. -/
theorem atoms_ici_eq (x : MultisetPartition s) :
    Nat.card {z : Set.Ici x // Nonempty (Set.Iic z ≃o Fin (1 + 1))} =
      (cnt 2 x.blocks).card + (cnt 1 x.blocks).card.choose 2 := by
  have h1 := chain_count x.blocks (m := 1) le_rfl
  rw [filter_const_card, if_neg (by omega), Nat.mul_one] at h1
  have h2 := atoms_le x
  have h3 := card_le_of_oneAtom x (Fin (1 + 1)) (oneAtom_fin _)
  omega

theorem cnt2_nodup {γ : Type*} [DecidableEq γ] {u : Multiset γ} (hu : u.Nodup) : cnt 2 u = ∅ := by
  apply Finset.filter_false_of_mem
  intro g _ hg
  have := Multiset.nodup_iff_count_le_one.mp hu g
  omega

theorem cnt1_card_nodup {γ : Type*} [DecidableEq γ] {u : Multiset γ} (hu : u.Nodup) :
    (cnt 1 u).card = u.card := by
  have : cnt 1 u = u.toFinset := by
    apply Finset.filter_true_of_mem
    intro g hg
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hg)
  rw [this, Multiset.toFinset_card_of_nodup hu]

/-- If `x.blocks` has no repetition and at least three blocks, an isomorphic upper interval has
blocks without repetition (atom count, as in Theorem 2.7). -/
theorem nodup_of_ici_iso (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (hn : x.blocks.Nodup) (hk3 : 3 ≤ x.blocks.card) :
    y.blocks.Nodup := by
  obtain ⟨-, hcard⟩ := card_le_of_ici_iso x y Φ (by omega)
  set W := x.blocks with hWdef
  set T := y.blocks with hTdef
  set k := W.card with hkdef
  have hat := card_iic_congr (Q := Fin (1 + 1)) Φ
  rw [atoms_ici_eq x, atoms_ici_eq y, ← hWdef, ← hTdef, cnt2_nodup hn, cnt1_card_nodup hn] at hat
  simp only [Finset.card_empty, zero_add] at hat
  rw [← hkdef] at hat
  have sT := card_eq_sum_cnt T (K := k + 4) (by omega)
  rw [sum_range_four] at sT
  simp only [zero_add, Nat.reduceAdd] at sT
  have restT : ∀ i ∈ Finset.range k, (cnt (i + 4 + 1) T).card ≤ (cnt 2 T).card :=
    fun i _ => cnt_card_anti T 2 (i + 4 + 1) (by omega)
  have zT : (cnt 2 T).card = 0 → (cnt 1 T).card = k := by
    intro h0
    have h3 := cnt_card_anti T 2 3 (by omega)
    have h4 := cnt_card_anti T 2 4 (by omega)
    have hz : ∑ i ∈ Finset.range k, (cnt (i + 4 + 1) T).card = 0 :=
      Finset.sum_eq_zero (fun i hi => by have := restT i hi; omega)
    omega
  have h3 := cnt_card_anti T 2 3 (by omega)
  have h4 := cnt_card_anti T 2 4 (by omega)
  obtain ⟨-, e2⟩ := rd_eq (k := k) (r := k) (d := 0) (by omega) (by omega)
    (cnt_card_anti T 1 2 (by omega)) (by omega) (by omega) (fun _ => rfl) zT (by omega)
  rw [Multiset.nodup_iff_count_le_one]
  intro g
  by_contra hg
  have : g ∈ cnt 2 T := (mem_cnt (by omega)).mpr (by omega)
  have := Finset.card_pos.mpr ⟨g, this⟩
  omega

end upper3c

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper3d

variable {α : Type*} [DecidableEq α]

/-- `M` arises from `N` by merging two entries. -/
def Mrg (N M : Multiset (Multiset α)) : Prop :=
  ∃ A B R, N = A ::ₘ B ::ₘ R ∧ M = (A + B) ::ₘ R

/-- `M` arises from `W` by merging the pair `a, b` and then two more entries. -/
def PB (W M : Multiset (Multiset α)) (a b : Multiset α) : Prop :=
  ∃ X, W = a ::ₘ b ::ₘ X ∧ Mrg ((a + b) ::ₘ X) M

theorem PB.swap {W M : Multiset (Multiset α)} {a b : Multiset α} (h : PB W M a b) : PB W M b a := by
  obtain ⟨X, hW, hM⟩ := h
  exact ⟨X, by rw [hW, Multiset.cons_swap], by rw [add_comm]; exact hM⟩

theorem PB.mem_left {W M : Multiset (Multiset α)} {a b : Multiset α} (h : PB W M a b) : a ∈ W := by
  obtain ⟨X, hW, -⟩ := h
  rw [hW]; exact Multiset.mem_cons_self _ _

theorem PB.mem_right {W M : Multiset (Multiset α)} {a b : Multiset α} (h : PB W M a b) : b ∈ W :=
  h.swap.mem_left

theorem PB.ne {W M : Multiset (Multiset α)} {a b : Multiset α} (hW : W.Nodup) (h : PB W M a b) :
    a ≠ b := by
  obtain ⟨X, hWe, -⟩ := h
  rw [hWe] at hW
  intro e
  rw [e] at hW
  simp at hW

/-- The two shapes of a rank-two merge above a pair. -/
theorem sl {M X : Multiset (Multiset α)} {a b : Multiset α} (h : Mrg ((a + b) ::ₘ X) M) :
    (∃ r R, X = r ::ₘ R ∧ M = (a + b + r) ::ₘ R) ∨
      (∃ r t R, X = r ::ₘ t ::ₘ R ∧ M = (a + b) ::ₘ (r + t) ::ₘ R) := by
  obtain ⟨A, B, R, hN, hM⟩ := h
  rcases Multiset.cons_eq_cons.mp hN with ⟨h1, h2⟩ | ⟨-, cs, h2, h3⟩
  · exact Or.inl ⟨B, R, h2, by rw [hM, h1]⟩
  · rcases Multiset.cons_eq_cons.mp h3 with ⟨h4, h5⟩ | ⟨-, cs', h5, h6⟩
    · exact Or.inl ⟨A, cs, h2, by rw [hM, h4, h5, add_comm A]⟩
    · exact Or.inr ⟨A, B, cs', by rw [h2, h6], by rw [hM, h5, Multiset.cons_swap]⟩

theorem outT {W R M : Multiset (Multiset α)} {a b r : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (hWe : W = a ::ₘ b ::ₘ r ::ₘ R) (hM : M = (a + b + r) ::ₘ R) :
    (a ∉ M ∧ b ∉ M ∧ r ∉ M) ∧ ∀ v ∈ W, v ∉ M → v = a ∨ v = b ∨ v = r := by
  have hn := hW
  rw [hWe] at hn
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  obtain ⟨⟨-, -, haR⟩, ⟨-, hbR⟩, hrR, -⟩ := hn
  have pa : 0 < a.card := Multiset.card_pos.mpr (h0 a (by rw [hWe]; simp))
  have pb : 0 < b.card := Multiset.card_pos.mpr (h0 b (by rw [hWe]; simp))
  have pr : 0 < r.card := Multiset.card_pos.mpr (h0 r (by rw [hWe]; simp))
  have big : ∀ v, v.card < (a + b + r).card → v ∉ R → v ∉ M := by
    intro v hv hvR hvM
    rw [hM, Multiset.mem_cons] at hvM
    rcases hvM with h | h
    · rw [h] at hv; omega
    · exact hvR h
  have cc : (a + b + r).card = a.card + b.card + r.card := by
    rw [Multiset.card_add, Multiset.card_add]
  refine ⟨⟨big a (by omega) haR, big b (by omega) hbR, big r (by omega) hrR⟩, ?_⟩
  intro v hv hvM
  rw [hWe] at hv
  simp only [Multiset.mem_cons] at hv
  rcases hv with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd (by rw [hM]; exact Multiset.mem_cons_of_mem h) hvM

theorem outD {W R M : Multiset (Multiset α)} {a b r t : Multiset α} (hW : W.Nodup)
    (h21 : No21 W) (hWe : W = a ::ₘ b ::ₘ r ::ₘ t ::ₘ R)
    (hM : M = (a + b) ::ₘ (r + t) ::ₘ R) :
    (a ∉ M ∧ b ∉ M ∧ r ∉ M ∧ t ∉ M) ∧ (∀ v ∈ W, v ∉ M → v = a ∨ v = b ∨ v = r ∨ v = t) ∧
      ∀ w ∈ M, w = a + b ∨ w = r + t ∨ w ∈ W := by
  have hn := hW
  rw [hWe] at hn
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  obtain ⟨⟨hab, -, -, haR⟩, ⟨-, -, hbR⟩, ⟨hrt, hrR⟩, htR, -⟩ := hn
  have mem : ∀ v, v = a ∨ v = b ∨ v = r ∨ v = t ∨ v ∈ R → v ∈ W := by
    intro v hv; rw [hWe]; simp only [Multiset.mem_cons]; exact hv
  have ma := mem a (Or.inl rfl)
  have mb := mem b (Or.inr (Or.inl rfl))
  have mr := mem r (Or.inr (Or.inr (Or.inl rfl)))
  have mt := mem t (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have out : ∀ v ∈ W, v ∉ R → v ∉ M := by
    intro v hv hvR hvM
    rw [hM] at hvM
    simp only [Multiset.mem_cons] at hvM
    rcases hvM with h | h | h
    · exact h21 a ma b mb v hv hab h.symm
    · exact h21 r mr t mt v hv hrt h.symm
    · exact hvR h
  refine ⟨⟨out a ma haR, out b mb hbR, out r mr hrR, out t mt htR⟩, ?_, ?_⟩
  · intro v hv hvM
    have hv' := hv
    rw [hWe] at hv'
    simp only [Multiset.mem_cons] at hv'
    rcases hv' with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (by rw [hM]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)) hvM
  · intro w hw
    rw [hM] at hw
    simp only [Multiset.mem_cons] at hw
    rcases hw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (mem w (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem nodup4 {W R : Multiset (Multiset α)} {a b r t : Multiset α} (hW : W.Nodup)
    (hWe : W = a ::ₘ b ::ₘ r ::ₘ t ::ₘ R) :
    a ≠ b ∧ a ≠ r ∧ a ≠ t ∧ b ≠ r ∧ b ≠ t ∧ r ≠ t := by
  have hn := hW
  rw [hWe] at hn
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  obtain ⟨⟨hab, har, hat, -⟩, ⟨hbr, hbt, -⟩, ⟨hrt, -⟩, -, -⟩ := hn
  exact ⟨hab, har, hat, hbr, hbt, hrt⟩

theorem pairOut {W M : Multiset (Multiset α)} {a b : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (h21 : No21 W) (h : PB W M a b) : a ∉ M ∧ b ∉ M := by
  obtain ⟨X, hWe, hM⟩ := h
  rcases sl hM with ⟨r, R, hX, hM'⟩ | ⟨r, t, R, hX, hM'⟩
  · rw [hX] at hWe
    have := (outT hW h0 hWe hM').1
    exact ⟨this.1, this.2.1⟩
  · rw [hX] at hWe
    have := (outD hW h21 hWe hM').1
    exact ⟨this.1, this.2.1⟩

theorem add_cancel_cases {p q a b : Multiset α} (h : p + q = a + b) :
    (p = a → q = b) ∧ (p = b → q = a) ∧ (q = a → p = b) ∧ (q = b → p = a) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e] at h; exact add_left_cancel h
  · rw [e, add_comm a b] at h; exact add_left_cancel h
  · rw [e, add_comm a b] at h; exact add_right_cancel h
  · rw [e] at h; exact add_right_cancel h

theorem pc {a b r t p q : Multiset α} (hab : a ≠ b) (har : a ≠ r) (hat : a ≠ t) (hbr : b ≠ r)
    (hbt : b ≠ t) (hrt : r ≠ t) (hp : p = a ∨ p = b ∨ p = r ∨ p = t)
    (hq : q = a ∨ q = b ∨ q = r ∨ q = t) (hpq : p ≠ q) (hs : p + q = a + b ∨ p + q = r + t) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨ (p = r ∧ q = t) ∨ (p = t ∧ q = r) := by
  have hba := hab.symm
  have hra := har.symm
  have hta := hat.symm
  have hrb := hbr.symm
  have htb := hbt.symm
  have htr := hrt.symm
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | (exfalso
       rcases hs with hs | hs <;>
       first
       | exact absurd ((add_cancel_cases hs).1 rfl) ‹_›
       | exact absurd ((add_cancel_cases hs).2.1 rfl) ‹_›
       | exact absurd ((add_cancel_cases hs).2.2.1 rfl) ‹_›
       | exact absurd ((add_cancel_cases hs).2.2.2 rfl) ‹_›)

theorem not_four {D : Multiset (Multiset α)} {a b r t p q r' : Multiset α}
    (hab : a ≠ b) (har : a ≠ r) (hat : a ≠ t) (hbr : b ≠ r) (hbt : b ≠ t) (hrt : r ≠ t)
    (hD : D = p ::ₘ q ::ₘ {r'})
    (ha : a = p ∨ a = q ∨ a = r') (hb : b = p ∨ b = q ∨ b = r') (hr : r = p ∨ r = q ∨ r = r')
    (ht : t = p ∨ t = q ∨ t = r') : False := by
  have m : ∀ v, v = p ∨ v = q ∨ v = r' → v ∈ D := by
    intro v hv; rw [hD]; rcases hv with e | e | e <;> simp [e]
  have := four_le (m a ha) (m b hb) (m r hr) (m t ht) hab har hat hbr hbt hrt
  rw [hD] at this
  simp at this

/-- Two disjoint pairs below the same rank-two element: every pair below it is one of them. -/
theorem disj {W M : Multiset (Multiset α)} {a b c d p q : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (h21 : No21 W) (h1 : PB W M a b) (h2 : PB W M c d) (h3 : PB W M p q)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨ (p = c ∧ q = d) ∨ (p = d ∧ q = c) := by
  obtain ⟨hcM, hdM⟩ := pairOut hW h0 h21 h2
  obtain ⟨hpM, hqM⟩ := pairOut hW h0 h21 h3
  have mc := h2.mem_left
  have md := h2.mem_right
  have mp := h3.mem_left
  have mq := h3.mem_right
  have hcd := h2.ne hW
  have hpq := h3.ne hW
  obtain ⟨X, hWe, hMr⟩ := h1
  rcases sl hMr with ⟨r, R, hX, hM'⟩ | ⟨r, t, R, hX, hM'⟩
  · rw [hX] at hWe
    have o := (outT hW h0 hWe hM').2
    exfalso
    rcases o c mc hcM with e | e | e
    · exact hca e
    · exact hcb e
    rcases o d md hdM with e' | e' | e'
    · exact hda e'
    · exact hdb e'
    exact hcd (e.trans e'.symm)
  · rw [hX] at hWe
    obtain ⟨oi, oii, oiii⟩ := outD hW h21 hWe hM'
    obtain ⟨hab, har, hat, hbr, hbt, hrt⟩ := nodup4 hW hWe
    have ma : a ∈ W := by rw [hWe]; simp
    have mb : b ∈ W := by rw [hWe]; simp
    have mr : r ∈ W := by rw [hWe]; simp
    have mt : t ∈ W := by rw [hWe]; simp
    have hc : c = r ∨ c = t := by
      rcases oii c mc hcM with e | e | e | e
      · exact absurd e hca
      · exact absurd e hcb
      · exact Or.inl e
      · exact Or.inr e
    have hd : d = r ∨ d = t := by
      rcases oii d md hdM with e | e | e | e
      · exact absurd e hda
      · exact absurd e hdb
      · exact Or.inl e
      · exact Or.inr e
    have hp := oii p mp hpM
    have hq := oii q mq hqM
    obtain ⟨Z, hWZ, hMZ⟩ := h3
    rcases sl hMZ with ⟨r', R', hZ, hM''⟩ | ⟨r', t', R', hZ, hM''⟩
    · exfalso
      rw [hZ] at hWZ
      have o' := (outT hW h0 hWZ hM'').2
      exact not_four hab har hat hbr hbt hrt rfl (o' a ma oi.1) (o' b mb oi.2.1)
        (o' r mr oi.2.2.1) (o' t mt oi.2.2.2)
    · have hpqM : p + q ∈ M := by rw [hM'']; exact Multiset.mem_cons_self _ _
      have hs : p + q = a + b ∨ p + q = r + t := by
        rcases oiii _ hpqM with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd rfl (h21 p mp q mq _ e hpq)
      rcases pc hab har hat hbr hbt hrt hp hq hpq hs with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases hc with hc | hc <;> rcases hd with hd | hd
        · exact absurd (hc.trans hd.symm) hcd
        · exact Or.inr (Or.inr (Or.inl ⟨h.1.trans hc.symm, h.2.trans hd.symm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h.1.trans hd.symm, h.2.trans hc.symm⟩))
        · exact absurd (hc.trans hd.symm) hcd
      · rcases hc with hc | hc <;> rcases hd with hd | hd
        · exact absurd (hc.trans hd.symm) hcd
        · exact Or.inr (Or.inr (Or.inr ⟨h.1.trans hd.symm, h.2.trans hc.symm⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.1.trans hc.symm, h.2.trans hd.symm⟩))
        · exact absurd (hc.trans hd.symm) hcd

/-- Two pairs with a common element below the same rank-two element: every pair below it lies in
their union. -/
theorem star {W M : Multiset (Multiset α)} {a b c p q : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (h21 : No21 W) (h1 : PB W M a b) (h2 : PB W M a c) (hbc : b ≠ c)
    (h3 : PB W M p q) : (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) := by
  have hcM := (pairOut hW h0 h21 h2).2
  obtain ⟨hpM, hqM⟩ := pairOut hW h0 h21 h3
  have ma := h2.mem_left
  have mc := h2.mem_right
  have mp := h3.mem_left
  have mq := h3.mem_right
  have hac := h2.ne hW
  obtain ⟨X, hWe, hMr⟩ := h1
  rcases sl hMr with ⟨r, R, hX, hM'⟩ | ⟨r, t, R, hX, hM'⟩
  · rw [hX] at hWe
    have o := (outT hW h0 hWe hM').2
    have hcr : c = r := by
      rcases o c mc hcM with e | e | e
      · exact absurd e.symm hac
      · exact absurd e.symm hbc
      · exact e
    rw [← hcr] at o
    exact ⟨o p mp hpM, o q mq hqM⟩
  · exfalso
    rw [hX] at hWe
    obtain ⟨oi, oii, oiii⟩ := outD hW h21 hWe hM'
    obtain ⟨hab, har, hat, hbr, hbt, hrt⟩ := nodup4 hW hWe
    have mb : b ∈ W := by rw [hWe]; simp
    have mr : r ∈ W := by rw [hWe]; simp
    have mt : t ∈ W := by rw [hWe]; simp
    obtain ⟨Y, hWY, hMY⟩ := h2
    rcases sl hMY with ⟨r', R', hY, hM''⟩ | ⟨r', t', R', hY, hM''⟩
    · rw [hY] at hWY
      have o' := (outT hW h0 hWY hM'').2
      exact not_four hab har hat hbr hbt hrt rfl (o' a ma oi.1) (o' b mb oi.2.1)
        (o' r mr oi.2.2.1) (o' t mt oi.2.2.2)
    · have hacM : a + c ∈ M := by rw [hM'']; exact Multiset.mem_cons_self _ _
      have hc4 := oii c mc hcM
      rcases oiii _ hacM with e | e | e
      · exact hbc (add_left_cancel e).symm
      · rcases hc4 with h | h | h | h
        · exact hac h.symm
        · exact hbc h.symm
        · rw [h, add_comm a r] at e; exact hat (add_left_cancel e)
        · rw [h] at e; exact har (add_right_cancel e)
      · exact h21 a ma c mc _ e hac rfl

theorem finish3 {g h i p q : Multiset α} (hp : p = g ∨ p = h ∨ p = i) (hq : q = g ∨ q = h ∨ q = i)
    (hpq : p ≠ q) (n1 : ¬((p = g ∧ q = h) ∨ (p = h ∧ q = g)))
    (n2 : ¬((p = g ∧ q = i) ∨ (p = i ∧ q = g))) : (p = h ∧ q = i) ∨ (p = i ∧ q = h) := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd (Or.inl ⟨rfl, rfl⟩) n1
    | exact absurd (Or.inr ⟨rfl, rfl⟩) n1
    | exact absurd (Or.inl ⟨rfl, rfl⟩) n2
    | exact absurd (Or.inr ⟨rfl, rfl⟩) n2

/-- **Three different pairs below one rank-two element form a triangle.** -/
theorem xl {W M : Multiset (Multiset α)} {a b c d p q : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (h21 : No21 W) (h1 : PB W M a b) (h2 : PB W M c d) (h3 : PB W M p q)
    (n12 : ¬((c = a ∧ d = b) ∨ (c = b ∧ d = a))) (n13 : ¬((p = a ∧ q = b) ∨ (p = b ∧ q = a)))
    (n23 : ¬((p = c ∧ q = d) ∨ (p = d ∧ q = c))) :
    ∃ g h i, g ≠ h ∧ g ≠ i ∧ h ≠ i ∧ ((a = g ∧ b = h) ∨ (a = h ∧ b = g)) ∧
      ((c = g ∧ d = i) ∨ (c = i ∧ d = g)) ∧ ((p = h ∧ q = i) ∨ (p = i ∧ q = h)) := by
  have hab := h1.ne hW
  have hcd := h2.ne hW
  have hpq := h3.ne hW
  have shared : c = a ∨ c = b ∨ d = a ∨ d = b := by
    by_contra hn
    push Not at hn
    obtain ⟨hca, hcb, hda, hdb⟩ := hn
    rcases disj hW h0 h21 h1 h2 h3 hca hcb hda hdb with h | h | h | h
    · exact n13 (Or.inl h)
    · exact n13 (Or.inr h)
    · exact n23 (Or.inl h)
    · exact n23 (Or.inr h)
  rcases shared with hc | hc | hd | hd
  · -- `c = a`: centre `a`, legs `b`, `d`
    rw [hc] at h2 n23 n12
    have hbd : b ≠ d := fun e => n12 (Or.inl ⟨rfl, e.symm⟩)
    obtain ⟨sp, sq⟩ := star hW h0 h21 h1 h2 hbd h3
    refine ⟨a, b, d, hab, fun e => hcd (hc.trans e), hbd, Or.inl ⟨rfl, rfl⟩,
      Or.inl ⟨hc, rfl⟩, finish3 sp sq hpq n13 n23⟩
  · -- `c = b`: centre `b`, legs `a`, `d`
    rw [hc] at h2 n23 n12
    have had : a ≠ d := fun e => n12 (Or.inr ⟨rfl, e.symm⟩)
    obtain ⟨sp, sq⟩ := star hW h0 h21 h1.swap h2 had h3
    refine ⟨b, a, d, hab.symm, fun e => hcd (hc.trans e), had, Or.inr ⟨rfl, rfl⟩,
      Or.inl ⟨hc, rfl⟩, finish3 sp sq hpq (fun h => n13 h.symm) n23⟩
  · -- `d = a`: centre `a`, legs `b`, `c`
    rw [hd] at h2 n23 n12
    have hbc : b ≠ c := fun e => n12 (Or.inr ⟨e.symm, rfl⟩)
    obtain ⟨sp, sq⟩ := star hW h0 h21 h1 h2.swap hbc h3
    refine ⟨a, b, c, hab, fun e => hcd (e.symm.trans hd.symm), hbc, Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨rfl, hd⟩, finish3 sp sq hpq n13 (fun h => n23 h.symm)⟩
  · -- `d = b`: centre `b`, legs `a`, `c`
    rw [hd] at h2 n23 n12
    have hac : a ≠ c := fun e => n12 (Or.inl ⟨e.symm, rfl⟩)
    obtain ⟨sp, sq⟩ := star hW h0 h21 h1.swap h2.swap hac h3
    refine ⟨b, a, c, hab.symm, fun e => hcd (e.symm.trans hd.symm), hac, Or.inr ⟨rfl, rfl⟩,
      Or.inr ⟨rfl, hd⟩, finish3 sp sq hpq (fun h => n13 h.symm) (fun h => n23 h.symm)⟩

end upper3d

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper3e

/-- **Whitney-type lemma (complete graphs).** A relation between the pairs of `T` and the pairs
of `W` that is a function on pairs, injective, and sends triangles to triangles comes from an
injective map of the vertices. -/
theorem whitney {γ δ : Type*} [Nonempty δ] (T : Multiset γ) (W : Multiset δ) (hT : T.Nodup)
    (hk : 3 ≤ T.card) (R : γ → γ → δ → δ → Prop)
    (h_ex : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∃ a b, R u v a b)
    (h_mem : ∀ u v a b, R u v a b → a ∈ W)
    (h_sym : ∀ u v a b, R u v a b → R v u a b)
    (h_fun : ∀ u v a b c d, R u v a b → R u v c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (h_inj : ∀ u v u' v' a b, R u v a b → R u' v' a b → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u'))
    (h_tri : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u ≠ v → u ≠ w → v ≠ w →
      ∃ g h i, g ≠ h ∧ g ≠ i ∧ h ≠ i ∧ R u v g h ∧ R u w g i ∧ R v w h i) :
    ∃ σ : γ → δ, (∀ u ∈ T, σ u ∈ W) ∧ (∀ u ∈ T, ∀ v ∈ T, σ u = σ v → u = v) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → R u v (σ u) (σ v) := by
  classical
  have third : ∀ u ∈ T, ∀ v ∈ T, ∃ w ∈ T, w ≠ u ∧ w ≠ v := by
    intro u _ v _
    have ce : ∀ (S : Multiset γ) (c : γ), S.card ≤ (S.erase c).card + 1 := by
      intro S c
      by_cases h : c ∈ S
      · rw [Multiset.card_erase_add_one h]
      · rw [Multiset.erase_of_notMem h]; omega
    have c1 := ce T u
    have c2 := ce (T.erase u) v
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < ((T.erase u).erase v).card by omega)
    obtain ⟨hwv, hw'⟩ := ((hT.erase u).mem_erase_iff).mp hw
    obtain ⟨hwu, hw''⟩ := (hT.mem_erase_iff).mp hw'
    exact ⟨w, hw'', hwu, hwv⟩
  have claim : ∀ u ∈ T, ∃ g, ∀ v ∈ T, v ≠ u → ∃ h, R u v g h := by
    intro u hu
    obtain ⟨v1, hv1, hv1u, -⟩ := third u hu u hu
    obtain ⟨v2, hv2, hv2u, hv21⟩ := third u hu v1 hv1
    obtain ⟨g, h, i, -, -, hhi, R1, R2, R3⟩ :=
      h_tri u hu v1 hv1 v2 hv2 (Ne.symm hv1u) (Ne.symm hv2u) (Ne.symm hv21)
    refine ⟨g, fun v hv hvu => ?_⟩
    by_cases e1 : v = v1
    · exact ⟨h, e1 ▸ R1⟩
    by_cases e2 : v = v2
    · exact ⟨i, e2 ▸ R2⟩
    obtain ⟨g', h', i', -, -, -, S1, S2, -⟩ :=
      h_tri u hu v1 hv1 v hv (Ne.symm hv1u) (Ne.symm hvu) (Ne.symm e1)
    obtain ⟨g'', h'', i'', -, -, -, S3, S4, -⟩ :=
      h_tri u hu v2 hv2 v hv (Ne.symm hv2u) (Ne.symm hvu) (Ne.symm e2)
    by_cases hg' : g' = g
    · exact ⟨i', hg' ▸ S2⟩
    by_cases hg'' : g'' = g
    · exact ⟨i'', hg'' ▸ S4⟩
    exfalso
    have a1 : g' = h := by
      rcases h_fun _ _ _ _ _ _ R1 S1 with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd e.symm hg'
      · exact e.symm
    have a2 : g'' = i := by
      rcases h_fun _ _ _ _ _ _ R2 S3 with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd e.symm hg''
      · exact e.symm
    rcases h_fun _ _ _ _ _ _ S2 S4 with ⟨e, -⟩ | ⟨-, e4⟩
    · exact hhi (a1.symm.trans (e.trans a2))
    · have S2' : R u v h i := by rw [← a1, ← a2, ← e4]; exact S2
      rcases h_inj _ _ _ _ _ _ S2' R3 with ⟨e5, -⟩ | ⟨e5, -⟩
      · exact hv1u (e5.symm)
      · exact hv2u (e5.symm)
  let σ : γ → δ := fun u => Classical.epsilon (fun g => ∀ v ∈ T, v ≠ u → ∃ h, R u v g h)
  have hσ : ∀ u ∈ T, ∀ v ∈ T, v ≠ u → ∃ h, R u v (σ u) h := fun u hu =>
    Classical.epsilon_spec (p := fun g => ∀ v ∈ T, v ≠ u → ∃ h, R u v g h) (claim u hu)
  have key : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → σ u ≠ σ v := by
    intro u hu v hv huv
    obtain ⟨w, hw, hwu, hwv⟩ := third u hu v hv
    obtain ⟨g, h, i, hgh, hgi, hhi, R1, R2, R3⟩ :=
      h_tri u hu v hv w hw huv (Ne.symm hwu) (Ne.symm hwv)
    obtain ⟨x1, X1⟩ := hσ u hu v hv (Ne.symm huv)
    obtain ⟨x2, X2⟩ := hσ u hu w hw hwu
    obtain ⟨y1, Y1⟩ := hσ v hv u hu huv
    obtain ⟨y2, Y2⟩ := hσ v hv w hw hwv
    have Y1' := h_sym _ _ _ _ Y1
    have su : σ u = g := by
      rcases h_fun _ _ _ _ _ _ X1 R1 with ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      rcases h_fun _ _ _ _ _ _ X2 R2 with ⟨e', -⟩ | ⟨e', -⟩
      · exact e'
      · exact absurd (e.symm.trans e') hhi
    have sv : σ v = h := by
      rcases h_fun _ _ _ _ _ _ Y2 R3 with ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      rcases h_fun _ _ _ _ _ _ Y1' R1 with ⟨e', -⟩ | ⟨e', -⟩
      · exact absurd (e'.symm.trans e) hgi
      · exact absurd (e'.symm.trans e) hhi
    rw [su, sv]; exact hgh
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, hvu, -⟩ := third u hu u hu
    obtain ⟨h, H⟩ := hσ u hu v hv hvu
    exact h_mem _ _ _ _ H
  · intro u hu v hv e
    by_contra hne
    exact key u hu v hv hne e
  · intro u hu v hv huv
    obtain ⟨x1, X1⟩ := hσ u hu v hv (Ne.symm huv)
    obtain ⟨y1, Y1⟩ := hσ v hv u hu huv
    have Y1' := h_sym _ _ _ _ Y1
    rcases h_fun _ _ _ _ _ _ X1 Y1' with ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e (key u hu v hv huv)
    · rw [e] at X1; exact X1

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- `e` is the atom of `[x, 1̂]` merging the blocks `a, b` of `x`. -/
def IsAt (x e : MultisetPartition s) (a b : Multiset α) : Prop :=
  ∃ X, x.blocks = a ::ₘ b ::ₘ X ∧ e.blocks = (a + b) ::ₘ X

theorem IsAt.swap {x e : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b) :
    IsAt x e b a := by
  obtain ⟨X, h1, h2⟩ := h
  exact ⟨X, by rw [h1, Multiset.cons_swap], by rw [h2, add_comm]⟩

theorem IsAt.eq {x e e' : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b)
    (h' : IsAt x e' a b) : e = e' := by
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨X', h1', h2'⟩ := h'
  have hX : X = X' :=
    (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (h1.symm.trans h1'))
  exact MultisetPartition.ext (by rw [h2, h2', hX])

theorem IsAt.pair {x e : MultisetPartition s} {a b c d : Multiset α} (h : IsAt x e a b)
    (h' : IsAt x e c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨X', h1', h2'⟩ := h'
  have e1 : x.blocks = ({a, b} : Multiset (Multiset α)) + X := by
    rw [h1, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have e2 : x.blocks = ({c, d} : Multiset (Multiset α)) + X' := by
    rw [h1', Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have f1 : x.blocks - {a, b} = X := by rw [e1, add_tsub_cancel_left]
  have f2 : x.blocks - {c, d} = X' := by rw [e2, add_tsub_cancel_left]
  have s1 : ({a, b} : Multiset (Multiset α)).sum = a + b := by
    rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  have s2 : ({c, d} : Multiset (Multiset α)).sum = c + d := by
    rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  have k1 : ({a, b} : Multiset (Multiset α)).card = 2 := by
    rw [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  have k2 : ({c, d} : Multiset (Multiset α)).card = 2 := by
    rw [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  have hP := pair_eq_of_merge_eq x k1 k2 (by rw [e1]; exact le_add_right le_rfl)
    (by rw [e2]; exact le_add_right le_rfl) (by rw [s1, s2, f1, f2, ← h2, ← h2'])
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hP
  rcases Multiset.cons_eq_cons.mp hP with ⟨h3, h4⟩ | ⟨-, cs, h3, h4⟩
  · exact Or.inl ⟨h3, Multiset.singleton_inj.mp h4⟩
  · obtain ⟨h5, h6⟩ := (Multiset.singleton_eq_cons_iff _).mp h3
    rw [h6, Multiset.cons_zero, Multiset.singleton_inj] at h4
    exact Or.inr ⟨h4.symm, h5⟩

theorem IsAt.cov {x e : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b) : x ⋖ e := by
  obtain ⟨X, h1, h2⟩ := h
  exact (covBy_iff_split x e).mpr ⟨a, b, X, x.blocks_ne_zero a (by rw [h1]; simp),
    x.blocks_ne_zero b (by rw [h1]; simp), h1, h2⟩

theorem isAt_of_cov {x e : MultisetPartition s} (h : x ⋖ e) : ∃ a b, IsAt x e a b := by
  obtain ⟨P, Q, R, -, -, hz, hw⟩ := (covBy_iff_split x e).mp h
  exact ⟨P, Q, R, hz, hw⟩

theorem isAt_exists (x : MultisetPartition s) {a b : Multiset α} {X : Multiset (Multiset α)}
    (h : x.blocks = a ::ₘ b ::ₘ X) : ∃ e, IsAt x e a b ∧ e.blocks = (a + b) ::ₘ X := by
  have ha : a ≠ 0 := x.blocks_ne_zero a (by rw [h]; simp)
  refine ⟨⟨(a + b) ::ₘ X, ?_, ?_⟩, ⟨X, h, rfl⟩, rfl⟩
  · rw [← x.sum_blocks, h]; simp [add_assoc]
  · intro G hG
    rw [Multiset.mem_cons] at hG
    rcases hG with rfl | hG
    · intro h0
      have := congrArg Multiset.card h0
      rw [Multiset.card_add, Multiset.card_zero] at this
      exact ha (Multiset.card_eq_zero.mp (by omega))
    · exact x.blocks_ne_zero G (by rw [h]; simp [hG])

theorem pb_of_cov {x e z : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b)
    (hc : e ⋖ z) : PB x.blocks z.blocks a b := by
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨P, Q, R, -, -, hz, hw⟩ := (covBy_iff_split e z).mp hc
  exact ⟨X, h1, P, Q, R, by rw [← h2, hz], hw⟩

theorem fI_one_iff (x : MultisetPartition s) (z : Set.Ici x) : fI x z = 1 ↔ x ⋖ z.1 := by
  rw [covBy_iff_card]
  have := card_le_of_le (show x ≤ z.1 from z.2)
  simp only [fI]
  constructor
  · intro h; exact ⟨z.2, by omega⟩
  · rintro ⟨-, h⟩; omega

theorem fI_zero (x : MultisetPartition s) (z : Set.Ici x) (h : fI x z = 0) :
    z = ⟨x, le_refl x⟩ := by
  apply Subtype.ext
  show z.1 = x
  have h1 := card_le_of_le (show x ≤ z.1 from z.2)
  by_contra hne
  have hlt : x < z.1 := lt_of_le_of_ne z.2 (Ne.symm hne)
  have := card_lt_of_lt hlt
  simp only [fI] at h
  omega

/-- Three atoms of `[y, 1̂]` merging the pairs of a triple, all below the merge of the triple. -/
theorem triple_exists (y : MultisetPartition t) {u v w : Multiset β} {Rest : Multiset (Multiset β)}
    (hT : y.blocks = u ::ₘ v ::ₘ w ::ₘ Rest) :
    ∃ z e1 e2 e3 : MultisetPartition t, IsAt y e1 u v ∧ IsAt y e2 u w ∧ IsAt y e3 v w ∧
      e1 ⋖ z ∧ e2 ⋖ z ∧ e3 ⋖ z := by
  have hu : u ≠ 0 := y.blocks_ne_zero u (by rw [hT]; simp)
  have hv : v ≠ 0 := y.blocks_ne_zero v (by rw [hT]; simp)
  have hw : w ≠ 0 := y.blocks_ne_zero w (by rw [hT]; simp)
  have add_ne : ∀ p q : Multiset β, p ≠ 0 → p + q ≠ 0 := by
    intro p q hp h0
    have := congrArg Multiset.card h0
    rw [Multiset.card_add, Multiset.card_zero] at this
    exact hp (Multiset.card_eq_zero.mp (by omega))
  obtain ⟨e1, i1, b1⟩ := isAt_exists y hT
  have hT2 : y.blocks = u ::ₘ w ::ₘ v ::ₘ Rest := by rw [hT, Multiset.cons_swap v w]
  obtain ⟨e2, i2, b2⟩ := isAt_exists y hT2
  have hT3 : y.blocks = v ::ₘ w ::ₘ u ::ₘ Rest := by
    rw [hT, Multiset.cons_swap u v, Multiset.cons_swap u w]
  obtain ⟨e3, i3, b3⟩ := isAt_exists y hT3
  obtain ⟨z, iz, bz⟩ := isAt_exists e1 b1
  refine ⟨z, e1, e2, e3, i1, i2, i3, iz.cov, ?_, ?_⟩
  · exact (covBy_iff_split e2 z).mpr ⟨u + w, v, Rest, add_ne u w hu, hv, b2,
      by rw [bz, add_right_comm]⟩
  · exact (covBy_iff_split e3 z).mpr ⟨v + w, u, Rest, add_ne v w hv, hu, b3,
      by rw [bz]; congr 1; abel⟩

/-- The relation between pairs of blocks of `y` and pairs of blocks of `x` given by `Φ`. -/
def Rel (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (u v : Multiset β) (a b : Multiset α) : Prop :=
  ∃ e : Set.Ici y, IsAt y e.1 u v ∧ IsAt x (Φ.symm e).1 a b

theorem sum_map_map' {γ δ : Type*} (S : Multiset (Multiset γ)) (f : γ → δ) :
    (S.map (Multiset.map f)).sum = S.sum.map f := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih]

/-- Renaming the colours along `π`. -/
def ren {W : Multiset (Multiset α)} {T : Multiset (Multiset β)} (π : Multiset α → Multiset β)
    (hT : W.map π = T) (A : MultisetPartition W) : MultisetPartition T where
  blocks := A.blocks.map (Multiset.map π)
  sum_blocks := by rw [sum_map_map', A.sum_blocks, hT]
  blocks_ne_zero := by
    intro G hG
    obtain ⟨H, hH, rfl⟩ := Multiset.mem_map.mp hG
    simpa using A.blocks_ne_zero H hH

theorem ren_le_of_cov {W : Multiset (Multiset α)} {T : Multiset (Multiset β)}
    (π : Multiset α → Multiset β) (hT : W.map π = T) {A B : MultisetPartition W} (h : B ⋖ A) :
    ren π hT B ≤ ren π hT A := by
  obtain ⟨P, Q, R, hP, hQ, hB, hA⟩ := (covBy_iff_split B A).mp h
  have hA' : (ren π hT A).blocks = (P.map π + Q.map π) ::ₘ R.map (Multiset.map π) := by
    show A.blocks.map _ = _
    rw [hA]; simp
  obtain ⟨z, hz, hcov⟩ := exists_cover_of_split (ren π hT A) (by simpa using hP)
    (by simpa using hQ) hA'
  have : z = ren π hT B := MultisetPartition.ext (by
    rw [hz]
    show _ = B.blocks.map _
    rw [hB]; simp)
  rw [← this]; exact hcov.le

theorem rel_iff {X Y r : Multiset α} {Q : Multiset (Multiset α)} (hr : r ≠ 0) :
    X ::ₘ (r + Y) ::ₘ Q = (r + X) ::ₘ Y ::ₘ Q ↔ X = Y := by
  constructor
  · intro h
    have e1 : X ::ₘ (r + Y) ::ₘ Q = (X ::ₘ {r + Y}) + Q := by
      rw [Multiset.cons_add, Multiset.singleton_add]
    have e2 : (r + X) ::ₘ Y ::ₘ Q = ((r + X) ::ₘ {Y}) + Q := by
      rw [Multiset.cons_add, Multiset.singleton_add]
    have h' : X ::ₘ ({r + Y} : Multiset (Multiset α)) = (r + X) ::ₘ {Y} :=
      add_right_cancel (by rw [← e1, ← e2]; exact h)
    rcases Multiset.cons_eq_cons.mp h' with ⟨h1, -⟩ | ⟨-, cs, h1, -⟩
    · exfalso
      have := congrArg Multiset.card h1
      rw [Multiset.card_add] at this
      exact hr (Multiset.card_eq_zero.mp (by omega))
    · obtain ⟨h3, -⟩ := (Multiset.singleton_eq_cons_iff _).mp h1
      exact (add_left_cancel h3).symm
  · rintro rfl; exact Multiset.cons_swap _ _ _

end upper3e

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper3f

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- **Rigidity (distinct blocks, no relation `a + b = c`).** If the blocks of `x` are pairwise
different, there are at least three of them, and no block is the sum of two others, then every
isomorphism `[x, 1̂] ≅ [y, 1̂]` comes with a bijection `π` of the blocks that carries exactly the
proper relations `Σ S = Σ T` (`S`, `T` disjoint, nonempty, not covering all blocks). -/
theorem rigid (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (h21 : No21 x.blocks) (hk : 3 ≤ x.blocks.card) (hΦ : Nonempty (Set.Ici x ≃o Set.Ici y)) :
    ∃ π : Multiset α → Multiset β, (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
      x.blocks.map π = y.blocks ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  obtain ⟨Φ⟩ := hΦ
  have hT : y.blocks.Nodup := nodup_of_ici_iso x y Φ hn hk
  have hcard : x.blocks.card = y.blocks.card := (card_le_of_ici_iso x y Φ (by omega)).2
  have h0 : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have pull : ∀ E : Set.Ici y, y ⋖ E.1 → ∃ a b, IsAt x (Φ.symm E).1 a b := by
    intro E hE
    have h1 : fI y E = 1 := (fI_one_iff y E).mpr hE
    have h2 : fI x (Φ.symm E) = 1 := by
      have := fI_iso x y Φ (Φ.symm E)
      rw [OrderIso.apply_symm_apply] at this
      rw [← this, h1]
    exact isAt_of_cov ((fI_one_iff x _).mp h2)
  -- the relation between pairs
  have h_ex : ∀ u ∈ y.blocks, ∀ v ∈ y.blocks, u ≠ v → ∃ a b, Rel x y Φ u v a b := by
    intro u hu v hv huv
    have hv' : v ∈ y.blocks.erase u := (hT.mem_erase_iff).mpr ⟨Ne.symm huv, hv⟩
    have hTe : y.blocks = u ::ₘ v ::ₘ (y.blocks.erase u).erase v := by
      rw [Multiset.cons_erase hv', Multiset.cons_erase hu]
    obtain ⟨e, he, -⟩ := isAt_exists y hTe
    obtain ⟨a, b, hab⟩ := pull ⟨e, he.cov.le⟩ he.cov
    exact ⟨a, b, ⟨e, he.cov.le⟩, he, hab⟩
  have h_mem : ∀ u v a b, Rel x y Φ u v a b → a ∈ x.blocks := by
    rintro u v a b ⟨e, -, X, h1, -⟩
    rw [h1]; exact Multiset.mem_cons_self _ _
  have h_sym : ∀ u v a b, Rel x y Φ u v a b → Rel x y Φ v u a b := by
    rintro u v a b ⟨e, he, hx⟩
    exact ⟨e, he.swap, hx⟩
  have h_fun : ∀ u v a b c d, Rel x y Φ u v a b → Rel x y Φ u v c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    rintro u v a b c d ⟨e, he, hx⟩ ⟨e', he', hx'⟩
    have : e = e' := Subtype.ext (he.eq he')
    subst this
    exact hx.pair hx'
  have h_inj : ∀ u v u' v' a b, Rel x y Φ u v a b → Rel x y Φ u' v' a b →
      (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
    rintro u v u' v' a b ⟨e, he, hx⟩ ⟨e', he', hx'⟩
    have h1 : Φ.symm e = Φ.symm e' := Subtype.ext (hx.eq hx')
    have : e = e' := Φ.symm.injective h1
    subst this
    exact he.pair he'
  have h_tri : ∀ u ∈ y.blocks, ∀ v ∈ y.blocks, ∀ w ∈ y.blocks, u ≠ v → u ≠ w → v ≠ w →
      ∃ g1 g2 g3, g1 ≠ g2 ∧ g1 ≠ g3 ∧ g2 ≠ g3 ∧ Rel x y Φ u v g1 g2 ∧ Rel x y Φ u w g1 g3 ∧
        Rel x y Φ v w g2 g3 := by
    intro u hu v hv w hw huv huw hvw
    have hv' : v ∈ y.blocks.erase u := (hT.mem_erase_iff).mpr ⟨Ne.symm huv, hv⟩
    have hw' : w ∈ (y.blocks.erase u).erase v :=
      ((hT.erase u).mem_erase_iff).mpr ⟨Ne.symm hvw, (hT.mem_erase_iff).mpr ⟨Ne.symm huw, hw⟩⟩
    have hTe : y.blocks = u ::ₘ v ::ₘ w ::ₘ ((y.blocks.erase u).erase v).erase w := by
      rw [Multiset.cons_erase hw', Multiset.cons_erase hv', Multiset.cons_erase hu]
    obtain ⟨z, e1, e2, e3, i1, i2, i3, c1, c2, c3⟩ := triple_exists y hTe
    let Z : Set.Ici y := ⟨z, le_trans i1.cov.le c1.le⟩
    let E1 : Set.Ici y := ⟨e1, i1.cov.le⟩
    let E2 : Set.Ici y := ⟨e2, i2.cov.le⟩
    let E3 : Set.Ici y := ⟨e3, i3.cov.le⟩
    have d1 : (Φ.symm E1).1 ⋖ (Φ.symm Z).1 := (covBy_ici_iff x _ _).mp
      ((apply_covBy_apply_iff Φ.symm).mpr ((covBy_ici_iff y E1 Z).mpr c1))
    have d2 : (Φ.symm E2).1 ⋖ (Φ.symm Z).1 := (covBy_ici_iff x _ _).mp
      ((apply_covBy_apply_iff Φ.symm).mpr ((covBy_ici_iff y E2 Z).mpr c2))
    have d3 : (Φ.symm E3).1 ⋖ (Φ.symm Z).1 := (covBy_ici_iff x _ _).mp
      ((apply_covBy_apply_iff Φ.symm).mpr ((covBy_ici_iff y E3 Z).mpr c3))
    obtain ⟨a, b, ha⟩ := pull E1 i1.cov
    obtain ⟨c, d, hc⟩ := pull E2 i2.cov
    obtain ⟨p, q, hp⟩ := pull E3 i3.cov
    have same : ∀ (E E' : Set.Ici y) (g h : Multiset α), IsAt x (Φ.symm E).1 g h →
        IsAt x (Φ.symm E').1 g h → E.1 = E'.1 := by
      intro E E' g h k k'
      have := Φ.symm.injective (Subtype.ext (k.eq k'))
      rw [this]
    have n12 : ¬((c = a ∧ d = b) ∨ (c = b ∧ d = a)) := by
      intro hh
      have k : IsAt x (Φ.symm E2).1 a b := by
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc
        · exact hc.swap
      have e12 : e1 = e2 := same E1 E2 a b ha k
      rw [← e12] at i2
      rcases i1.pair i2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact hvw h
      · exact huw h
    have n13 : ¬((p = a ∧ q = b) ∨ (p = b ∧ q = a)) := by
      intro hh
      have k : IsAt x (Φ.symm E3).1 a b := by
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp
        · exact hp.swap
      have e13 : e1 = e3 := same E1 E3 a b ha k
      rw [← e13] at i3
      rcases i1.pair i3 with ⟨h, -⟩ | ⟨h, -⟩
      · exact huv h
      · exact huw h
    have n23 : ¬((p = c ∧ q = d) ∨ (p = d ∧ q = c)) := by
      intro hh
      have k : IsAt x (Φ.symm E3).1 c d := by
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp
        · exact hp.swap
      have e23 : e2 = e3 := same E2 E3 c d hc k
      rw [← e23] at i3
      rcases i2.pair i3 with ⟨h, -⟩ | ⟨h, -⟩
      · exact huv h
      · exact huw h
    obtain ⟨g1, g2, g3, h12, h13, h23, q1, q2, q3⟩ :=
      xl hn h0 h21 (pb_of_cov ha d1) (pb_of_cov hc d2) (pb_of_cov hp d3) n12 n13 n23
    refine ⟨g1, g2, g3, h12, h13, h23, ⟨E1, i1, ?_⟩, ⟨E2, i2, ?_⟩, ⟨E3, i3, ?_⟩⟩
    · rcases q1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact ha.swap
    · rcases q2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · exact hc.swap
    · rcases q3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · exact hp.swap
  obtain ⟨σ, hσW, hσinj, hσR⟩ := whitney y.blocks x.blocks hT (by omega) (Rel x y Φ) h_ex h_mem
    h_sym h_fun h_inj h_tri
  -- `σ` is a bijection of the blocks; `π` is its inverse
  have hmapσ : y.blocks.map σ = x.blocks := by
    have hnd : (y.blocks.map σ).Nodup :=
      Multiset.Nodup.map_on (fun u hu v hv h => hσinj u hu v hv h) hT
    have hle : y.blocks.map σ ≤ x.blocks := (Multiset.le_iff_subset hnd).mpr (fun a ha => by
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp ha
      exact hσW u hu)
    exact Multiset.eq_of_le_of_card_le hle (by rw [Multiset.card_map]; omega)
  obtain ⟨π, hπ⟩ : ∃ π : Multiset α → Multiset β, ∀ a ∈ x.blocks, π a ∈ y.blocks ∧ σ (π a) = a := by
    refine ⟨fun a => Classical.epsilon (fun u => u ∈ y.blocks ∧ σ u = a), fun a ha => ?_⟩
    rw [← hmapσ] at ha
    obtain ⟨u, hu, hua⟩ := Multiset.mem_map.mp ha
    exact Classical.epsilon_spec (p := fun u => u ∈ y.blocks ∧ σ u = a) ⟨u, hu, hua⟩
  have hπσ : ∀ u ∈ y.blocks, π (σ u) = u := fun u hu =>
    hσinj _ (hπ _ (hσW u hu)).1 u hu (hπ _ (hσW u hu)).2
  have hmapπ : x.blocks.map π = y.blocks := by
    rw [← hmapσ, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id y.blocks]
    exact Multiset.map_congr rfl (fun u hu => hπσ u hu)
  have hπinj : ∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b := by
    intro a ha b hb h
    rw [← (hπ a ha).2, ← (hπ b hb).2, h]
  -- the atoms correspond along `π`
  have compat : ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b →
      IsAt y (Φ e).1 (π a) (π b) := by
    intro e a b he
    obtain ⟨X, h1, -⟩ := id he
    have ma : a ∈ x.blocks := by rw [h1]; simp
    have mb : b ∈ x.blocks := by rw [h1]; simp
    have hab : a ≠ b := by
      intro hab'
      have := hn
      rw [h1, hab'] at this
      simp at this
    have huv : π a ≠ π b := fun h => hab (hπinj a ma b mb h)
    obtain ⟨e', he', hx'⟩ := hσR _ (hπ a ma).1 _ (hπ b mb).1 huv
    rw [(hπ a ma).2, (hπ b mb).2] at hx'
    have : Φ.symm e' = e := Subtype.ext (hx'.eq he)
    rw [← this, OrderIso.apply_symm_apply]
    exact he'
  -- ranks
  have fx : ∀ A : MultisetPartition x.blocks, fI x (upMap x A) = x.blocks.card - A.blocks.card := by
    intro A
    simp only [fI, upMap_blocks, Multiset.card_map]
  have fy : ∀ A : MultisetPartition x.blocks,
      fI y (upMap y (ren π hmapπ A)) = x.blocks.card - A.blocks.card := by
    intro A
    show y.blocks.card - ((A.blocks.map (Multiset.map π)).map Multiset.sum).card = _
    simp [hcard]
  -- the induction on the rank
  have main : ∀ n, ∀ A : MultisetPartition x.blocks, x.blocks.card - A.blocks.card = n →
      Φ (upMap x A) = upMap y (ren π hmapπ A) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hA
    have hAk := card_blocks_le A
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with h | h | h
    · have e2 : Φ (upMap x A) = ⟨y, le_refl y⟩ :=
        fI_zero y _ (by rw [fI_iso, fx]; omega)
      have e3 : upMap y (ren π hmapπ A) = ⟨y, le_refl y⟩ := fI_zero y _ (by rw [fy]; omega)
      rw [e2, e3]
    · obtain ⟨E, hE2, hAE⟩ := atom_form A (by omega)
      obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hE2
      have hEle : ({a, b} : Multiset (Multiset α)) ≤ x.blocks := by
        rw [← A.sum_blocks]
        exact Multiset.le_sum_of_mem (by rw [hAE]; exact Multiset.mem_cons_self _ _)
      have hW : x.blocks = a ::ₘ b ::ₘ (x.blocks - {a, b}) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hEle]
        rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      have i1 : IsAt x (upMap x A).1 a b := ⟨x.blocks - {a, b}, hW, by
        rw [upMap_blocks, hAE]
        simp [singletons, Multiset.map_map, Function.comp_def]⟩
      have i2 : IsAt y (upMap y (ren π hmapπ A)).1 (π a) (π b) :=
        ⟨(x.blocks - {a, b}).map π, by rw [← hmapπ, hW]; simp, by
          show ((A.blocks.map (Multiset.map π)).map Multiset.sum) = _
          rw [hAE]
          simp [singletons, Multiset.map_map, Function.comp_def]⟩
      exact Subtype.ext ((compat _ a b i1).eq i2)
    · let Z := Φ.symm (upMap y (ren π hmapπ A))
      have hZf : fI x Z = n := by
        rw [← fI_iso x y Φ Z, OrderIso.apply_symm_apply, fy]
        exact hA
      have hZc := card_le_of_le (show x ≤ Z.1 from Z.2)
      have hY : ∀ B : MultisetPartition x.blocks, B ⋖ A → ∃ t1 t2 R,
          B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧ Z.1.blocks = (t1 + t2) ::ₘ R := by
        intro B hB
        have hBc := ((covBy_iff_card B A).mp hB).2
        have ihB := ih (n - 1) (by omega) B (by omega)
        have hle : upMap x B ≤ Z := by
          rw [OrderIso.le_symm_apply, ihB]
          exact (upMap y).monotone (ren_le_of_cov π hmapπ hB)
        have hcov : (upMap x B).1 ⋖ Z.1 := by
          rw [covBy_iff_card]
          refine ⟨hle, ?_⟩
          have e1 : (upMap x B).1.blocks.card = B.blocks.card := by
            simp [upMap_blocks]
          simp only [fI] at hZf
          omega
        obtain ⟨P, Q, R, -, -, h1, h2⟩ := (covBy_iff_split _ _).mp hcov
        exact ⟨P, Q, R, h1, h2⟩
      have hYA := h5_core hn h0 h21 A (by omega) Z.1.blocks hY
      have hZA : Z = upMap x A := Subtype.ext (MultisetPartition.ext hYA)
      rw [← hZA]
      exact OrderIso.apply_symm_apply Φ _
  refine ⟨π, hπinj, hmapπ, ?_⟩
  -- transfer of the relations
  intro S T0 hST hS hT0 hne
  have hRm : x.blocks - (S + T0) ≠ 0 := by
    intro h
    exact hne (le_antisymm hST (tsub_eq_zero_iff_le.mp h))
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hRm
  obtain ⟨Q, hQ⟩ := Multiset.exists_cons_of_mem hr
  have hWd : x.blocks = S + T0 + r ::ₘ Q := by rw [← hQ, add_tsub_cancel_of_le hST]
  have mr : r ∈ x.blocks := by rw [hWd]; simp
  have hr0 : r ≠ 0 := h0 r mr
  have hpr0 : π r ≠ 0 := y.blocks_ne_zero _ (hπ r mr).1
  obtain ⟨A1, hA1⟩ : ∃ A1 : MultisetPartition x.blocks,
      A1.blocks = S ::ₘ (r ::ₘ T0) ::ₘ singletons Q := by
    refine ⟨⟨S ::ₘ (r ::ₘ T0) ::ₘ singletons Q, ?_, ?_⟩, rfl⟩
    · rw [Multiset.sum_cons, Multiset.sum_cons, sum_singletons, hWd]
      simp only [← Multiset.singleton_add]; abel
    · intro G hG
      simp only [Multiset.mem_cons] at hG
      rcases hG with rfl | rfl | hG
      · exact hS
      · exact Multiset.cons_ne_zero
      · exact singletons_ne_zero Q G hG
  obtain ⟨A2, hA2⟩ : ∃ A2 : MultisetPartition x.blocks,
      A2.blocks = (r ::ₘ S) ::ₘ T0 ::ₘ singletons Q := by
    refine ⟨⟨(r ::ₘ S) ::ₘ T0 ::ₘ singletons Q, ?_, ?_⟩, rfl⟩
    · rw [Multiset.sum_cons, Multiset.sum_cons, sum_singletons, hWd]
      simp only [← Multiset.singleton_add]; abel
    · intro G hG
      simp only [Multiset.mem_cons] at hG
      rcases hG with rfl | rfl | hG
      · exact Multiset.cons_ne_zero
      · exact hT0
      · exact singletons_ne_zero Q G hG
  have up1 : (upMap x A1).1.blocks = S.sum ::ₘ (r + T0.sum) ::ₘ Q := by
    rw [upMap_blocks, hA1]
    simp [singletons, Multiset.map_map, Function.comp_def]
  have up2 : (upMap x A2).1.blocks = (r + S.sum) ::ₘ T0.sum ::ₘ Q := by
    rw [upMap_blocks, hA2]
    simp [singletons, Multiset.map_map, Function.comp_def]
  have uy1 : (upMap y (ren π hmapπ A1)).1.blocks =
      (S.map π).sum ::ₘ (π r + (T0.map π).sum) ::ₘ Q.map π := by
    show ((A1.blocks.map (Multiset.map π)).map Multiset.sum) = _
    rw [hA1]
    simp [singletons, Multiset.map_map, Function.comp_def]
  have uy2 : (upMap y (ren π hmapπ A2)).1.blocks =
      (π r + (S.map π).sum) ::ₘ (T0.map π).sum ::ₘ Q.map π := by
    show ((A2.blocks.map (Multiset.map π)).map Multiset.sum) = _
    rw [hA2]
    simp [singletons, Multiset.map_map, Function.comp_def]
  have ex : upMap x A1 = upMap x A2 ↔ S.sum = T0.sum := by
    rw [← rel_iff (Q := Q) hr0, ← up1, ← up2]
    constructor
    · intro h; rw [h]
    · intro h; exact Subtype.ext (MultisetPartition.ext h)
  have ey : upMap y (ren π hmapπ A1) = upMap y (ren π hmapπ A2) ↔
      (S.map π).sum = (T0.map π).sum := by
    rw [← rel_iff (Q := Q.map π) hpr0, ← uy1, ← uy2]
    constructor
    · intro h; rw [h]
    · intro h; exact Subtype.ext (MultisetPartition.ext h)
  rw [← ex, ← ey, ← main _ A1 rfl, ← main _ A2 rfl]
  exact Φ.injective.eq_iff.symm

/-- **Corollary.** Under the same hypotheses with at least four blocks, the blocks of `y` are
pairwise different and no block of `y` is the sum of two others. -/
theorem rigid_cor (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (h21 : No21 x.blocks) (hk : 4 ≤ x.blocks.card) (hΦ : Nonempty (Set.Ici x ≃o Set.Ici y)) :
    y.blocks.Nodup ∧ No21 y.blocks := by
  obtain ⟨Φ⟩ := id hΦ
  refine ⟨nodup_of_ici_iso x y Φ hn (by omega), ?_⟩
  obtain ⟨π, hinj, hmap, hrel⟩ := rigid x y hn h21 (by omega) hΦ
  intro u hu v hv w hw huv huvw
  rw [← hmap] at hu hv hw
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hv
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hw
  have nz : ∀ d ∈ x.blocks, π d ≠ 0 := fun d hd =>
    y.blocks_ne_zero _ (by rw [← hmap]; exact Multiset.mem_map_of_mem _ hd)
  have hab : a ≠ b := fun h => huv (by rw [h])
  have hca : c ≠ a := by
    intro h
    rw [h] at huvw
    have := congrArg Multiset.card huvw
    rw [Multiset.card_add] at this
    exact nz b hb (Multiset.card_eq_zero.mp (by omega))
  have hcb : c ≠ b := by
    intro h
    rw [h] at huvw
    have := congrArg Multiset.card huvw
    rw [Multiset.card_add] at this
    exact nz a ha (Multiset.card_eq_zero.mp (by omega))
  have hnd : (a ::ₘ b ::ₘ ({c} : Multiset (Multiset α))).Nodup := by
    simp [hab, hca.symm, hcb.symm]
  have hle : a ::ₘ b ::ₘ ({c} : Multiset (Multiset α)) ≤ x.blocks :=
    (Multiset.le_iff_subset hnd).mpr (by
      intro d hd
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> assumption)
  have hsplit : (a ::ₘ ({b} : Multiset (Multiset α))) + {c} = a ::ₘ b ::ₘ {c} := by
    rw [Multiset.cons_add, Multiset.singleton_add]
  have key := hrel (a ::ₘ {b}) {c} (by rw [hsplit]; exact hle) (Multiset.cons_ne_zero)
    (Multiset.singleton_ne_zero _) (by
      intro h
      have := congrArg Multiset.card h
      rw [hsplit] at this
      simp at this
      omega)
  simp only [Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_cons,
    Multiset.map_singleton] at key
  exact h21 a ha b hb c hc hab (key.mpr huvw)

end upper3f

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper3g

theorem symdiff_le {γ : Type*} [DecidableEq γ] (G H : Multiset γ) : (G - H) + (H - G) ≤ G ∪ H := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_add, Multiset.count_sub, Multiset.count_sub, Multiset.count_union]
  rcases le_total (Multiset.count a G) (Multiset.count a H) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem add_of_symdiff {γ : Type*} [DecidableEq γ] {G H W : Multiset γ} (hG : G ≤ W) (hH : H ≤ W)
    (h : (G - H) + (H - G) = W) : G + H = W := by
  rw [Multiset.ext]
  intro a
  have e := congrArg (Multiset.count a) h
  have l1 := Multiset.le_iff_count.mp hG a
  have l2 := Multiset.le_iff_count.mp hH a
  rw [Multiset.count_add, Multiset.count_sub, Multiset.count_sub] at e
  rw [Multiset.count_add]
  omega

theorem comp_cases {γ : Type*} [DecidableEq γ] {G H G' H' W : Multiset γ} (hW : G + H = W)
    (h1 : G' ≤ H) (h2 : H' ≤ G) (h : (G' - H') + (H' - G') = W) : G' = H ∧ H' = G := by
  have c : ∀ a, Multiset.count a G' = Multiset.count a H ∧
      Multiset.count a H' = Multiset.count a G := by
    intro a
    have e1 := congrArg (Multiset.count a) hW
    have e2 := congrArg (Multiset.count a) h
    have l1 := Multiset.le_iff_count.mp h1 a
    have l2 := Multiset.le_iff_count.mp h2 a
    rw [Multiset.count_add] at e1
    rw [Multiset.count_add, Multiset.count_sub, Multiset.count_sub] at e2
    omega
  exact ⟨Multiset.ext.mpr (fun a => (c a).1), Multiset.ext.mpr (fun a => (c a).2)⟩

/-- Equal values on matched entries: if `f` agrees on two multisets and `g` agrees wherever `f`
agrees across them, then `g` agrees on them. -/
theorem map_eq_of_cross {γ ε ζ : Type*} [DecidableEq γ] [DecidableEq ε] (f : γ → ε) (g : γ → ζ) :
    ∀ (GA GB : Multiset γ), GA.map f = GB.map f →
      (∀ G ∈ GA, ∀ H ∈ GB, f G = f H → g G = g H) → GA.map g = GB.map g := by
  intro GA
  induction GA using Multiset.induction_on with
  | empty =>
    intro GB h _
    have : GB = 0 := Multiset.map_eq_zero.mp (by rw [← h]; rfl)
    rw [this]
  | cons G GA ih =>
    intro GB h hc
    have hm : f G ∈ GB.map f := by rw [← h]; simp
    obtain ⟨H, hH, hfH⟩ := Multiset.mem_map.mp hm
    have hGB : GB = H ::ₘ GB.erase H := (Multiset.cons_erase hH).symm
    have h' : GA.map f = (GB.erase H).map f := by
      rw [hGB, Multiset.map_cons, Multiset.map_cons, hfH] at h
      exact (Multiset.cons_inj_right _).mp h
    have ih' := ih (GB.erase H) h' (fun G' hG' H' hH' e =>
      hc G' (Multiset.mem_cons_of_mem hG') H' (Multiset.mem_of_mem_erase hH') e)
    have hg : g G = g H := hc G (Multiset.mem_cons_self _ _) H hH hfH.symm
    rw [hGB, Multiset.map_cons, Multiset.map_cons, ih', hg]

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The value of a group after renaming. -/
def sπ (π : Multiset α → Multiset β) (G : Multiset (Multiset α)) : Multiset β := (G.map π).sum

theorem sπ_add (π : Multiset α → Multiset β) (G H : Multiset (Multiset α)) :
    sπ π (G + H) = sπ π G + sπ π H := by
  simp [sπ, Multiset.map_add, Multiset.sum_add]

theorem sum_sπ (π : Multiset α → Multiset β) (GA : Multiset (Multiset (Multiset α))) :
    (GA.map (sπ π)).sum = sπ π GA.sum := by
  induction GA using Multiset.induction_on with
  | empty => simp [sπ]
  | cons G GA ih => simp [ih, sπ_add]

/-- One direction of the relation hypothesis gives equality of renamed values on every pair of
groups that is not complementary. -/
theorem pairC {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (π : Multiset α → Multiset β)
    (hrel : ∀ S T, S + T ≤ W → S ≠ 0 → T ≠ 0 → S + T ≠ W → S.sum = T.sum →
      (S.map π).sum = (T.map π).sum)
    {G H : Multiset (Multiset α)} (hG : G ≤ W) (hH : H ≤ W) (hs : G.sum = H.sum)
    (hne : (G - H) + (H - G) ≠ W) : sπ π G = sπ π H := by
  have eG : G = (G - H) + G ∩ H := (Multiset.sub_add_inter G H).symm
  have eH : H = (H - G) + G ∩ H := by
    rw [Multiset.inter_comm]; exact (Multiset.sub_add_inter H G).symm
  have hs' : (G - H).sum = (H - G).sum := by
    have : (G - H).sum + (G ∩ H).sum = (H - G).sum + (G ∩ H).sum := by
      rw [← Multiset.sum_add, ← Multiset.sum_add, ← eG, ← eH, hs]
    exact add_right_cancel this
  have nzW : ∀ K, K ≤ W → ∀ w ∈ K, w ≠ 0 := fun K hK w hw => h0 w (Multiset.mem_of_le hK hw)
  have hGl : G - H ≤ W := le_trans (Multiset.sub_le_self _ _) hG
  have hHl : H - G ≤ W := le_trans (Multiset.sub_le_self _ _) hH
  by_cases h1 : G - H = 0
  · have h2 : H - G = 0 := eq_zero_of_sum_eq_zero (nzW _ hHl) (by rw [← hs', h1]; rfl)
    have e1 : G = G ∩ H := by have := eG; rw [h1, zero_add] at this; exact this
    have e2 : H = G ∩ H := by have := eH; rw [h2, zero_add] at this; exact this
    rw [e1.trans e2.symm]
  by_cases h2 : H - G = 0
  · have : G - H = 0 := eq_zero_of_sum_eq_zero (nzW _ hGl) (by rw [hs', h2]; rfl)
    exact absurd this h1
  have hle : (G - H) + (H - G) ≤ W := le_trans (symdiff_le G H) (Multiset.union_le hG hH)
  have key := hrel _ _ hle h1 h2 hne hs'
  have a1 : sπ π G = sπ π (G - H) + sπ π (G ∩ H) := by rw [← sπ_add, ← eG]
  have a2 : sπ π H = sπ π (H - G) + sπ π (G ∩ H) := by rw [← sπ_add, ← eH]
  rw [a1, a2]
  congr 1

/-- **Well-definedness.** Two partitions of `W` with the same group values have the same renamed
group values. -/
theorem wd {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (π : Multiset α → Multiset β)
    (hrel : ∀ S T, S + T ≤ W → S ≠ 0 → T ≠ 0 → S + T ≠ W → S.sum = T.sum →
      (S.map π).sum = (T.map π).sum)
    (A B : MultisetPartition W) (h : A.blocks.map Multiset.sum = B.blocks.map Multiset.sum) :
    A.blocks.map (sπ π) = B.blocks.map (sπ π) := by
  by_cases hAB : A.blocks = B.blocks
  · rw [hAB]
  have leW : ∀ (C : MultisetPartition W), ∀ G ∈ C.blocks, G ≤ W := fun C G hG => by
    rw [← C.sum_blocks]; exact Multiset.le_sum_of_mem hG
  apply map_eq_of_cross _ _ _ _ h
  intro G hG H hH hs
  by_cases hne : (G - H) + (H - G) = W
  swap
  · exact pairC h0 π hrel (leW A G hG) (leW B H hH) hs hne
  -- the complementary case
  have hGH : G + H = W := add_of_symdiff (leW A G hG) (leW B H hH) hne
  obtain ⟨GA, hGA⟩ := Multiset.exists_cons_of_mem hG
  obtain ⟨GB, hGB⟩ := Multiset.exists_cons_of_mem hH
  have sA : GA.sum = H := by
    have := A.sum_blocks
    rw [hGA, Multiset.sum_cons, ← hGH] at this
    exact add_left_cancel this
  have sB : GB.sum = G := by
    have := B.sum_blocks
    rw [hGB, Multiset.sum_cons, ← hGH, add_comm G H] at this
    exact add_left_cancel this
  have hm : GA.map Multiset.sum = GB.map Multiset.sum := by
    rw [hGA, hGB, Multiset.map_cons, Multiset.map_cons, hs] at h
    exact (Multiset.cons_inj_right _).mp h
  have nzA : ∀ K ∈ GA, K ≠ 0 := fun K hK => A.blocks_ne_zero K (by rw [hGA]; simp [hK])
  have nzB : ∀ K ∈ GB, K ≠ 0 := fun K hK => B.blocks_ne_zero K (by rw [hGB]; simp [hK])
  have single : ∀ (GX : Multiset (Multiset (Multiset α))) (K : Multiset (Multiset α)),
      (∀ L ∈ GX, L ≠ 0) → GX.sum = K → K ∈ GX → GX = {K} := by
    intro GX K hnz hsum hK
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hK
    have : R.sum = 0 := by
      have := hsum
      rw [hR, Multiset.sum_cons] at this
      exact add_eq_left.mp this
    have hR0 : R = 0 := eq_zero_of_sum_eq_zero (fun L hL => hnz L (by rw [hR]; simp [hL])) this
    rw [hR, hR0]; rfl
  have cross : GA.map (sπ π) = GB.map (sπ π) := by
    apply map_eq_of_cross _ _ _ _ hm
    intro G' hG' H' hH' hs'
    have l1 : G' ≤ H := by rw [← sA]; exact Multiset.le_sum_of_mem hG'
    have l2 : H' ≤ G := by rw [← sB]; exact Multiset.le_sum_of_mem hH'
    by_cases hne' : (G' - H') + (H' - G') = W
    · exfalso
      obtain ⟨e1, e2⟩ := comp_cases hGH l1 l2 hne'
      rw [e1] at hG'
      rw [e2] at hH'
      apply hAB
      rw [hGA, hGB, single GA H nzA sA hG', single GB G nzB sB hH']
      simp only [← Multiset.singleton_add]; exact add_comm _ _
    · exact pairC h0 π hrel (le_trans l1 (leW B H hH)) (le_trans l2 (leW A G hG)) hs' hne'
  have := congrArg Multiset.sum cross
  rw [sum_sπ, sum_sπ, sA, sB] at this
  exact this.symm

theorem ren_mono {W : Multiset (Multiset α)} {T : Multiset (Multiset β)}
    (π : Multiset α → Multiset β) (hT : W.map π = T) {A B : MultisetPartition W} (h : A ≤ B) :
    ren π hT A ≤ ren π hT B := by
  obtain ⟨c, hc, hc'⟩ := h
  show PRefines (A.blocks.map (Multiset.map π)) (B.blocks.map (Multiset.map π))
  refine ⟨c.map (Multiset.map (Multiset.map π)), ?_, ?_⟩
  · rw [sum_map_map', hc]
  · rw [← hc', Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro D _
    exact sum_map_map' D π

theorem upMap_ren_blocks (y : MultisetPartition t) {W : Multiset (Multiset α)}
    (π : Multiset α → Multiset β) (hT : W.map π = y.blocks) (A : MultisetPartition W) :
    (upMap y (ren π hT A)).1.blocks = A.blocks.map (sπ π) := by
  show (A.blocks.map (Multiset.map π)).map Multiset.sum = _
  rw [Multiset.map_map]; rfl

/-- The renaming descends to the upper intervals, monotonically. -/
theorem desc (x : MultisetPartition s) (y : MultisetPartition t) (π : Multiset α → Multiset β)
    (hT : x.blocks.map π = y.blocks)
    (hrel : ∀ S T, S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks → S.sum = T.sum →
      (S.map π).sum = (T.map π).sum) :
    (∀ A B : MultisetPartition x.blocks, upMap x A = upMap x B →
      upMap y (ren π hT A) = upMap y (ren π hT B)) ∧
    ∀ A B : MultisetPartition x.blocks, upMap x A ≤ upMap x B →
      upMap y (ren π hT A) ≤ upMap y (ren π hT B) := by
  have eq : ∀ A B : MultisetPartition x.blocks, upMap x A = upMap x B →
      upMap y (ren π hT A) = upMap y (ren π hT B) := by
    intro A B h
    have hb : A.blocks.map Multiset.sum = B.blocks.map Multiset.sum := by
      have := congrArg (fun z : Set.Ici x => z.1.blocks) h
      simpa [upMap_blocks] using this
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [upMap_ren_blocks, upMap_ren_blocks]
    exact wd x.blocks_ne_zero π hrel A B hb
  refine ⟨eq, ?_⟩
  intro A B h
  obtain ⟨B', hAB', hB'⟩ := upMap_lift x A (upMap x B) h
  rw [← eq B' B hB']
  exact (upMap y).monotone (ren_mono π hT hAB')

/-- **Proposition 2.8 (general form, with repetitions).** A bijection of the blocks (with
multiplicities) that carries exactly the proper relations gives an isomorphism of the upper
intervals. -/
theorem ici_iso_of_rel (x : MultisetPartition s) (y : MultisetPartition t)
    (π : Multiset α → Multiset β) (hinj : ∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b)
    (hT : x.blocks.map π = y.blocks)
    (hrel : ∀ S T, S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) :
    Nonempty (Set.Ici x ≃o Set.Ici y) := by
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
  refine ⟨⟨⟨F, G, li, ri⟩, ?_⟩⟩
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

end upper3g

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.h5_core
#print axioms OMA.S_oeis_a369713.nodup_of_ici_iso
#print axioms OMA.S_oeis_a369713.xl
#print axioms OMA.S_oeis_a369713.whitney
#print axioms OMA.S_oeis_a369713.rigid
#print axioms OMA.S_oeis_a369713.rigid_cor
#print axioms OMA.S_oeis_a369713.ici_iso_of_rel
