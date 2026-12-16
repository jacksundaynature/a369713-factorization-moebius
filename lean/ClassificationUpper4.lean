import ClassificationUpper3

/-!
# Upper intervals, distinct blocks, relations `a + b = c` allowed

* `h5_ex`: Lemma 5 without the hypothesis "no `a + b = c`": either the usual conclusion, or the
  exceptional shape (exactly two pairs `{u₁,h}`, `{u₂,h'}`, a singleton `{w}`, and `Y` merges
  `h, h', w`).
* `h5_free`: (a) rank `≥ 3`, or a group of size `≥ 3`: the usual conclusion.
* `no_cross`: `{p,q} | {r,s} | singletons` is not above the atom `{p,w}` unless `p + q ∈ {r,s}`.
* `transfer`: (b)+(c) if `Φ : [x,1̂] ≅ [y,1̂]` (blocks of `x`, `y` pairwise different) agrees on the
  atoms with `π`, then `Φ (φ A) = φ' (π A)` for every `A`.
* `transfer_rel`: the proper relations `Σ S = Σ T` transfer along `π`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upper4a

variable {α : Type*} [DecidableEq α]

theorem map_sum_card_one {γ : Type*} [AddCommMonoid γ] (S : Multiset (Multiset γ))
    (h : ∀ G ∈ S, G.card = 1) : S.map Multiset.sum = S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp (h a (Multiset.mem_cons_self _ _))
    rw [Multiset.map_cons, Multiset.sum_cons, ih (fun G hG => h G (Multiset.mem_cons_of_mem hG))]
    simp [Multiset.singleton_add]

/-- **Lemma 5 without the hypothesis "no `a + b = c`".** `W` without repetition. If `Y` is obtained
by one merge from the group sums of every lower cover of `A` (rank `≥ 2`), then either `Y` is the
multiset of group sums of `A`, or `A` consists of exactly two pairs `{u₁,h}`, `{u₂,h'}` and
singletons (one of them `{w}`), and `Y` is the merge of the triple `h, h', w`. -/
theorem h5_ex {W : Multiset (Multiset α)} (hW : W.Nodup) (h0 : ∀ w ∈ W, w ≠ 0)
    (A : MultisetPartition W) (hrk : A.blocks.card + 2 ≤ W.card) (Y : Multiset (Multiset α))
    (hY : ∀ B : MultisetPartition W, B ⋖ A → ∃ t1 t2 R, B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧
      Y = (t1 + t2) ::ₘ R) :
    Y = A.blocks.map Multiset.sum ∨ ∃ u1 h u2 h' w : Multiset α, ∃ S : Multiset (Multiset (Multiset α)),
      A.blocks = (u1 ::ₘ {h}) ::ₘ (u2 ::ₘ {h'}) ::ₘ {w} ::ₘ S ∧ (∀ G ∈ S, G.card = 1) ∧
      W = u1 ::ₘ h ::ₘ u2 ::ₘ h' ::ₘ w ::ₘ S.sum ∧ Y = (h + h' + w) ::ₘ u1 ::ₘ u2 ::ₘ S.sum := by
  by_cases hne0 : Y = A.blocks.map Multiset.sum
  · exact Or.inl hne0
  right
  have hne := hne0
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
  · -- a group with at least three elements: impossible (no use of "no a + b = c")
    exfalso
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
    have m1 : g1 ∈ D := by rw [e1]; simp [c]
    have m2 : g2 ∈ D := by rw [e2]; simp [c]
    have m3 : g3 ∈ D := by
      have e3 := Multiset.eq_of_le_of_card_le le3 (by simp; omega)
      rw [e3]; simp [c]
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
  push Not at hbig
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
  obtain ⟨hne21, hP2F⟩ := (hFn.mem_erase_iff).mp hP2F'
  obtain ⟨hP1, c1⟩ := memF P1 hP1F
  obtain ⟨hP2, c2⟩ := memF P2 hP2F
  have pairK : ∀ P ∈ A.blocks, P.card = 2 → ∃ v ∈ P, M.count v < Y.count v := by
    intro P hP cP
    obtain ⟨g, h, rfl⟩ := Multiset.card_eq_two.mp cP
    obtain ⟨-, -, -, -, x, -, -⟩ := key _ hP {g} {h} (by simp) (by simp) (by simp)
    simp only [Multiset.sum_singleton] at x
    rcases x with x | x
    · exact ⟨g, by simp, x⟩
    · exact ⟨h, by simp, x⟩
  -- three different pairs are impossible
  have three : ∀ Q1 ∈ A.blocks, ∀ Q2 ∈ A.blocks, ∀ Q3 ∈ A.blocks, Q1.card = 2 → Q2.card = 2 →
      Q3.card = 2 → Q1 ≠ Q2 → Q1 ≠ Q3 → Q2 ≠ Q3 → False := by
    intro Q1 hQ1 Q2 hQ2 Q3 hQ3 d1 d2 d3 n12 n13 n23
    obtain ⟨g, h, hgh⟩ := Multiset.card_eq_two.mp d1
    obtain ⟨t1, t2, -, -, -, le, -⟩ := key Q1 hQ1 {g} {h} (by simp) (by simp)
      (by rw [hgh]; simp)
    simp only [Multiset.sum_singleton] at le
    have gm : g ∈ Q1 := by rw [hgh]; simp
    have hm : h ∈ Q1 := by rw [hgh]; simp
    have onto : ∀ Q ∈ A.blocks, Q ≠ Q1 → ∀ v ∈ Q, M.count v < Y.count v → v = t1 + t2 := by
      intro Q hQ hQQ v hv hlt
      have hmem := Multiset.mem_of_le le (mem_sub_of_lt hlt)
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with e | e | e
      · exact e
      · exact absurd (e ▸ hv) (not_mem_of_ne hW A hQ1 hQ (Ne.symm hQQ) gm)
      · exact absurd (e ▸ hv) (not_mem_of_ne hW A hQ1 hQ (Ne.symm hQQ) hm)
    obtain ⟨v2, hv2, l2⟩ := pairK Q2 hQ2 d2
    obtain ⟨v3, hv3, l3⟩ := pairK Q3 hQ3 d3
    have e2 := onto Q2 hQ2 (Ne.symm n12) v2 hv2 l2
    have e3 := onto Q3 hQ3 (Ne.symm n13) v3 hv3 l3
    exact not_mem_of_ne hW A hQ2 hQ3 n23 hv2 (by rw [e2, ← e3]; exact hv3)
  -- the two pairs
  have cut : ∀ P ∈ A.blocks, P.card = 2 → ∀ v ∈ P, ∃ h, P = v ::ₘ {h} := by
    intro P _ cP v hv
    obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hv
    have : T.card = 1 := by rw [hT, Multiset.card_cons] at cP; omega
    obtain ⟨h, rfl⟩ := Multiset.card_eq_one.mp this
    exact ⟨h, hT⟩
  obtain ⟨u1, hu1, lt1⟩ := pairK P1 hP1 c1
  obtain ⟨u2, hu2, lt2⟩ := pairK P2 hP2 c2
  obtain ⟨h, hP1e⟩ := cut P1 hP1 c1 u1 hu1
  obtain ⟨h', hP2e⟩ := cut P2 hP2 c2 u2 hu2
  have hm1 : h ∈ P1 := by rw [hP1e]; simp
  have hm2 : h' ∈ P2 := by rw [hP2e]; simp
  have nu1h : u1 ≠ h := by
    have := nodup_of_mem hW A hP1; rw [hP1e] at this; simpa using this
  have nu2h : u2 ≠ h' := by
    have := nodup_of_mem hW A hP2; rw [hP2e] at this; simpa using this
  have x21 : ∀ v ∈ P2, v ∉ P1 := fun v hv => not_mem_of_ne hW A hP2 hP1 hne21 hv
  have x12 : ∀ v ∈ P1, v ∉ P2 := fun v hv => not_mem_of_ne hW A hP1 hP2 (Ne.symm hne21) hv
  have pos : ∀ v ∈ W, 0 < v.card := fun v hv => Multiset.card_pos.mpr (h0 v hv)
  have ph : 0 < h.card := pos h (memW P1 hP1 h hm1)
  have ph' : 0 < h'.card := pos h' (memW P2 hP2 h' hm2)
  have pu1 : 0 < u1.card := pos u1 (memW P1 hP1 u1 hu1)
  have pu2 : 0 < u2.card := pos u2 (memW P2 hP2 u2 hu2)
  obtain ⟨t1, t2, R1, hMB1, -, le1, E1⟩ := key P1 hP1 {u1} {h} (by simp) (by simp)
    (by rw [hP1e]; simp [Multiset.singleton_add])
  obtain ⟨r1, r2, R2, hMB2, -, le2, E2⟩ := key P2 hP2 {u2} {h'} (by simp) (by simp)
    (by rw [hP2e]; simp [Multiset.singleton_add])
  simp only [Multiset.sum_singleton] at hMB1 le1 E1 hMB2 le2 E2
  have hu2t : u2 = t1 + t2 := by
    have hmem := Multiset.mem_of_le le1 (mem_sub_of_lt lt2)
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with e | e | e
    · exact e
    · exact absurd (e ▸ hu1) (x21 u2 hu2)
    · exact absurd (e ▸ hm1) (x21 u2 hu2)
  have hu1r : u1 = r1 + r2 := by
    have hmem := Multiset.mem_of_le le2 (mem_sub_of_lt lt1)
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with e | e | e
    · exact e
    · exact absurd (e ▸ hu2) (x12 u1 hu1)
    · exact absurd (e ▸ hm2) (x12 u1 hu1)
  have nh : ¬ M.count h < Y.count h := by
    intro hlt
    have hmem := Multiset.mem_of_le le2 (mem_sub_of_lt hlt)
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with e | e | e
    · exact nu1h (hu1r.trans e.symm)
    · exact absurd (e ▸ hu2) (x12 h hm1)
    · exact absurd (e ▸ hm2) (x12 h hm1)
  have nh' : ¬ M.count h' < Y.count h' := by
    intro hlt
    have hmem := Multiset.mem_of_le le1 (mem_sub_of_lt hlt)
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with e | e | e
    · exact nu2h (hu2t.trans e.symm)
    · exact absurd (e ▸ hu1) (x21 h' hm2)
    · exact absurd (e ▸ hm1) (x21 h' hm2)
  -- `h` is one of the two merged values
  have ne_card : ∀ u v : Multiset α, u.card ≠ v.card → u ≠ v := fun u v hc e => hc (by rw [e])
  have find : ∀ (P1 : Multiset (Multiset α)) (u h u' : Multiset α) (t1 t2 : Multiset α),
      0 < u.card → u ≠ h → u' = t1 + t2 → h ≠ u' →
      Y + (t1 ::ₘ t2 ::ₘ {u + h}) = M + ((t1 + t2) ::ₘ u ::ₘ {h}) → ¬ M.count h < Y.count h →
      h = t1 ∨ h = t2 := by
    intro _ u h u' t1 t2 pu nuh hu' nhu E nlt
    by_contra hc
    push Not at hc
    have c := congrArg (Multiset.count h) E
    have n1 : h ≠ u + h := ne_card _ _ (by rw [Multiset.card_add]; omega)
    rw [← hu'] at c
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton, hc.1, hc.2,
      n1, Ne.symm hc.1, Ne.symm hc.2, Ne.symm n1, if_false, Ne.symm nuh, nuh, nhu, Ne.symm nhu,
      if_true] at c
    omega
  have f1 := find P1 u1 h u2 t1 t2 pu1 nu1h hu2t (fun e => x21 u2 hu2 (e ▸ hm1)) E1 nh
  have f2 := find P2 u2 h' u1 r1 r2 pu2 nu2h hu1r (fun e => x12 u1 hu1 (e ▸ hm2)) E2 nh'
  have norm : ∀ (h t1 t2 : Multiset α), h = t1 ∨ h = t2 → ∃ w, t1 + t2 = h + w ∧
      ∀ X : Multiset (Multiset α), t1 ::ₘ t2 ::ₘ X = h ::ₘ w ::ₘ X := by
    intro h t1 t2 hh
    rcases hh with rfl | rfl
    · exact ⟨t2, rfl, fun X => rfl⟩
    · exact ⟨t1, add_comm _ _, fun X => Multiset.cons_swap _ _ _⟩
  obtain ⟨w, hw1, hw2⟩ := norm h t1 t2 f1
  obtain ⟨w', hw1', hw2'⟩ := norm h' r1 r2 f2
  rw [hw2, hw1] at E1
  rw [hw2', hw1'] at E2
  rw [hw2] at hMB1
  rw [hw1] at hu2t
  rw [hw1'] at hu1r
  have E1' : Y + (w ::ₘ {u1 + h}) = M + (u2 ::ₘ {u1}) := by
    apply add_right_cancel (b := {h})
    calc Y + (w ::ₘ {u1 + h}) + {h} = Y + (h ::ₘ w ::ₘ {u1 + h}) := by
          simp only [← Multiset.singleton_add]; abel
      _ = M + ((h + w) ::ₘ u1 ::ₘ {h}) := E1
      _ = M + (u2 ::ₘ {u1}) + {h} := by rw [← hu2t]; simp only [← Multiset.singleton_add]; abel
  have E2' : Y + (w' ::ₘ {u2 + h'}) = M + (u2 ::ₘ {u1}) := by
    apply add_right_cancel (b := {h'})
    calc Y + (w' ::ₘ {u2 + h'}) + {h'} = Y + (h' ::ₘ w' ::ₘ {u2 + h'}) := by
          simp only [← Multiset.singleton_add]; abel
      _ = M + ((h' + w') ::ₘ u2 ::ₘ {h'}) := E2
      _ = M + (u2 ::ₘ {u1}) + {h'} := by rw [← hu1r]; simp only [← Multiset.singleton_add]; abel
  have Eww : (w ::ₘ {u1 + h} : Multiset (Multiset α)) = w' ::ₘ {u2 + h'} :=
    add_left_cancel (E1'.trans E2'.symm)
  have hww : w = w' ∧ u1 + h = u2 + h' := by
    rcases Multiset.cons_eq_cons.mp Eww with ⟨e1, e2⟩ | ⟨-, cs, e1, e2⟩
    · exact ⟨e1, Multiset.singleton_inj.mp e2⟩
    · exfalso
      obtain ⟨e3, -⟩ := (Multiset.singleton_eq_cons_iff _).mp e2
      have := congrArg Multiset.card e3
      rw [hu2t] at this
      simp only [Multiset.card_add] at this
      omega
  obtain ⟨rfl, hs⟩ := hww
  -- where `w` comes from
  have hRest : u1 ::ₘ (A.blocks.erase P1).map Multiset.sum = w ::ₘ R1 := by
    apply (Multiset.cons_inj_right h).mp
    rw [Multiset.cons_swap, hMB1]
  have hwR : w ∈ u1 ::ₘ (A.blocks.erase P1).map Multiset.sum := by rw [hRest]; simp
  have pw : 0 < w.card := by
    have : (h' + w).card = h'.card + w.card := Multiset.card_add _ _
    by_contra hc
    have hw0 : w.card = 0 := by omega
    have : u1 = h' := by rw [hu1r, Multiset.card_eq_zero.mp hw0, add_zero]
    exact x12 u1 hu1 (this ▸ hm2)
  simp only [Multiset.mem_cons, Multiset.mem_map] at hwR
  obtain ⟨G, hG, hGw⟩ : ∃ G ∈ A.blocks.erase P1, G.sum = w := by
    rcases hwR with e | e
    · exfalso
      have := congrArg Multiset.card hu1r
      rw [← e] at this
      simp only [Multiset.card_add] at this
      omega
    · exact e
  obtain ⟨hGP1, hGA⟩ := ((blocks_nodup hW A).mem_erase_iff).mp hG
  have hGP2 : G ≠ P2 := by
    rintro rfl
    rw [hP2e] at hGw
    simp only [Multiset.sum_cons, Multiset.sum_singleton] at hGw
    have := congrArg Multiset.card hGw
    rw [hu2t] at this
    simp only [Multiset.card_add] at this
    omega
  have one : ∀ G ∈ A.blocks, G ≠ P1 → G ≠ P2 → G.card = 1 := by
    intro G hG h1 h2
    rcases hsmall G hG with ⟨a, b⟩
    by_contra hc
    exact three P1 hP1 P2 hP2 G hG c1 c2 (by omega) (Ne.symm hne21) (Ne.symm h1) (Ne.symm h2)
  obtain ⟨w0, hw0⟩ := Multiset.card_eq_one.mp (one G hGA hGP1 hGP2)
  rw [hw0, Multiset.sum_singleton] at hGw
  subst hGw
  -- the shape of `A`
  set S := ((A.blocks.erase P1).erase P2).erase {w0} with hSdef
  have mP2 : P2 ∈ A.blocks.erase P1 := (Multiset.mem_erase_of_ne hne21).mpr hP2
  have mG : ({w0} : Multiset (Multiset α)) ∈ (A.blocks.erase P1).erase P2 := by
    rw [← hw0]; exact (Multiset.mem_erase_of_ne hGP2).mpr hG
  have hAe : A.blocks = P1 ::ₘ P2 ::ₘ {w0} ::ₘ S := by
    rw [hSdef, Multiset.cons_erase mG, Multiset.cons_erase mP2, Multiset.cons_erase hP1]
  have hAn := blocks_nodup hW A
  rw [hAe] at hAn
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hAn
  have hS1 : ∀ G ∈ S, G.card = 1 := by
    intro G hGS
    have hGA' : G ∈ A.blocks := by rw [hAe]; simp [hGS]
    refine one G hGA' ?_ ?_
    · rintro rfl; exact hAn.1.2.2 hGS
    · rintro rfl; exact hAn.2.1.2 hGS
  refine ⟨u1, h, u2, h', w0, S, by rw [hAe, hP1e, hP2e], hS1, ?_, ?_⟩
  · rw [← A.sum_blocks, hAe, hP1e, hP2e]
    simp only [Multiset.sum_cons]
    simp only [← Multiset.singleton_add]; abel
  · have hMe : M = (u1 + h) ::ₘ (u1 + h) ::ₘ w0 ::ₘ S.sum := by
      rw [hM, hAe, hP1e, hP2e]
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_singleton,
        map_sum_card_one S hS1]
      rw [hs]
    rw [hMe] at E1'
    have hsum : u1 + h = h + h' + w0 := by rw [hu1r]; abel
    apply add_right_cancel (b := w0 ::ₘ {u1 + h})
    rw [E1', ← hsum]
    simp only [← Multiset.singleton_add]; abel

end upper4a

end OMA.S_oeis_a369713


namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper4b

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- **(a) Lemma 5 without "no `a + b = c`".** Rank `≥ 3`, or some group with at least three
elements: `Y` is the multiset of group sums of `A`. -/
theorem h5_free {W : Multiset (Multiset α)} (hW : W.Nodup) (h0 : ∀ w ∈ W, w ≠ 0)
    (A : MultisetPartition W) (hrk : A.blocks.card + 2 ≤ W.card)
    (hex : A.blocks.card + 3 ≤ W.card ∨ ∃ G ∈ A.blocks, 3 ≤ G.card) (Y : Multiset (Multiset α))
    (hY : ∀ B : MultisetPartition W, B ⋖ A → ∃ t1 t2 R, B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧
      Y = (t1 + t2) ::ₘ R) :
    Y = A.blocks.map Multiset.sum := by
  rcases h5_ex hW h0 A hrk Y hY with h | ⟨u1, h, u2, h', w, S, hA, hS1, hx, -⟩
  · exact h
  · exfalso
    rcases hex with hc | ⟨G, hG, h3⟩
    · have e1 : S.sum.card = S.card := by
        rw [← map_sum_card_one S hS1, Multiset.card_map]
      have := congrArg Multiset.card hx
      rw [hA] at hc
      simp only [Multiset.card_cons] at this hc
      omega
    · rw [hA] at hG
      simp only [Multiset.mem_cons] at hG
      rcases hG with rfl | rfl | rfl | hG
      · simp at h3
      · simp at h3
      · simp at h3
      · have := hS1 G hG; omega

/-- A partition `{p,q} | {r,s} | singletons` is never above the atoms merging `p` with a singleton
`w` (blocks pairwise different). -/
theorem no_cross {y e z : MultisetPartition t} (hny : y.blocks.Nodup) {p q r s w : Multiset β}
    {X : Multiset (Multiset β)} (hy : y.blocks = p ::ₘ q ::ₘ r ::ₘ s ::ₘ w ::ₘ X)
    (he : IsAt y e p w) (hz : z.blocks = (p + q) ::ₘ (r + s) ::ₘ w ::ₘ X) (hc : e ⋖ z) :
    p + q = r ∨ p + q = s := by
  obtain ⟨X', h1, h2⟩ := he
  have hX' : X' = q ::ₘ r ::ₘ s ::ₘ X := by
    rw [hy] at h1
    have h1' := (Multiset.cons_inj_right p).mp h1
    apply (Multiset.cons_inj_right w).mp
    rw [← h1']
    simp only [← Multiset.singleton_add]; abel
  have hn := hny
  rw [hy] at hn
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  have qw : q ≠ w := hn.2.1.2.2.1
  have rw' : r ≠ w := hn.2.2.1.2.1
  have sw : s ≠ w := hn.2.2.2.1.1
  have hp0 : p ≠ 0 := y.blocks_ne_zero p (by rw [hy]; simp)
  have pp : 0 < p.card := Multiset.card_pos.mpr hp0
  obtain ⟨P, Q, R, -, -, he', hz'⟩ := (covBy_iff_split e z).mp hc
  have E0 : ((P + Q) ::ₘ (p + w) ::ₘ q ::ₘ r ::ₘ ({s} : Multiset (Multiset β))) + X =
      (P ::ₘ Q ::ₘ (p + q) ::ₘ (r + s) ::ₘ ({w} : Multiset (Multiset β))) + X := by
    calc ((P + Q) ::ₘ (p + w) ::ₘ q ::ₘ r ::ₘ ({s} : Multiset (Multiset β))) + X
        = (P + Q) ::ₘ e.blocks := by
          rw [h2, hX']; simp only [← Multiset.singleton_add]; abel
      _ = (P + Q) ::ₘ P ::ₘ Q ::ₘ R := by rw [he']
      _ = P ::ₘ Q ::ₘ z.blocks := by
          rw [hz']; simp only [← Multiset.singleton_add]; abel
      _ = _ := by rw [hz]; simp only [← Multiset.singleton_add]; abel
  have E := add_right_cancel E0
  have hw : w ∈ (P + Q) ::ₘ (p + w) ::ₘ q ::ₘ r ::ₘ ({s} : Multiset (Multiset β)) := by
    rw [E]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hw
  have hPQ : w = P + Q := by
    rcases hw with e | e | e | e | e
    · exact e
    · exfalso
      have := congrArg Multiset.card e
      rw [Multiset.card_add] at this
      omega
    · exact absurd e.symm qw
    · exact absurd e.symm rw'
    · exact absurd e.symm sw
  rw [← hPQ] at E
  have E' : ((p + w) ::ₘ q ::ₘ r ::ₘ ({s} : Multiset (Multiset β))) =
      P ::ₘ Q ::ₘ (p + q) ::ₘ ({r + s} : Multiset (Multiset β)) := by
    apply (Multiset.cons_inj_right w).mp
    rw [E]; simp only [← Multiset.singleton_add]; abel
  have hpq : p + q ∈ (p + w) ::ₘ q ::ₘ r ::ₘ ({s} : Multiset (Multiset β)) := by
    rw [E']; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hpq
  rcases hpq with e | e | e | e
  · exact absurd (add_left_cancel e) qw
  · exfalso
    have := congrArg Multiset.card e
    rw [Multiset.card_add] at this
    omega
  · exact Or.inl e
  · exact Or.inr e

theorem map_sum_ren_one (π : Multiset α → Multiset β) (S : Multiset (Multiset (Multiset α)))
    (h : ∀ G ∈ S, G.card = 1) : (S.map (Multiset.map π)).map Multiset.sum = S.sum.map π := by
  rw [map_sum_card_one, sum_map_map']
  intro G hG
  obtain ⟨H, hH, rfl⟩ := Multiset.mem_map.mp hG
  rw [Multiset.card_map]; exact h H hH

/-- **(c) Transfer.** Blocks of `x` and of `y` pairwise different. If the isomorphism `Φ` agrees on
the atoms with a map `π` of the blocks, then `Φ` agrees with `π` on all of `[x, 1̂]`. -/
theorem transfer (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hny : y.blocks.Nodup) (Φ : Set.Ici x ≃o Set.Ici y) (π : Multiset α → Multiset β)
    (hmapπ : x.blocks.map π = y.blocks)
    (compat : ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b)) :
    ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hmapπ A) := by
  have h0 : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have hcard : x.blocks.card = y.blocks.card := by rw [← hmapπ, Multiset.card_map]
  have fx : ∀ A : MultisetPartition x.blocks, fI x (upMap x A) = x.blocks.card - A.blocks.card := by
    intro A
    simp only [fI, upMap_blocks, Multiset.card_map]
  have fy : ∀ A : MultisetPartition x.blocks,
      fI y (upMap y (ren π hmapπ A)) = x.blocks.card - A.blocks.card := by
    intro A
    show y.blocks.card - ((A.blocks.map (Multiset.map π)).map Multiset.sum).card = _
    simp [hcard]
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
      rcases h5_ex hn h0 A (by omega) Z.1.blocks hY with hYA | ⟨u1, h, u2, h', w, S, hAe, hS1, hx, hZ⟩
      · have hZA : Z = upMap x A := Subtype.ext (MultisetPartition.ext hYA)
        rw [← hZA]
        exact OrderIso.apply_symm_apply Φ _
      · -- the exceptional case (two pairs): impossible
        exfalso
        have nz : ∀ v ∈ x.blocks, v ≠ 0 := h0
        have hh0 : h ≠ 0 := nz h (by rw [hx]; simp)
        have hh'0 : h' ≠ 0 := nz h' (by rw [hx]; simp)
        have add_ne : ∀ p q : Multiset α, p ≠ 0 → p + q ≠ 0 := by
          intro p q hp e
          have := congrArg Multiset.card e
          rw [Multiset.card_add, Multiset.card_zero] at this
          exact hp (Multiset.card_eq_zero.mp (by omega))
        -- the two atoms below `Z`
        have hx1 : x.blocks = h ::ₘ w ::ₘ (u1 ::ₘ u2 ::ₘ h' ::ₘ S.sum) := by
          rw [hx]; simp only [← Multiset.singleton_add]; abel
        have hx2 : x.blocks = h' ::ₘ w ::ₘ (u1 ::ₘ u2 ::ₘ h ::ₘ S.sum) := by
          rw [hx]; simp only [← Multiset.singleton_add]; abel
        obtain ⟨e1, i1, b1⟩ := isAt_exists x hx1
        obtain ⟨e2, i2, b2⟩ := isAt_exists x hx2
        have c1 : e1 ⋖ Z.1 := (covBy_iff_split e1 Z.1).mpr ⟨h + w, h', u1 ::ₘ u2 ::ₘ S.sum,
          add_ne h w hh0, hh'0, by rw [b1]; simp only [← Multiset.singleton_add]; abel,
          by rw [hZ]; congr 1; abel⟩
        have c2 : e2 ⋖ Z.1 := (covBy_iff_split e2 Z.1).mpr ⟨h' + w, h, u1 ::ₘ u2 ::ₘ S.sum,
          add_ne h' w hh'0, hh0, by rw [b2]; simp only [← Multiset.singleton_add]; abel,
          by rw [hZ]; congr 1; abel⟩
        let E1 : Set.Ici x := ⟨e1, i1.cov.le⟩
        let E2 : Set.Ici x := ⟨e2, i2.cov.le⟩
        have hΦZ : Φ Z = upMap y (ren π hmapπ A) := OrderIso.apply_symm_apply Φ _
        have d1 : (Φ E1).1 ⋖ (upMap y (ren π hmapπ A)).1 := by
          rw [← hΦZ]
          exact (covBy_ici_iff y _ _).mp ((apply_covBy_apply_iff Φ).mpr
            ((covBy_ici_iff x E1 Z).mpr c1))
        have d2 : (Φ E2).1 ⋖ (upMap y (ren π hmapπ A)).1 := by
          rw [← hΦZ]
          exact (covBy_ici_iff y _ _).mp ((apply_covBy_apply_iff Φ).mpr
            ((covBy_ici_iff x E2 Z).mpr c2))
        have j1 := compat E1 h w i1
        have j2 := compat E2 h' w i2
        set X := S.sum.map π
        have hX : (upMap y (ren π hmapπ A)).1.blocks =
            (π u1 + π h) ::ₘ (π u2 + π h') ::ₘ π w ::ₘ X := by
          show ((A.blocks.map (Multiset.map π)).map Multiset.sum) = _
          rw [hAe]
          simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
            Multiset.sum_singleton, map_sum_ren_one π S hS1]
          rfl
        have hy : y.blocks = π u1 ::ₘ π h ::ₘ π u2 ::ₘ π h' ::ₘ π w ::ₘ X := by
          rw [← hmapπ, hx]; simp only [Multiset.map_cons]; rfl
        have r1 := no_cross hny (p := π h) (q := π u1) (r := π h') (s := π u2) (w := π w) (X := X)
          (by rw [hy]; simp only [← Multiset.singleton_add]; abel) j1
          (by rw [hX]; simp only [← Multiset.singleton_add, add_comm (π u1), add_comm (π u2)])
          d1
        have r2 := no_cross hny (p := π h') (q := π u2) (r := π h) (s := π u1) (w := π w) (X := X)
          (by rw [hy]; simp only [← Multiset.singleton_add]; abel) j2
          (by rw [hX]; simp only [← Multiset.singleton_add, add_comm (π u1), add_comm (π u2)];
              abel)
          d2
        have pos : ∀ v ∈ y.blocks, 0 < v.card := fun v hv =>
          Multiset.card_pos.mpr (y.blocks_ne_zero v hv)
        have a1 := pos (π h) (by rw [hy]; simp)
        have a2 := pos (π u1) (by rw [hy]; simp)
        have a3 := pos (π h') (by rw [hy]; simp)
        have a4 := pos (π u2) (by rw [hy]; simp)
        rcases r1 with e | e <;> rcases r2 with f | f <;>
          · have k1 := congrArg Multiset.card e
            have k2 := congrArg Multiset.card f
            rw [Multiset.card_add] at k1 k2
            omega
  exact fun A => main _ A rfl

/-- **(c) Corollary: the relations transfer.** Under the hypotheses of `transfer`, a proper relation
`Σ S = Σ T` holds in `x` iff its image under `π` holds in `y`. -/
theorem transfer_rel (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hny : y.blocks.Nodup) (Φ : Set.Ici x ≃o Set.Ici y) (π : Multiset α → Multiset β)
    (hmapπ : x.blocks.map π = y.blocks)
    (compat : ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b)) :
    ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  have main := transfer x y hn hny Φ π hmapπ compat
  have h0 : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  intro S T0 hST hS hT0 hne
  have hRm : x.blocks - (S + T0) ≠ 0 := by
    intro h
    exact hne (le_antisymm hST (tsub_eq_zero_iff_le.mp h))
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hRm
  obtain ⟨Q, hQ⟩ := Multiset.exists_cons_of_mem hr
  have hWd : x.blocks = S + T0 + r ::ₘ Q := by rw [← hQ, add_tsub_cancel_of_le hST]
  have mr : r ∈ x.blocks := by rw [hWd]; simp
  have hr0 : r ≠ 0 := h0 r mr
  have hpr0 : π r ≠ 0 := y.blocks_ne_zero _ (by rw [← hmapπ]; exact Multiset.mem_map_of_mem _ mr)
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
  rw [← ex, ← ey, ← main A1, ← main A2]
  exact Φ.injective.eq_iff.symm

end upper4b

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.h5_ex
#print axioms OMA.S_oeis_a369713.h5_free
#print axioms OMA.S_oeis_a369713.no_cross
#print axioms OMA.S_oeis_a369713.transfer
#print axioms OMA.S_oeis_a369713.transfer_rel
