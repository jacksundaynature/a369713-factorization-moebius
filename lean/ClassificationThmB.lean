import ClassificationLocal3

/-!
# Theorem 6.10 (Theorem B) of the interval classification

For `x`, `y` in normal form and `Φ : ↓x ≅ ↓y`, every bad element lies in a twin pair crossed by
`Φ` (Theorem A), and the pair lies below a union `K` of components of `x̄` of one of the nine kinds
of Theorem 1.2. Ingredients: `theoremA` (`ClassificationA`), `prop66`, `prop67`
(`ClassificationB`), `prop69` (`ClassificationLocal3`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section thmB

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem nineKind_of_kind69 {u v : α} (huv : u ≠ v) {A : Multiset α} (hA : Kind69 u v A) :
    NineKind ({{u, u, v}, A} : Multiset (Multiset α)) := by
  unfold NineKind
  rcases hA with rfl | rfl | rfl | ⟨c, hcu, hcv, rfl⟩ | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, huv, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, huv, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, huv, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨u, v, c, huv, Ne.symm hcu, Ne.symm hcv, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, v, huv, rfl⟩)))))))

omit [DecidableEq β] in
theorem pack_one3 {N : Multiset (Multiset α)} {B : Multiset α} (h : N.sum ≤ B) : Pack N {B} :=
  ⟨{N}, Multiset.sum_singleton _, Multiset.Rel.cons h Multiset.Rel.zero⟩

omit [DecidableEq β] in
theorem le_pure {u : α} {X Y : Multiset α} (hX : ∀ z ∈ X, z = u) (h : X.count u ≤ Y.count u) :
    X ≤ Y := by
  apply le_of_count_ge
  intro z hz
  rw [hX z hz]
  exact h

/-- **Theorem 6.10 (Theorem B).** For `x`, `y` in normal form and `Φ : ↓x ≅ ↓y`, every bad
element `e` lies in a twin pair `(p, q)` of one of the three types, crossed by `Φ`, and the pair
lies below a union `K` of components of `x̄` of one of the nine kinds of Theorem 1.2. -/
theorem theoremB {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x)
    (hbad : IsBad Φ e) :
    ∃ (p q : Set.Iic x) (k : ℕ), (e = p ∨ e = q) ∧
      TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks) ∧
      TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks) ∧
      ∃ K : Multiset (Multiset α), NineKind K ∧ SplitOff (nonunit x.blocks) K ∧
        Pack (nonunit p.1.blocks) K ∧ Pack (nonunit q.1.blocks) K := by
  obtain ⟨p, q, k, he, h1, h3, -, -⟩ := theoremA hxN hyN Φ e hbad
  refine ⟨p, q, k, he, h1, h3, ?_⟩
  rcases h1 with ⟨rfl, u, hp, hq⟩ | ⟨rfl, u, v, huv, hp, hq⟩ | ⟨rfl, u, hp, hq⟩
  · -- type (3)
    obtain ⟨K, hK, hS⟩ := prop66 hxN hyN Φ p q hp hq h3
    refine ⟨K, ?_, hS, ?_⟩
    · unfold NineKind
      rcases hK with rfl | rfl | rfl
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inr (Or.inl ⟨u, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, rfl⟩))
    rw [hp, hq]
    rcases hK with rfl | rfl | rfl
    · refine ⟨pack_single_of_le (E := ({u, u, u, u, u} : Multiset α)) (by simp)
        (le_pure (u := u) (X := ({u, u, u} : Multiset α)) (Y := ({u, u, u, u, u} : Multiset α)) (by simp) (by simp)), pack_one3 ?_⟩
      rw [sum_pair]
      exact le_pure (by simp; tauto) (by simp)
    · exact ⟨pack_single_of_le (E := ({u, u, u} : Multiset α)) (by simp) le_rfl,
        pack_two_members (B := ({u, u, u} : Multiset α)) (C := ({u, u} : Multiset α)) (by simp) (by simp) le_rfl
            (le_pure (u := u) (X := ({u, u} : Multiset α)) (Y := ({u, u, u} : Multiset α)) (by simp) (by simp))⟩
    · exact ⟨pack_single_of_le (E := ({u, u, u} : Multiset α)) (by simp) le_rfl,
        pack_two_members (B := ({u, u, u} : Multiset α)) (C := ({u, u, u} : Multiset α)) (by simp) (by simp)
            (le_pure (u := u) (X := ({u, u} : Multiset α)) (Y := ({u, u, u} : Multiset α)) (by simp) (by simp))
          (le_pure (u := u) (X := ({u, u} : Multiset α)) (Y := ({u, u, u} : Multiset α)) (by simp) (by simp))⟩
  · -- type (2,1)
    obtain ⟨A, hA, hS⟩ := prop69 hxN Φ p q huv hp h3
    refine ⟨_, nineKind_of_kind69 huv hA, hS, ?_⟩
    rw [hp, hq]
    refine ⟨pack_single_of_le (E := ({u, u, v} : Multiset α)) (by simp) le_rfl, ?_⟩
    have uv_le : ({u, v} : Multiset α) ≤ {u, u, v} := Multiset.le_cons_self _ u
    have uu_le : ({u, u} : Multiset α) ≤ {u, u, v} :=
      Multiset.cons_le_cons u (Multiset.singleton_le.mpr (by simp))
    rcases hA with rfl | rfl | rfl | ⟨c, hcu, hcv, rfl⟩ | rfl
    · exact pack_two_members (B := ({u, u, v} : Multiset α)) (by simp) (by simp) le_rfl uv_le
    · exact pk2 (pack_two_members (B := ({u, u, v} : Multiset α)) (by simp) (by simp) le_rfl uu_le)
    · exact pk2 (pack_two_members (B := ({u, u, v} : Multiset α)) (by simp) (by simp)
        (show ({u, v} : Multiset α) ≤ {u, v, v} from
          Multiset.cons_le_cons u (Multiset.singleton_le.mpr (by simp))) uu_le)
    · exact pack_two_members (B := ({u, u, v} : Multiset α)) (by simp) (by simp)
        (show ({u, u} : Multiset α) ≤ {u, u, c} from
          Multiset.cons_le_cons u (Multiset.singleton_le.mpr (by simp))) uv_le
    · exact pack_two_members (B := ({u, u, v} : Multiset α)) (by simp) (by simp) uu_le uv_le
  · -- type (4)
    rcases prop67 hxN hyN Φ p q hp hq h3 with ⟨K, hK, hS⟩ |
        ⟨c, hcu, h4, -, p', q', hp', -, hcr'⟩
    · refine ⟨K, ?_, hS, ?_⟩
      · unfold NineKind
        rcases hK with rfl | rfl
        · exact Or.inl ⟨u, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, rfl⟩)))
      rw [hp, hq]
      rcases hK with rfl | rfl
      · refine ⟨pack_single_of_le (E := ({u, u, u, u, u} : Multiset α)) (by simp)
          (le_pure (u := u) (X := ({u, u, u, u} : Multiset α)) (Y := ({u, u, u, u, u} : Multiset α)) (by simp) (by simp)), pack_one3 ?_⟩
        rw [sum_pair]
        exact le_pure (by simp; tauto) (by simp)
      · exact ⟨pack_single_of_le (E := ({u, u, u, u} : Multiset α)) (by simp) le_rfl,
          pk2 (pack_two_members (B := ({u, u, u, u} : Multiset α)) (C := ({u, u} : Multiset α)) (by simp) (by simp) le_rfl
            (le_pure (u := u) (X := ({u, u, u} : Multiset α)) (Y := ({u, u, u, u} : Multiset α)) (by simp) (by simp)))⟩
    · -- the crossing at `⟨u²c⟩` is excluded: `u⁴` would be a member next to `u²c`
      exfalso
      obtain ⟨A, hA, R, hZ, hR⟩ := prop69 hxN Φ p' q' (Ne.symm hcu) hp' hcr'
      rw [hZ] at h4
      rcases Multiset.mem_add.mp h4 with h | h
      · rcases mem_pair2 h with h | h
        · have := congrArg Multiset.card h; simp at this
        · rcases hA with rfl | rfl | rfl | ⟨d, -, -, rfl⟩ | rfl <;>
            · have := congrArg Multiset.card h; simp at this
      · have h1 := hR _ h {u, u, c} (by simp)
        have h2 : ({u, u} : Multiset α) ≤ {u, u, u, u} ∩ {u, u, c} :=
          Multiset.le_inter
            (le_pure (u := u) (X := ({u, u} : Multiset α)) (Y := {u, u, u, u}) (by simp) (by simp))
            (Multiset.cons_le_cons u (Multiset.singleton_le.mpr (by simp)))
        have h3 := Multiset.card_le_card h2
        have h22 : ({u, u} : Multiset α).card = 2 := rfl
        omega

end thmB

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.theoremB
