import GenSame

/-!
# General intervals: the statements for vectors of natural numbers

The values of the paper are the nonzero vectors of `ℕ^c`. Here Proposition 2.6, Theorem 3.3 and
Theorem 3.5 are stated for `α = Fin c → ℕ`; the hypotheses on the values of the general versions
(a positive additive length, and `3a = 3b → a = b`) hold there.
-/

namespace OMA.S_oeis_a369713.Gen

/-- The sum of the coordinates. -/
def coordSum (c : ℕ) : (Fin c → ℕ) →+ ℕ where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

theorem coordSum_eq_zero {c : ℕ} (v : Fin c → ℕ) (h : coordSum c v = 0) : v = 0 := by
  funext i
  have h' : ∑ i, v i = 0 := h
  exact (Finset.sum_eq_zero_iff.mp h') i (Finset.mem_univ i)

theorem three_smul_cancel {c : ℕ} (a b : Fin c → ℕ) (h : 3 • a = 3 • b) : a = b := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

variable {c : ℕ} {W y : Multiset (Fin c → ℕ)}

/-- **Theorem 3.3** for vectors of natural numbers. -/
theorem lc_ne_nat (hW : 0 ∉ W) (hy : 0 ∉ y) (hsf : SumFree W y) (Z Z' : GInt W y)
    (hZ : NonSimple Z) (hZ' : NonSimple Z') (hne : Z ≠ Z') : LC Z ≠ LC Z' :=
  lc_ne (coordSum c) coordSum_eq_zero hW hy hsf three_smul_cancel Z Z' hZ hZ' hne

/-- **Theorem 3.5** for vectors of natural numbers. -/
theorem same_lc_nat (hW : 0 ∉ W) (hy : 0 ∉ y) (hsf : SumFree W y) (Z Z' : GInt W y)
    (hne : Z ≠ Z') (hr : 2 ≤ W.card - Z.val.card) (hr' : 2 ≤ W.card - Z'.val.card)
    (hEq : LC Z = LC Z') : Forms W Z.val Z'.val ∨ Forms W Z'.val Z.val :=
  same_lc (coordSum c) coordSum_eq_zero hW hy hsf three_smul_cancel Z Z' hne hr hr' hEq

/-- **Proposition 2.6** for vectors of natural numbers. -/
theorem prod_iso_card_nat {W₁ W₂ y₁ y₂ : Multiset (Fin c → ℕ)} (hy : 0 ∉ y₁ + y₂)
    (hP1 : ∀ R, IsReal (W₁ + W₂) (y₁ + y₂) R →
      ∃ R₁ R₂, R = R₁ + R₂ ∧ IsReal W₁ y₁ R₁ ∧ IsReal W₂ y₂ R₂)
    (hP2 : Nat.card (GInt (W₁ + W₂) (y₁ + y₂)) = Nat.card (GInt W₁ y₁) * Nat.card (GInt W₂ y₂)) :
    ∃ e : GInt W₁ y₁ × GInt W₂ y₂ ≃o GInt (W₁ + W₂) (y₁ + y₂),
      ∀ p, (e p).val = p.1.val + p.2.val :=
  prod_iso_card hy hP1 hP2

end OMA.S_oeis_a369713.Gen

#print axioms OMA.S_oeis_a369713.Gen.lc_ne_nat
#print axioms OMA.S_oeis_a369713.Gen.same_lc_nat
#print axioms OMA.S_oeis_a369713.Gen.prod_iso_card_nat
