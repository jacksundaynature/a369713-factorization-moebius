import ClassificationUpperAll

/-!
# The classification of upper intervals in the language of factorizations

For `n, m ≥ 2` and factorizations `x` of `n`, `y` of `m`, the upper intervals `[x, ⊤]` and
`[y, ⊤]` are isomorphic if and only if some injective map of the factors carries the factors of
`x` to those of `y` and keeps every relation `∏ S = ∏ T` between disjoint proper parts, or
both have two factors, or one is `{u, v, v, uv}` (`u ≠ v, v²`) and the other
`{w, v', v', v'²}` (`w ≠ v', v'², v'³`) (`upper_iso_iff_nat`). This is `upper_iso_iff_all`
moved along `factorizationPartitionIso` (a factor `d` ↔ its multiset of prime factors, products
↔ sums).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

/-- `{u, v, v, uv}` with `u ≠ v, v²`. -/
def ExcNA (X : Multiset ℕ) : Prop := ∃ u v, u ≠ v ∧ u ≠ v * v ∧ X = {u, v, v, u * v}

/-- `{w, v, v, v²}` with `w ≠ v, v², v³`. -/
def ExcNB (X : Multiset ℕ) : Prop :=
  ∃ v w, w ≠ v ∧ w ≠ v * v ∧ w ≠ v * v * v ∧ X = {w, v, v, v * v}

/-! ### An order isomorphism restricted to upper sets -/

def iciIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (x : P) :
    Set.Ici x ≃o Set.Ici (e x) where
  toFun z := ⟨e z, e.monotone z.2⟩
  invFun w := ⟨e.symm w, by
    have := e.symm.monotone w.2
    rwa [e.symm_apply_apply] at this⟩
  left_inv z := by simp
  right_inv w := by simp
  map_rel_iff' := by
    intro a b
    show e a ≤ e b ↔ a ≤ b
    exact e.le_iff_le

theorem nonempty_ici_congr {P Q P' Q' : Type*} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] (e : P ≃o P') (f : Q ≃o Q') (x : P) (y : Q) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔ Nonempty (Set.Ici (e x) ≃o Set.Ici (f y)) := by
  constructor
  · rintro ⟨Φ⟩; exact ⟨((iciIso e x).symm.trans Φ).trans (iciIso f y)⟩
  · rintro ⟨Φ⟩; exact ⟨((iciIso e x).trans Φ).trans (iciIso f y).symm⟩

/-! ### Factors and prime factors -/

theorem pfm_prime {d p : ℕ} (hp : p ∈ pfm d) : p.Prime :=
  Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hp)

theorem pfm_inj {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : pfm a = pfm b) : a = b := by
  rw [← prod_pfm ha, h, prod_pfm hb]

section trans

variable {X Y : Multiset ℕ}

theorem pfm_prod_mem (hX : ∀ d ∈ X, 2 ≤ d) {B : Multiset ℕ} (hB : B ∈ X.map pfm) :
    pfm B.prod = B := by
  obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hB
  rw [prod_pfm (by have := hX d hd; omega)]

theorem map_prod_pfm (hX : ∀ d ∈ X, 2 ≤ d) : (X.map pfm).map Multiset.prod = X := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id X]
  exact Multiset.map_congr rfl (fun d hd => prod_pfm (by have := hX d hd; omega))

theorem primes_of_le {B : Multiset ℕ} {A : Multiset (Multiset ℕ)}
    (hA : ∀ C ∈ A, ∀ p ∈ C, p.Prime) (hB : B = A.sum) : ∀ p ∈ B, p.Prime := by
  intro p hp
  subst hB
  induction A using Multiset.induction_on with
  | empty => simp at hp
  | cons C A ih =>
    rw [Multiset.sum_cons, Multiset.mem_add] at hp
    rcases hp with hp | hp
    · exact hA C (Multiset.mem_cons_self C A) p hp
    · exact ih (fun D hD => hA D (Multiset.mem_cons_of_mem hD)) hp

theorem sum_eq_iff_prod {A B : Multiset (Multiset ℕ)} (hA : ∀ C ∈ A, ∀ p ∈ C, p.Prime)
    (hB : ∀ C ∈ B, ∀ p ∈ C, p.Prime) : A.sum = B.sum ↔ A.sum.prod = B.sum.prod := by
  constructor
  · intro h; rw [h]
  · intro h
    rw [← pfm_prod_of_primes A.sum (primes_of_le hA rfl),
      ← pfm_prod_of_primes B.sum (primes_of_le hB rfl), h]

theorem prod_ne_zero_of (hX : ∀ d ∈ X, 2 ≤ d) {S : Multiset ℕ} (hS : S ≤ X) : S.prod ≠ 0 :=
  Multiset.prod_ne_zero (fun h => by have := hX 0 (Multiset.mem_of_le hS h); omega)

theorem sub_of_map (hX : ∀ d ∈ X, 2 ≤ d) {S T : Multiset ℕ} (hle : S + T ≤ X) (hne : S + T ≠ X) :
    S.map pfm + T.map pfm ≠ X.map pfm := by
  intro h
  apply hne
  rw [← map_prod_pfm hX, ← h, ← Multiset.map_add, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id (S + T)]
  exact (Multiset.map_congr rfl (fun d hd =>
    (prod_pfm (d := d) (by have := hX d (Multiset.mem_of_le hle hd); omega)).symm))

/-- **From blocks to factors.** -/
theorem relN_of_relP (hX : ∀ d ∈ X, 2 ≤ d) (hY : ∀ d ∈ Y, 2 ≤ d)
    {π : Multiset ℕ → Multiset ℕ} (h1 : ∀ a ∈ X.map pfm, ∀ b ∈ X.map pfm, π a = π b → a = b)
    (h2 : (X.map pfm).map π = Y.map pfm)
    (h3 : ∀ S T : Multiset (Multiset ℕ), S + T ≤ X.map pfm → S ≠ 0 → T ≠ 0 →
      S + T ≠ X.map pfm → (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) :
    ∃ σ : ℕ → ℕ, (∀ a ∈ X, ∀ b ∈ X, σ a = σ b → a = b) ∧ X.map σ = Y ∧
      ∀ S T : Multiset ℕ, S + T ≤ X → S ≠ 0 → T ≠ 0 → S + T ≠ X →
        (S.prod = T.prod ↔ (S.map σ).prod = (T.map σ).prod) := by
  have memY : ∀ a ∈ X, π (pfm a) ∈ Y.map pfm := fun a ha => by
    rw [← h2]; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ ha)
  have primeY : ∀ C ∈ Y.map pfm, ∀ p ∈ C, p.Prime := by
    intro C hC p hp
    obtain ⟨d, -, rfl⟩ := Multiset.mem_map.mp hC
    exact pfm_prime hp
  refine ⟨fun d => (π (pfm d)).prod, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have e : π (pfm a) = π (pfm b) := by
      rw [← pfm_prod_mem hY (memY a ha), ← pfm_prod_mem hY (memY b hb)]
      exact congrArg pfm hab
    have := h1 _ (Multiset.mem_map_of_mem _ ha) _ (Multiset.mem_map_of_mem _ hb) e
    exact pfm_inj (by have := hX a ha; omega) (by have := hX b hb; omega) this
  · have : X.map (fun d => (π (pfm d)).prod) = ((X.map pfm).map π).map Multiset.prod := by
      simp [Multiset.map_map]
    rw [this, h2, map_prod_pfm hY]
  · intro S T hle hS hT hne
    have hSX : S ≤ X := le_trans le_self_add hle
    have hTX : T ≤ X := le_trans le_add_self hle
    have e1 : S.prod = T.prod ↔ (S.map pfm).sum = (T.map pfm).sum := by
      rw [sum_map_pfm S (fun a ha => by have := hX a (Multiset.mem_of_le hSX ha); omega),
        sum_map_pfm T (fun a ha => by have := hX a (Multiset.mem_of_le hTX ha); omega)]
      exact ⟨fun h => by rw [h], fun h => pfm_inj (prod_ne_zero_of hX hSX)
        (prod_ne_zero_of hX hTX) h⟩
    have hle' : S.map pfm + T.map pfm ≤ X.map pfm := by
      rw [← Multiset.map_add]; exact Multiset.map_le_map hle
    have e2 := h3 (S.map pfm) (T.map pfm) hle' (by simpa using hS) (by simpa using hT)
      (sub_of_map hX hle hne)
    have pS : ∀ C ∈ (S.map pfm).map π, ∀ p ∈ C, p.Prime := by
      intro C hC
      obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hC
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hB
      exact primeY _ (memY d (Multiset.mem_of_le hSX hd))
    have pT : ∀ C ∈ (T.map pfm).map π, ∀ p ∈ C, p.Prime := by
      intro C hC
      obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hC
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hB
      exact primeY _ (memY d (Multiset.mem_of_le hTX hd))
    rw [e1, e2, sum_eq_iff_prod pS pT, prod_sum_gen, prod_sum_gen]
    simp [Multiset.map_map]

theorem primes_of_mem (hX : ∀ d ∈ X, 2 ≤ d) {B : Multiset ℕ} (hB : B ∈ X.map pfm) :
    ∀ p ∈ B, p.Prime := by
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.mp hB
  exact fun p hp => pfm_prime hp

theorem lift_sub (hX : ∀ d ∈ X, 2 ≤ d) {S : Multiset (Multiset ℕ)} (hS : S ≤ X.map pfm) :
    (S.map Multiset.prod).map pfm = S := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id S]
  exact Multiset.map_congr rfl (fun B hB => pfm_prod_mem hX (Multiset.mem_of_le hS hB))

/-- **From factors to blocks.** -/
theorem relP_of_relN (hX : ∀ d ∈ X, 2 ≤ d) (hY : ∀ d ∈ Y, 2 ≤ d)
    {σ : ℕ → ℕ} (h1 : ∀ a ∈ X, ∀ b ∈ X, σ a = σ b → a = b) (h2 : X.map σ = Y)
    (h3 : ∀ S T : Multiset ℕ, S + T ≤ X → S ≠ 0 → T ≠ 0 → S + T ≠ X →
        (S.prod = T.prod ↔ (S.map σ).prod = (T.map σ).prod)) :
    ∃ π : Multiset ℕ → Multiset ℕ,
      (∀ a ∈ X.map pfm, ∀ b ∈ X.map pfm, π a = π b → a = b) ∧ (X.map pfm).map π = Y.map pfm ∧
      ∀ S T : Multiset (Multiset ℕ), S + T ≤ X.map pfm → S ≠ 0 → T ≠ 0 →
        S + T ≠ X.map pfm → (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  have hσ : ∀ d ∈ X, 2 ≤ σ d := fun d hd => hY _ (by rw [← h2]; exact Multiset.mem_map_of_mem _ hd)
  have hprod : ∀ d ∈ X, (pfm d).prod = d := fun d hd => prod_pfm (by have := hX d hd; omega)
  refine ⟨fun B => pfm (σ B.prod), ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hb
    simp only [hprod d hd, hprod e he] at hab
    have := pfm_inj (by have := hσ d hd; omega) (by have := hσ e he; omega) hab
    rw [h1 d hd e he this]
  · rw [Multiset.map_map, ← h2, Multiset.map_map]
    exact Multiset.map_congr rfl (fun d hd => by simp [hprod d hd])
  · intro S T hle hS hT hne
    have hSX : S ≤ X.map pfm := le_trans le_self_add hle
    have hTX : T ≤ X.map pfm := le_trans le_add_self hle
    have mX : (X.map pfm).map Multiset.prod = X := map_prod_pfm hX
    have hle' : S.map Multiset.prod + T.map Multiset.prod ≤ X := by
      rw [← Multiset.map_add, ← mX]; exact Multiset.map_le_map hle
    have hne' : S.map Multiset.prod + T.map Multiset.prod ≠ X := by
      intro h; apply hne
      rw [← lift_sub hX hle, Multiset.map_add, h]
    have e3 := h3 _ _ hle' (by simpa using hS) (by simpa using hT) hne'
    have pS : ∀ C ∈ S, ∀ p ∈ C, p.Prime := fun C hC => primes_of_mem hX (Multiset.mem_of_le hSX hC)
    have pT : ∀ C ∈ T, ∀ p ∈ C, p.Prime := fun C hC => primes_of_mem hX (Multiset.mem_of_le hTX hC)
    have hS'X : S.map Multiset.prod ≤ X := le_trans le_self_add hle'
    have hT'X : T.map Multiset.prod ≤ X := le_trans le_add_self hle'
    have eS : (S.map fun B => pfm (σ B.prod)).sum = pfm ((S.map Multiset.prod).map σ).prod := by
      rw [← sum_map_pfm, Multiset.map_map, Multiset.map_map]; · rfl
      intro a ha
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp ha
      have := hσ d (Multiset.mem_of_le hS'X hd); omega
    have eT : (T.map fun B => pfm (σ B.prod)).sum = pfm ((T.map Multiset.prod).map σ).prod := by
      rw [← sum_map_pfm, Multiset.map_map, Multiset.map_map]; · rfl
      intro a ha
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp ha
      have := hσ d (Multiset.mem_of_le hT'X hd); omega
    have nz : ∀ U : Multiset ℕ, U ≤ X → (U.map σ).prod ≠ 0 := fun U hU =>
      Multiset.prod_ne_zero (fun h => by
        obtain ⟨d, hd, h0⟩ := Multiset.mem_map.mp h
        have := hσ d (Multiset.mem_of_le hU hd); omega)
    rw [eS, eT, sum_eq_iff_prod pS pT, prod_sum_gen, prod_sum_gen, e3]
    exact ⟨fun h => by rw [h], fun h => pfm_inj (nz _ hS'X) (nz _ hT'X) h⟩

theorem excA_iff (hX : ∀ d ∈ X, 2 ≤ d) : ExcPA (X.map pfm) ↔ ExcNA X := by
  constructor
  · rintro ⟨u, v, huv, hu2, h⟩
    have hp : ∀ B ∈ X.map pfm, ∀ p ∈ B, p.Prime := fun B hB => primes_of_mem hX hB
    rw [h] at hp
    have pu : ∀ p ∈ u, p.Prime := hp u (by simp)
    have pv : ∀ p ∈ v, p.Prime := hp v (by simp)
    refine ⟨u.prod, v.prod, ?_, ?_, ?_⟩
    · intro e; apply huv
      rw [← pfm_prod_of_primes u pu, e, pfm_prod_of_primes v pv]
    · intro e; apply hu2
      rw [← pfm_prod_of_primes u pu, e, ← Multiset.prod_add,
        pfm_prod_of_primes (v + v) (fun p hp => by
          rcases Multiset.mem_add.mp hp with hp | hp <;> exact pv p hp)]
    · rw [← map_prod_pfm hX, h]; simp
  · rintro ⟨a, b, hab, ha2, h⟩
    have h2 : ∀ d ∈ X, 2 ≤ d := hX
    rw [h] at h2
    have pa : 2 ≤ a := h2 a (by simp)
    have pb : 2 ≤ b := h2 b (by simp)
    refine ⟨pfm a, pfm b, fun e => hab (pfm_inj (by omega) (by omega) e), fun e => ha2 ?_, ?_⟩
    · rw [← pfm_mul (by omega) (by omega)] at e
      exact pfm_inj (by omega) (by positivity) e
    · rw [h]; simp [pfm_mul (show a ≠ 0 by omega) (show b ≠ 0 by omega)]

theorem excB_iff (hX : ∀ d ∈ X, 2 ≤ d) : ExcPB (X.map pfm) ↔ ExcNB X := by
  constructor
  · rintro ⟨v, w, h1, h2, h3, h⟩
    have hp : ∀ B ∈ X.map pfm, ∀ p ∈ B, p.Prime := fun B hB => primes_of_mem hX hB
    rw [h] at hp
    have pw : ∀ p ∈ w, p.Prime := hp w (by simp)
    have pv : ∀ p ∈ v, p.Prime := hp v (by simp)
    have pvv : ∀ p ∈ v + v, p.Prime := fun p hp =>
      by rcases Multiset.mem_add.mp hp with hp | hp <;> exact pv p hp
    have pvvv : ∀ p ∈ v + v + v, p.Prime := fun p hp =>
      by rcases Multiset.mem_add.mp hp with hp | hp
         · exact pvv p hp
         · exact pv p hp
    refine ⟨v.prod, w.prod, ?_, ?_, ?_, ?_⟩
    · intro e; apply h1
      rw [← pfm_prod_of_primes w pw, e, pfm_prod_of_primes v pv]
    · intro e; apply h2
      rw [← pfm_prod_of_primes w pw, e, ← Multiset.prod_add, pfm_prod_of_primes _ pvv]
    · intro e; apply h3
      rw [← pfm_prod_of_primes w pw, e, ← Multiset.prod_add, ← Multiset.prod_add,
        pfm_prod_of_primes _ pvvv]
    · rw [← map_prod_pfm hX, h]; simp
  · rintro ⟨v, w, h1, h2, h3, h⟩
    have hh : ∀ d ∈ X, 2 ≤ d := hX
    rw [h] at hh
    have pw : 2 ≤ w := hh w (by simp)
    have pv : 2 ≤ v := hh v (by simp)
    have v0 : v ≠ 0 := by omega
    refine ⟨pfm v, pfm w, fun e => h1 (pfm_inj (by omega) v0 e), fun e => h2 ?_,
      fun e => h3 ?_, ?_⟩
    · rw [← pfm_mul v0 v0] at e
      exact pfm_inj (by omega) (by positivity) e
    · rw [← pfm_mul v0 v0, ← pfm_mul (by positivity) v0] at e
      exact pfm_inj (by omega) (by positivity) e
    · rw [h]; simp [pfm_mul v0 v0]

end trans

/-! ### The classification -/

/-- **The classification of upper intervals of factorizations.** -/
theorem upper_iso_iff_nat {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (x : Factorization n)
    (y : Factorization m) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      (∃ σ : ℕ → ℕ, (∀ a ∈ x.val, ∀ b ∈ x.val, σ a = σ b → a = b) ∧ x.val.map σ = y.val ∧
        ∀ S T : Multiset ℕ, S + T ≤ x.val → S ≠ 0 → T ≠ 0 → S + T ≠ x.val →
          (S.prod = T.prod ↔ (S.map σ).prod = (T.map σ).prod)) ∨
      (x.val.card = 2 ∧ y.val.card = 2) ∨
      (ExcNA x.val ∧ ExcNB y.val) ∨ (ExcNB x.val ∧ ExcNA y.val) := by
  have hX : ∀ d ∈ x.val, 2 ≤ d := fun d hd => factorization_factors x.property d hd
  have hY : ∀ d ∈ y.val, 2 ≤ d := fun d hd => factorization_factors y.property d hd
  have hs : (n.primeFactorsList : Multiset ℕ) ≠ 0 := by
    simp only [ne_eq, Multiset.coe_eq_zero, Nat.primeFactorsList_eq_nil]; omega
  have ht : (m.primeFactorsList : Multiset ℕ) ≠ 0 := by
    simp only [ne_eq, Multiset.coe_eq_zero, Nat.primeFactorsList_eq_nil]; omega
  rw [nonempty_ici_congr (factorizationPartitionIso (by omega : 0 < n))
    (factorizationPartitionIso (by omega : 0 < m)) x y, upper_iso_iff_all _ _ hs ht]
  change (∃ π : Multiset ℕ → Multiset ℕ,
        (∀ a ∈ x.val.map pfm, ∀ b ∈ x.val.map pfm, π a = π b → a = b) ∧
        (x.val.map pfm).map π = y.val.map pfm ∧
        ∀ S T : Multiset (Multiset ℕ), S + T ≤ x.val.map pfm → S ≠ 0 → T ≠ 0 →
          S + T ≠ x.val.map pfm → (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) ∨
      ((x.val.map pfm).card = 2 ∧ (y.val.map pfm).card = 2) ∨
      (ExcPA (x.val.map pfm) ∧ ExcPB (y.val.map pfm)) ∨
      (ExcPB (x.val.map pfm) ∧ ExcPA (y.val.map pfm)) ↔ _
  rw [Multiset.card_map, Multiset.card_map, excA_iff hX, excA_iff hY, excB_iff hX, excB_iff hY]
  constructor
  · rintro (⟨π, h1, h2, h3⟩ | h | h | h)
    · exact Or.inl (relN_of_relP hX hY h1 h2 h3)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨σ, h1, h2, h3⟩ | h | h | h)
    · exact Or.inl (relP_of_relN hX hY h1 h2 h3)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.upper_iso_iff_nat
