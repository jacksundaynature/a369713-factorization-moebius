import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cover
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Finset.NatDivisors

-- Declarations below, up to the section "Theorem 7.1", are copied verbatim from RankNumbers4.lean.

namespace OMA.S_oeis_a369713

def factorizations (n : ℕ) : Finset (Multiset ℕ) :=
  (((Finset.range (n + 1)).biUnion fun k =>
    ((Finset.Icc 2 n).sym k).image Sym.toMultiset).filter fun f => f.prod = n)

def Refines (x y : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.sum = x ∧ blocks.map Multiset.prod = y

theorem refines_refl (x : Multiset ℕ) : Refines x x := by
  refine ⟨x.map (fun a => ({a} : Multiset ℕ)), ?_, ?_⟩
  · exact Multiset.sum_map_singleton x
  · simp

theorem refines_singleton (x : Multiset ℕ) : Refines x {x.prod} := by
  exact ⟨{x}, by simp, by simp⟩

private theorem map_split {α β : Type*} (f : α → β) (s : Multiset α)
    (u v : Multiset β) (h : s.map f = u + v) :
    ∃ a b, s = a + b ∧ a.map f = u ∧ b.map f = v := by
  classical
  induction u using Multiset.induction_on generalizing s with
  | empty => exact ⟨0, s, by simp, by simp, by simpa using h⟩
  | cons c u ih =>
    have hc : c ∈ s.map f := by rw [h]; simp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    have ht : t.map f = u + v := by simpa using h
    obtain ⟨a', b, rfl, ha', hb⟩ := ih t ht
    exact ⟨a ::ₘ a', b, by simp, by simp [ha'], hb⟩

private theorem prod_sum (s : Multiset (Multiset ℕ)) :
    s.sum.prod = (s.map Multiset.prod).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem refines_group (c b : Multiset (Multiset ℕ))
    (h : b.map Multiset.prod = c.sum) : Refines b.sum (c.map Multiset.prod) := by
  induction c using Multiset.induction_on generalizing b with
  | empty =>
    have hb : b = 0 := by simpa using h
    subst b
    exact ⟨0, by simp, by simp⟩
  | cons a c ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split Multiset.prod b a c.sum (by simpa using h)
    obtain ⟨d, hd, he⟩ := ih v hv
    refine ⟨u.sum ::ₘ d, ?_, ?_⟩
    · simp [hd]
    · simp [he, prod_sum, hu]

theorem refines_trans {x y z : Multiset ℕ} (hxy : Refines x y)
    (hyz : Refines y z) : Refines x z := by
  obtain ⟨b, rfl, hb⟩ := hxy
  obtain ⟨c, hc, rfl⟩ := hyz
  exact refines_group c b (hb.trans hc.symm)

theorem factorization_factors {n : ℕ} {x : Multiset ℕ}
    (hx : x ∈ factorizations n) : ∀ a ∈ x, 2 ≤ a := by
  obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  intro a ha
  exact (Finset.mem_Icc.mp (Finset.mem_sym_iff.mp hs a ha)).1

private theorem blocks_card (b : Multiset (Multiset ℕ))
    (hb : ∀ s ∈ b, s ≠ 0) :
    b.card ≤ b.sum.card ∧ (b.card = b.sum.card → b.map Multiset.prod = b.sum) := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons s b ih =>
    have hs : s ≠ 0 := hb s (by simp)
    have hsc : 0 < s.card := Multiset.card_pos.mpr hs
    obtain ⟨hle, heq⟩ := ih (fun t ht => hb t (by simp [ht]))
    constructor
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
      omega
    · intro he
      have hsc1 : s.card = 1 := by
        simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add] at he
        omega
      have hbc : b.card = b.sum.card := by
        simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add] at he
        omega
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hsc1
      simp [heq hbc]

theorem refines_card {n : ℕ} {x y : Multiset ℕ}
    (hy : y ∈ factorizations n) (h : Refines x y) :
    y.card ≤ x.card ∧ (y.card = x.card → x = y) := by
  obtain ⟨b, rfl, rfl⟩ := h
  have hb : ∀ s ∈ b, s ≠ 0 := by
    intro s hs he
    have hp := factorization_factors hy s.prod (Multiset.mem_map_of_mem _ hs)
    simp [he] at hp
  simpa using (blocks_card b hb).imp_right (fun h he => (h he).symm)

theorem refines_antisymm {n : ℕ} {x y : Multiset ℕ}
    (hx : x ∈ factorizations n) (hy : y ∈ factorizations n)
    (hxy : Refines x y) (hyx : Refines y x) : x = y := by
  obtain ⟨hle, he⟩ := refines_card hy hxy
  exact he (Nat.le_antisymm hle (refines_card hx hyx).1)

def top (n : ℕ) : Multiset ℕ := if n = 1 then 0 else {n}

theorem factorization_prod {n : ℕ} {x : Multiset ℕ}
    (hx : x ∈ factorizations n) : x.prod = n := (Finset.mem_filter.mp hx).2

theorem factorization_one {x : Multiset ℕ} (hx : x ∈ factorizations 1) : x = 0 := by
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro a ha
  have hd : a ∣ 1 := by simpa [factorization_prod hx] using Multiset.dvd_prod ha
  have ha1 : a = 1 := Nat.dvd_one.mp hd
  have ha2 := factorization_factors hx a ha
  omega

theorem refines_top {n : ℕ} {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    Refines x (top n) := by
  by_cases hn : n = 1
  · subst n
    simpa [top, factorization_one hx] using refines_refl (0 : Multiset ℕ)
  · simpa [top, hn, factorization_prod hx] using refines_singleton x

theorem mem_factorizations_of {n : ℕ} {x : Multiset ℕ}
    (hc : x.card ≤ n) (hf : ∀ a ∈ x, 2 ≤ a ∧ a ≤ n) (hp : x.prod = n) :
    x ∈ factorizations n := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨x.card, Finset.mem_range.mpr (by omega), ?_⟩, hp⟩
  apply Finset.mem_image.mpr
  exact ⟨Sym.mk x rfl, Finset.mem_sym_iff.mpr (fun a ha => Finset.mem_Icc.mpr (hf a ha)), rfl⟩

theorem top_mem {n : ℕ} (hn : 0 < n) : top n ∈ factorizations n := by
  by_cases h : n = 1
  · subst n
    apply mem_factorizations_of
    · simp [top]
    · simp [top]
    · simp [top]
  · apply mem_factorizations_of
    · simp [top, h]; omega
    · intro a ha
      have ha' : a = n := by simpa [top, h] using ha
      subst a
      omega
    · simp [top, h]

def Factorization (n : ℕ) := {x // x ∈ factorizations n}

instance factorizationPartialOrder (n : ℕ) : PartialOrder (Factorization n) where
  le x y := Refines x.val y.val
  lt x y := Refines x.val y.val ∧ ¬ Refines y.val x.val
  le_refl x := refines_refl x.val
  le_trans _ _ _ := refines_trans
  le_antisymm x y hxy hyx := Subtype.ext (refines_antisymm x.property y.property hxy hyx)

open Classical in

instance factorizationOrderTop (n : ℕ) [Fact (0 < n)] : OrderTop (Factorization n) where
  top := ⟨top n, top_mem (Fact.out : 0 < n)⟩
  le_top x := refines_top x.property

private theorem good_prod_pos {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) : 0 < x.prod :=
  Multiset.prod_pos (fun t ht => lt_of_lt_of_le (by omega : 0 < 2) (hx t ht))

private theorem good_card_le_prod {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) : x.card ≤ x.prod := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons t x ih =>
    have ht : 2 ≤ t := hx t (by simp)
    have hx' : ∀ a ∈ x, 2 ≤ a := fun a ha => hx a (by simp [ha])
    have hi := ih hx'
    have hp := good_prod_pos hx'
    simp only [Multiset.card_cons, Multiset.prod_cons]
    nlinarith

theorem mem_factorizations_iff {n : ℕ} {x : Multiset ℕ} : x ∈ factorizations n ↔ x.prod = n ∧ ∀ t ∈ x, 2 ≤ t := by
  constructor
  · intro hx
    exact ⟨factorization_prod hx, factorization_factors hx⟩
  · rintro ⟨hp, hf⟩
    apply mem_factorizations_of
    · simpa [hp] using good_card_le_prod hf
    · intro t ht
      exact ⟨hf t ht, hp ▸ Nat.le_of_dvd (good_prod_pos hf) (Multiset.dvd_prod ht)⟩
    · exact hp

lemma refines_add {x y u v : Multiset ℕ} (hxy : Refines x y) (huv : Refines u v) :
    Refines (x + u) (y + v) := by
  obtain ⟨b, rfl, rfl⟩ := hxy
  obtain ⟨c, rfl, rfl⟩ := huv
  exact ⟨b + c, by simp, by simp⟩

attribute [local irreducible] factorizations

open Classical

open Classical

open Classical

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The least factorization consists of all prime factors, with multiplicity. -/
def factorizationBottom {n : ℕ} (hn : 0 < n) : Factorization n :=
  ⟨(n.primeFactorsList : Multiset ℕ), mem_factorizations_iff.mpr
    ⟨Nat.prod_primeFactorsList hn.ne', fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le⟩⟩

private lemma primeFactorsList_refines {s : Multiset ℕ} (hs : ∀ a ∈ s, 2 ≤ a) :
    Refines (s.prod.primeFactorsList : Multiset ℕ) s := by
  induction s using Multiset.induction_on with
  | empty => simpa using refines_refl (0 : Multiset ℕ)
  | cons a s ih =>
    have ha : 2 ≤ a := hs a (by simp)
    have hsg : ∀ b ∈ s, 2 ≤ b := fun b hb => hs b (by simp [hb])
    have hp : ((a * s.prod).primeFactorsList : Multiset ℕ) =
        (a.primeFactorsList : Multiset ℕ) + (s.prod.primeFactorsList : Multiset ℕ) := by
      exact Quot.sound (Nat.perm_primeFactorsList_mul (by omega) (good_prod_pos hsg).ne')
    have hsingle : Refines (a.primeFactorsList : Multiset ℕ) {a} := by
      simpa [Nat.prod_primeFactorsList (by omega : a ≠ 0)] using
        refines_singleton (a.primeFactorsList : Multiset ℕ)
    simpa [Multiset.prod_cons, hp] using refines_add hsingle (ih hsg)

lemma factorizationBottom_le {n : ℕ} (hn : 0 < n) (x : Factorization n) :
    factorizationBottom hn ≤ x := by
  have hh := primeFactorsList_refines (factorization_factors x.property)
  rw [factorization_prod x.property] at hh
  exact hh

instance factorizationOrderBot (n : ℕ) [Fact (0 < n)] : OrderBot (Factorization n) where
  bot := factorizationBottom Fact.out
  bot_le := factorizationBottom_le Fact.out

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The rank number `W_k(n)`: the number of unordered factorizations of `n` into exactly `k`
factors larger than one. -/
def rankNumber (n k : ℕ) : ℕ :=
  ((factorizations n).filter (fun x => x.card = k)).card

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

private lemma sum_choose_diag (r e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), (i + r).choose i = (e + r + 1).choose e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, show e + 1 + r + 1 = (e + r + 1) + 1 by ring,
      Nat.choose_succ_succ', show e + 1 + r = e + r + 1 by ring]

/-- `ζ^{r+1}(p^e) = C(e + r, e)`. -/
theorem zeta_pow_succ_prime_pow {p : ℕ} (hp : p.Prime) (r e : ℕ) :
    (ArithmeticFunction.zeta ^ (r + 1) : ArithmeticFunction ℕ) (p ^ e) = (e + r).choose e := by
  induction r generalizing e with
  | zero =>
    simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
  | succ r ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [ih]
    rw [sum_choose_diag, show e + (r + 1) = e + r + 1 by ring]

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The statement of Theorem 7.1 of the report: for `k ≥ 2` and
`d ≥ d₀(k) = ⌈max{(k+1) ln((k+1)!), k² ln 16}⌉`, every `N` with `d` distinct prime factors
satisfies `W_k(N)^2 ≥ W_{k-1}(N) W_{k+1}(N)`. Its proof in the report uses the slot-Burnside
formula (Proposition 2.2) and the bounds (6.3)–(6.5), which are not formalized here; this
declaration only records the statement. -/
def ManyColoursStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ N : ℕ, N ≠ 0 →
    ⌈max (((k : ℝ) + 1) * Real.log ((k + 1).factorial)) ((k : ℝ) ^ 2 * Real.log 16)⌉₊ ≤
      N.primeFactors.card →
    rankNumber N (k - 1) * rankNumber N (k + 1) ≤ rankNumber N k ^ 2

end OMA.S_oeis_a369713

/-! ## Theorem 7.1 (many colours), proved without a computer

The proof below follows Section 7 of the paper but replaces the slot-Burnside formula
(Proposition 2.2) by two direct counting bounds for the ordered tuples:

* lower bound: `M_{q+1} ≤ (q+1)! W_{q+1} + (q+1) M_q`;
* upper bound: `(q+1)! W_{q+1} ≤ M_{q+1} + (q+1)! M_q`,

where `M_q = ζ^q(N)` is the number of ordered `q`-tuples of positive integers with product `N`.
Together with `(q+1)^d M_q ≤ q^d M_{q+1}` (the bound (6.5)) and
`k^{2d} M_{k-1} M_{k+1} ≤ (k^2-1)^d M_k^2` (the bound for `P` in (6.4)), where `d = ω(N)`,
this gives the theorem for `d ≥ d₀(k)`. -/

namespace OMA.S_oeis_a369713

/-- Ordered `q`-tuples (as lists) of positive integers with product `N`. -/
def tuples : ℕ → ℕ → Finset (List ℕ)
  | 0, N => if N = 1 then {[]} else ∅
  | q + 1, N => N.divisors.biUnion fun a => (tuples q (N / a)).image (List.cons a)

theorem mem_tuples {q N : ℕ} {l : List ℕ} :
    l ∈ tuples q N ↔ l.length = q ∧ l.prod = N ∧ N ≠ 0 := by
  induction q generalizing N l with
  | zero =>
    simp only [tuples]
    split_ifs with h
    · subst h
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hl, -, -⟩
        exact List.length_eq_zero_iff.mp hl
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hl, hp, -⟩
      rw [List.length_eq_zero_iff] at hl
      subst hl
      exact h hp.symm
  | succ q ih =>
    simp only [tuples, Finset.mem_biUnion, Finset.mem_image, Nat.mem_divisors, ih]
    constructor
    · rintro ⟨a, ⟨hadvd, hN⟩, l', ⟨hl', hp', -⟩, rfl⟩
      refine ⟨by simp [hl'], ?_, hN⟩
      rw [List.prod_cons, hp', Nat.mul_div_cancel' hadvd]
    · rintro ⟨hl, hp, hN⟩
      cases l with
      | nil => simp at hl
      | cons a l' =>
        rw [List.prod_cons] at hp
        have ha : 0 < a := by
          rcases Nat.eq_zero_or_pos a with h0 | h0
          · rw [h0, zero_mul] at hp
            exact absurd hp.symm hN
          · exact h0
        have hl'0 : l'.prod ≠ 0 := by
          intro h
          rw [h, mul_zero] at hp
          exact hN hp.symm
        refine ⟨a, ⟨⟨l'.prod, hp.symm⟩, hN⟩, l', ⟨by simpa using hl, ?_, ?_⟩, rfl⟩
        · rw [← hp, Nat.mul_div_cancel_left _ ha]
        · rw [← hp, Nat.mul_div_cancel_left _ ha]
          exact hl'0

/-- The number of ordered `q`-tuples with product `N` is `ζ^q(N)`. -/
theorem card_tuples (q N : ℕ) :
    (tuples q N).card = (ArithmeticFunction.zeta ^ q : ArithmeticFunction ℕ) N := by
  induction q generalizing N with
  | zero =>
    simp only [tuples, pow_zero, ArithmeticFunction.one_apply]
    split_ifs with h <;> simp
  | succ q ih =>
    rw [tuples, Finset.card_biUnion, pow_succ, ArithmeticFunction.mul_zeta_apply,
      ← Nat.sum_div_divisors]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.card_image_of_injective _ List.cons_injective, ih,
        Nat.div_div_self (Nat.dvd_of_mem_divisors ha) (Nat.mem_divisors.mp ha).2]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl hl'
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hl'
      exact hab (List.cons_eq_cons.mp hy).1.symm

/-- An inequality between multiplicative functions at prime powers propagates, with one factor
per distinct prime. -/
theorem pow_omega_mul_le {f g : ArithmeticFunction ℕ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (α β : ℕ)
    (h : ∀ p a : ℕ, p.Prime → 1 ≤ a → α * f (p ^ a) ≤ β * g (p ^ a)) (N : ℕ) (hN : N ≠ 0) :
    α ^ N.primeFactors.card * f N ≤ β ^ N.primeFactors.card * g N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases eq_or_ne N 1 with rfl | h1
  · simp [hf.map_one, hg.map_one]
  have hp : N.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨a, m, hm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN N.minFac hp.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hNm
    exact hN hNm
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, pow_zero, one_mul] at hNm
      exact absurd (hNm ▸ Nat.minFac_dvd N) hm
    · exact h0
  have hcop : Nat.Coprime (N.minFac ^ a) m :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
  have hlt : m < N := by
    have h2 : 2 ≤ N.minFac ^ a :=
      le_trans hp.two_le (Nat.le_self_pow (by omega) _)
    rw [hNm]
    nlinarith [Nat.pos_of_ne_zero hm0]
  have hcard : N.primeFactors.card = m.primeFactors.card + 1 := by
    rw [hNm, Nat.Coprime.primeFactors_mul hcop, Nat.primeFactors_prime_pow (by omega) hp,
      Finset.card_union_of_disjoint]
    · simp [add_comm]
    · rw [Finset.disjoint_singleton_left]
      intro hmem
      exact hm (Nat.dvd_of_mem_primeFactors hmem)
  have key := Nat.mul_le_mul (h _ a hp ha) (ih m hlt hm0)
  rw [hcard, hNm, hf.map_mul_of_coprime hcop, hg.map_mul_of_coprime hcop]
  calc α ^ (m.primeFactors.card + 1) * (f (N.minFac ^ a) * f m)
      = α * f (N.minFac ^ a) * (α ^ m.primeFactors.card * f m) := by ring
    _ ≤ β * g (N.minFac ^ a) * (β ^ m.primeFactors.card * g m) := key
    _ = β ^ (m.primeFactors.card + 1) * (g (N.minFac ^ a) * g m) := by ring

theorem choose_step (r a : ℕ) : (r + 1) * (a + r + 1).choose a = (a + r + 1) * (a + r).choose a := by
  have h1 : (a + r + 1).choose a = (a + r + 1).choose (r + 1) := by
    rw [show a + r + 1 = a + (r + 1) by ring, Nat.choose_symm_add]
  have h2 : (a + r).choose a = (a + r).choose r := Nat.choose_symm_add
  have h3 := Nat.add_one_mul_choose_eq (a + r) r
  rw [h1, h2]
  linarith

/-- The bound (6.5) in multiplied-out form: `(q+1)^d ζ^q(N) ≤ q^d ζ^{q+1}(N)`, `d = ω(N)`. -/
theorem zeta_pow_ratio (q N : ℕ) (hN : N ≠ 0) :
    (q + 1) ^ N.primeFactors.card * (ArithmeticFunction.zeta ^ q : ArithmeticFunction ℕ) N ≤
      q ^ N.primeFactors.card * (ArithmeticFunction.zeta ^ (q + 1) : ArithmeticFunction ℕ) N := by
  refine pow_omega_mul_le (ArithmeticFunction.isMultiplicative_zeta.pow)
    (ArithmeticFunction.isMultiplicative_zeta.pow) _ _ ?_ N hN
  intro p a hp ha
  cases q with
  | zero =>
    simp [hp.one_lt.ne', show a ≠ 0 by omega]
  | succ r =>
    rw [zeta_pow_succ_prime_pow hp, show r + 1 + 1 = (r + 1) + 1 by rfl,
      zeta_pow_succ_prime_pow hp]
    have h := choose_step r a
    rw [show a + (r + 1) = a + r + 1 by ring, h]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The bound for `P` in (6.4), multiplied out: with `k = j + 2` and `d = ω(N)`,
`(k^2)^d ζ^{k-1}(N) ζ^{k+1}(N) ≤ ((k-1)(k+1))^d (ζ^k(N))^2`. -/
theorem zeta_pow_logconcave (j N : ℕ) (hN : N ≠ 0) :
    ((j + 2) ^ 2) ^ N.primeFactors.card *
        ((ArithmeticFunction.zeta ^ (j + 1) : ArithmeticFunction ℕ) N *
          (ArithmeticFunction.zeta ^ (j + 3) : ArithmeticFunction ℕ) N) ≤
      ((j + 1) * (j + 3)) ^ N.primeFactors.card *
        ((ArithmeticFunction.zeta ^ (j + 2) : ArithmeticFunction ℕ) N *
          (ArithmeticFunction.zeta ^ (j + 2) : ArithmeticFunction ℕ) N) := by
  have hz := fun r => (ArithmeticFunction.isMultiplicative_zeta.pow (k := r))
  have := pow_omega_mul_le ((hz (j + 1)).pmul (hz (j + 3))) ((hz (j + 2)).pmul (hz (j + 2)))
    ((j + 2) ^ 2) ((j + 1) * (j + 3)) ?_ N hN
  · simpa only [ArithmeticFunction.pmul_apply] using this
  intro p a hp ha
  simp only [ArithmeticFunction.pmul_apply]
  rw [zeta_pow_succ_prime_pow hp, show j + 3 = (j + 2) + 1 by rfl, zeta_pow_succ_prime_pow hp,
    show j + 2 = (j + 1) + 1 by rfl, zeta_pow_succ_prime_pow hp]
  have hB1 := choose_step j a
  have hB2 := choose_step (j + 1) a
  rw [show a + (j + 1) = a + j + 1 by ring] at *
  rw [show a + (j + 1 + 1) = a + j + 1 + 1 by ring]
  rw [show a + j + 1 + 1 = a + (j + 1) + 1 by ring] at hB2 ⊢
  rw [show a + (j + 1) = a + j + 1 by ring] at hB2 ⊢
  set c := (a + j).choose a
  set B1 := (a + j + 1).choose a
  set B2 := (a + j + 1 + 1).choose a
  calc (j + 2) ^ 2 * (c * B2) = (j + 2) * c * ((j + 1 + 1) * B2) := by ring
    _ = (j + 2) * (a + j + 1 + 1) * (c * B1) := by rw [hB2]; ring
    _ ≤ (j + 3) * (a + j + 1) * (c * B1) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (j + 3) * B1 * ((j + 1) * B1) := by rw [hB1]; ring
    _ = (j + 1) * (j + 3) * (B1 * B1) := by ring


theorem eraseIdx_idxOf_one (l : List ℕ) (h : 1 ∈ l) :
    (l.eraseIdx (l.idxOf 1)).insertIdx (l.idxOf 1) 1 = l ∧
      (l.eraseIdx (l.idxOf 1)).prod = l.prod ∧ (l.eraseIdx (l.idxOf 1)).length + 1 = l.length := by
  have hi : l.idxOf 1 < l.length := List.idxOf_lt_length_of_mem h
  have e : (l.eraseIdx (l.idxOf 1)).insertIdx (l.idxOf 1) 1 = l := by
    conv_rhs => rw [← List.insertIdx_eraseIdx_getElem hi]
    simp [List.getElem_idxOf]
  have hp := List.perm_insertIdx 1 (l.eraseIdx (l.idxOf 1)) (i := l.idxOf 1)
    (by rw [List.length_eraseIdx_of_lt hi]; omega)
  rw [e] at hp
  exact ⟨e, by rw [hp.prod_eq, List.prod_cons, one_mul], by rw [List.length_eraseIdx_of_lt hi]; omega⟩

/-- Lower counting bound (replaces the lower half of (6.3)):
`M_{q+1} ≤ (q+1)! W_{q+1} + (q+1) M_q`. -/
theorem card_tuples_le (q N : ℕ) :
    (tuples (q + 1) N).card ≤
      (q + 1).factorial * rankNumber N (q + 1) + (q + 1) * (tuples q N).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (fun l : List ℕ => ∀ x ∈ l, 2 ≤ x)]
  apply Nat.add_le_add
  · set S := (tuples (q + 1) N).filter (fun l : List ℕ => ∀ x ∈ l, 2 ≤ x)
    have hsub : S.image (fun l : List ℕ => (l : Multiset ℕ)) ⊆
        (factorizations N).filter (fun x => Multiset.card x = q + 1) := by
      intro m hm
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter] at hl
      obtain ⟨hlen, hprod, -⟩ := mem_tuples.mp hl.1
      rw [Finset.mem_filter, mem_factorizations_iff]
      exact ⟨⟨by simpa using hprod, fun t ht => hl.2 t (by simpa using ht)⟩, by simpa using hlen⟩
    have hfib : ∀ m ∈ S.image (fun l : List ℕ => (l : Multiset ℕ)),
        (S.filter (fun l : List ℕ => (l : Multiset ℕ) = m)).card ≤ (q + 1).factorial := by
      intro m hm
      obtain ⟨l0, hl0, rfl⟩ := Finset.mem_image.mp hm
      have hlen0 := (mem_tuples.mp (Finset.mem_filter.mp hl0).1).1
      calc (S.filter (fun l : List ℕ => (l : Multiset ℕ) = l0)).card
          ≤ l0.permutations.toFinset.card := by
            apply Finset.card_le_card
            intro l hl
            rw [Finset.mem_filter] at hl
            rw [List.mem_toFinset, List.mem_permutations]
            exact Multiset.coe_eq_coe.mp hl.2
        _ ≤ l0.permutations.length := List.toFinset_card_le _
        _ = (q + 1).factorial := by rw [List.length_permutations, hlen0]
    exact (Finset.card_le_mul_card_image S _ hfib).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  · set T := (tuples (q + 1) N).filter (fun l : List ℕ => ¬∀ x ∈ l, 2 ≤ x)
    have hone : ∀ l ∈ T, 1 ∈ l ∧ l ∈ tuples (q + 1) N := by
      intro l hl
      rw [Finset.mem_filter] at hl
      obtain ⟨hlen, hprod, hN⟩ := mem_tuples.mp hl.1
      push Not at hl
      obtain ⟨x, hx, hx2⟩ := hl.2
      refine ⟨?_, hl.1⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hN (hprod ▸ List.prod_eq_zero hx)
      have : x = 1 := by omega
      exact this ▸ hx
    calc T.card ≤ (Finset.range (q + 1) ×ˢ tuples q N).card := by
          refine Finset.card_le_card_of_injOn
            (fun l : List ℕ => (l.idxOf 1, l.eraseIdx (l.idxOf 1))) ?_ ?_
          · intro l hl
            have hl' : l ∈ T := by simpa using hl
            obtain ⟨h1, hlT⟩ := hone l hl'
            obtain ⟨hlen, hprod, hN⟩ := mem_tuples.mp hlT
            obtain ⟨-, hp, hL⟩ := eraseIdx_idxOf_one l h1
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
            refine ⟨?_, mem_tuples.mpr ⟨by omega, by rw [hp, hprod], hN⟩⟩
            rw [← hlen]
            exact List.idxOf_lt_length_of_mem h1
          · intro l1 hl1 l2 hl2 heq
            have e1 := (eraseIdx_idxOf_one l1 (hone l1 (by simpa using hl1)).1).1
            have e2 := (eraseIdx_idxOf_one l2 (hone l2 (by simpa using hl2)).1).1
            simp only [Prod.mk.injEq] at heq
            rw [← e1, heq.2, heq.1, e2]
      _ = (q + 1) * (tuples q N).card := by rw [Finset.card_product, Finset.card_range]

/-- Upper counting bound (replaces the upper half of (6.3)):
`(q+1)! W_{q+1} ≤ M_{q+1} + (q+1)! M_q`. -/
theorem rankNumber_le_tuples (q N : ℕ) :
    (q + 1).factorial * rankNumber N (q + 1) ≤
      (tuples (q + 1) N).card + (q + 1).factorial * (tuples q N).card := by
  classical
  set S := (factorizations N).filter (fun x => Multiset.card x = q + 1)
  have hS : ∀ m ∈ S, m.prod = N ∧ (∀ t ∈ m, 2 ≤ t) ∧ Multiset.card m = q + 1 := by
    intro m hm
    rw [Finset.mem_filter, mem_factorizations_iff] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  have hN : ∀ m ∈ S, N ≠ 0 := by
    intro m hm
    rw [← (hS m hm).1]
    refine Multiset.prod_ne_zero fun h0 => ?_
    have := (hS m hm).2.1 0 h0
    omega
  have hrank : rankNumber N (q + 1) = S.card := rfl
  rw [hrank, ← Finset.card_filter_add_card_filter_not (fun m : Multiset ℕ => m.Nodup),
    Nat.mul_add]
  apply Nat.add_le_add
  · set D := S.filter (fun m : Multiset ℕ => m.Nodup)
    have hperm : ∀ m ∈ D, ∀ l ∈ m.toList.permutations.toFinset, (l : Multiset ℕ) = m := by
      intro m _ l hl
      rw [List.mem_toFinset, List.mem_permutations] at hl
      rw [Multiset.coe_eq_coe.mpr hl, Multiset.coe_toList]
    have hcard : ∀ m ∈ D, m.toList.permutations.toFinset.card = (q + 1).factorial := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      rw [List.toFinset_card_of_nodup, List.length_permutations, Multiset.length_toList,
        (hS m hm'.1).2.2]
      apply List.nodup_permutations
      rw [← Multiset.coe_nodup, Multiset.coe_toList]
      exact hm'.2
    calc (q + 1).factorial * D.card = (D.biUnion fun m => m.toList.permutations.toFinset).card := by
          rw [Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
            mul_comm]
          intro m1 hm1 m2 hm2 hne
          rw [Function.onFun, Finset.disjoint_left]
          intro l h1 h2
          exact hne ((hperm m1 hm1 l h1).symm.trans (hperm m2 hm2 l h2))
      _ ≤ (tuples (q + 1) N).card := by
          apply Finset.card_le_card
          intro l hl
          obtain ⟨m, hm, hlm⟩ := Finset.mem_biUnion.mp hl
          have hm' := (Finset.mem_filter.mp hm).1
          have hcoe := hperm m hm l hlm
          refine mem_tuples.mpr ⟨?_, ?_, hN m hm'⟩
          · rw [← Multiset.coe_card, hcoe, (hS m hm').2.2]
          · rw [← Multiset.prod_coe, hcoe, (hS m hm').1]
  · apply Nat.mul_le_mul_left
    set R := S.filter (fun m : Multiset ℕ => ¬m.Nodup)
    have hex : ∀ m ∈ R, ∃ a, 1 < m.count a := by
      intro m hm
      by_contra hcon
      push Not at hcon
      exact (Finset.mem_filter.mp hm).2 (Multiset.nodup_iff_count_le_one.mpr hcon)
    have hsplit : ∀ m ∈ R, ∀ x, 1 < m.count x →
        m = Multiset.replicate 2 x + (m - Multiset.replicate 2 x) := by
      intro m _ x hx
      exact (add_tsub_cancel_of_le (Multiset.le_count_iff_replicate_le.mp hx)).symm
    refine Finset.card_le_card_of_injOn (fun m : Multiset ℕ =>
      if h : ∃ a, 1 < m.count a then
        (h.choose * h.choose) :: (m - Multiset.replicate 2 h.choose).toList else []) ?_ ?_
    · intro m hm
      have hm' : m ∈ R := by simpa using hm
      have hmS := (Finset.mem_filter.mp hm').1
      obtain ⟨hprod, -, hcard⟩ := hS m hmS
      have hd := hsplit m hm' _ (hex m hm').choose_spec
      simp only [dif_pos (hex m hm'), Finset.mem_coe]
      refine mem_tuples.mpr ⟨?_, ?_, hN m hmS⟩
      · have h2 := congrArg Multiset.card hd
        rw [Multiset.card_add, Multiset.card_replicate, hcard] at h2
        simp only [List.length_cons, Multiset.length_toList]
        omega
      · rw [List.prod_cons, ← Multiset.prod_coe, Multiset.coe_toList, ← hprod]
        conv_rhs => rw [hd]
        rw [Multiset.prod_add, Multiset.prod_replicate, pow_two]
    · intro m1 hm1 m2 hm2 heq
      have h1 : m1 ∈ R := by simpa using hm1
      have h2 : m2 ∈ R := by simpa using hm2
      simp only [dif_pos (hex m1 h1), dif_pos (hex m2 h2), List.cons.injEq] at heq
      have hx : (hex m1 h1).choose = (hex m2 h2).choose := Nat.mul_self_inj.mp heq.1
      have ht := congrArg (fun l : List ℕ => (l : Multiset ℕ)) heq.2
      simp only [Multiset.coe_toList] at ht
      rw [hsplit m1 h1 _ (hex m1 h1).choose_spec, hsplit m2 h2 _ (hex m2 h2).choose_spec, ht, hx]


/-- `(1 - 1/m)^d ≤ e^{-L}` when `m L ≤ d` (from `1 + x ≤ e^x`). -/
theorem one_sub_inv_pow_le_exp {m L : ℝ} (hm : 1 ≤ m) (d : ℕ) (hL : m * L ≤ d) :
    (1 - 1 / m) ^ d ≤ Real.exp (-L) := by
  have hm0 : 0 < m := by linarith
  have h0 : 0 ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one hm0]
    exact hm
  have h1 : 1 - 1 / m ≤ Real.exp (-(1 / m)) := by
    linarith [Real.add_one_le_exp (-(1 / m))]
  have h2 : L ≤ d / m := by
    rw [le_div_iff₀ hm0]
    linarith
  calc (1 - 1 / m) ^ d ≤ Real.exp (-(1 / m)) ^ d := pow_le_pow_left₀ h0 h1 d
    _ = Real.exp (d * (-(1 / m))) := (Real.exp_nat_mul _ d).symm
    _ ≤ Real.exp (-L) := by
        apply Real.exp_le_exp.mpr
        have : (d : ℝ) * (-(1 / m)) = -(d / m) := by ring
        linarith

theorem le_pow_mul_of_pow_mul_le {A B u v y : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (d : ℕ) (h : A ^ d * u ≤ B ^ d * v) (hy : B / A ≤ y) : u ≤ y ^ d * v := by
  have h1 : u ≤ (B / A) ^ d * v := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hA d)]
    linarith
  calc u ≤ (B / A) ^ d * v := h1
    _ ≤ y ^ d * v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hB hA.le) hy d) hv

/-- The final step of the proof of Theorem 7.1, as an inequality between real numbers. Here
`a, b, c, e` stand for `M_{k-2}, M_{k-1}, M_k, M_{k+1}`, `w₁, w₂, w₃` for `W_{k-1}, W_k, W_{k+1}`,
`J = k - 2`, `F₁ = (k-1)!` and `x = (k/(k+1))^d`. -/
theorem final_inequality {J a b c e w1 w2 w3 F1 x : ℝ} (hJ : 0 ≤ J) (hF1 : 1 ≤ F1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (he0 : 0 ≤ e)
    (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (ha : a ≤ x * b) (hb : b ≤ x * c) (hc : c ≤ x * e) (hx : (J + 3) * (J + 2) * F1 * x ≤ 1)
    (hP : 16 * (b * e) ≤ c * c)
    (hL : c ≤ (J + 2) * F1 * w2 + (J + 2) * b) (hU1 : F1 * w1 ≤ b + F1 * a)
    (hU3 : (J + 3) * (J + 2) * F1 * w3 ≤ e + (J + 3) * (J + 2) * F1 * c) :
    w1 * w3 ≤ w2 ^ 2 := by
  set F3 := (J + 3) * (J + 2) * F1 with hF3
  have hF3pos : 0 < F3 := by positivity
  -- `F3 y ≤ z` whenever `y ≤ x z`
  have key : ∀ y z : ℝ, 0 ≤ z → y ≤ x * z → F3 * y ≤ z := by
    intro y z hz hyz
    calc F3 * y ≤ F3 * (x * z) := mul_le_mul_of_nonneg_left hyz hF3pos.le
      _ = (F3 * x) * z := by ring
      _ ≤ 1 * z := mul_le_mul_of_nonneg_right hx hz
      _ = z := one_mul z
  have s1 := key b c hc0 hb
  have s3 := key a b hb0 ha
  have s4 := key c e he0 hc
  have hF13 : F1 ≤ F3 := by
    have : 1 ≤ (J + 3) * (J + 2) := by nlinarith
    calc F1 = 1 * F1 := (one_mul F1).symm
      _ ≤ (J + 3) * (J + 2) * F1 := mul_le_mul_of_nonneg_right this (by linarith)
  have hF2 : 2 * (J + 2) ≤ F3 := by
    have : 2 ≤ (J + 3) * F1 := by nlinarith
    calc 2 * (J + 2) ≤ (J + 3) * F1 * (J + 2) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = F3 := by rw [hF3]; ring
  have s1' : 2 * (J + 2) * b ≤ c :=
    le_trans (mul_le_mul_of_nonneg_right hF2 hb0) s1
  have s2 : c ≤ 2 * ((J + 2) * F1 * w2) := by linarith
  have s3' : F1 * w1 ≤ 2 * b := by
    have : F1 * a ≤ F3 * a := mul_le_mul_of_nonneg_right hF13 ha0
    linarith
  have s4' : F3 * w3 ≤ 2 * e := by linarith
  have s5 : (F1 * w1) * (F3 * w3) ≤ (2 * b) * (2 * e) :=
    mul_le_mul s3' s4' (by positivity) (by positivity)
  have s6 : c * c ≤ (2 * ((J + 2) * F1 * w2)) * (2 * ((J + 2) * F1 * w2)) :=
    mul_le_mul s2 s2 hc0 (by positivity)
  have s7 : (F1 * F3) * (w1 * w3) ≤ (F1 * F3) * w2 ^ 2 := by
    have h1 : (F1 * F3) * (w1 * w3) ≤ ((J + 2) * F1) ^ 2 * w2 ^ 2 := by nlinarith
    have h2 : ((J + 2) * F1) ^ 2 ≤ F1 * F3 := by
      rw [hF3]
      have : 0 ≤ F1 * F1 := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg w2)]
  exact le_of_mul_le_mul_left s7 (by positivity)

/-- **Theorem 7.1** (many colours, proved without a computer): for `k ≥ 2` and
`ω(N) ≥ d₀(k)`, `W_{k-1}(N) W_{k+1}(N) ≤ W_k(N)^2`. -/
theorem manyColours : ManyColoursStatement := by
  intro k hk N hN hd
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega]
  have hmax := Nat.ceil_le.mp hd
  have hA : (((j + 2 : ℕ) : ℝ) + 1) * Real.log (((j + 2 + 1).factorial : ℕ) : ℝ) ≤
      (N.primeFactors.card : ℝ) := (max_le_iff.mp hmax).1
  have hB : (((j + 2 : ℕ) : ℝ) ^ 2) * Real.log 16 ≤ (N.primeFactors.card : ℝ) :=
    (max_le_iff.mp hmax).2
  -- counting bounds
  have hL : (tuples (j + 2) N).card ≤
      (j + 2).factorial * rankNumber N (j + 2) + (j + 2) * (tuples (j + 1) N).card :=
    card_tuples_le (j + 1) N
  have hU1 : (j + 1).factorial * rankNumber N (j + 1) ≤
      (tuples (j + 1) N).card + (j + 1).factorial * (tuples j N).card :=
    rankNumber_le_tuples j N
  have hU3 : (j + 2 + 1).factorial * rankNumber N (j + 2 + 1) ≤
      (tuples (j + 3) N).card + (j + 2 + 1).factorial * (tuples (j + 2) N).card :=
    rankNumber_le_tuples (j + 2) N
  have hR0 := zeta_pow_ratio j N hN
  have hR1 := zeta_pow_ratio (j + 1) N hN
  have hR2 := zeta_pow_ratio (j + 2) N hN
  have hP := zeta_pow_logconcave j N hN
  rw [← card_tuples, ← card_tuples] at hR0 hR1 hR2
  rw [← card_tuples, ← card_tuples, ← card_tuples] at hP
  -- factorials
  have hF2 : (((j + 2).factorial : ℕ) : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℕ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hF3 : (((j + 2 + 1).factorial : ℕ) : ℝ) =
      ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j + 1).factorial : ℕ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hF1 : (1 : ℝ) ≤ ((j + 1).factorial : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hJ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the exponential bounds coming from `d ≥ d₀(k)`
  have hm : ((j + 2 : ℕ) : ℝ) + 1 = (j : ℝ) + 3 := by push_cast; ring
  have hxeq : (1 : ℝ) - 1 / ((j : ℝ) + 3) = ((j : ℝ) + 2) / ((j : ℝ) + 3) := by
    field_simp
    ring
  have hE1 : ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j + 1).factorial : ℕ) *
      (1 - 1 / ((j : ℝ) + 3)) ^ N.primeFactors.card ≤ 1 := by
    have h := one_sub_inv_pow_le_exp (m := ((j + 2 : ℕ) : ℝ) + 1)
      (by rw [hm]; linarith) N.primeFactors.card hA
    rw [Real.exp_neg, Real.exp_log (by positivity), hF3, hm] at h
    rw [← hF3] at h ⊢
    have hpos : (0 : ℝ) < (((j + 2 + 1).factorial : ℕ) : ℝ) := by positivity
    calc _ ≤ (((j + 2 + 1).factorial : ℕ) : ℝ) * ((((j + 2 + 1).factorial : ℕ) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hE2 : (1 - 1 / (((j + 2 : ℕ) : ℝ) ^ 2)) ^ N.primeFactors.card ≤ 1 / 16 := by
    have h := one_sub_inv_pow_le_exp (m := ((j + 2 : ℕ) : ℝ) ^ 2)
      (by push_cast; nlinarith) N.primeFactors.card hB
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h
    simpa [one_div] using h
  -- the ratio bounds in real form
  set x : ℝ := (1 - 1 / ((j : ℝ) + 3)) ^ N.primeFactors.card with hx_def
  have hx0 : 0 ≤ x := by
    rw [hx_def, hxeq]
    positivity
  have ha : ((tuples j N).card : ℝ) ≤ x * (tuples (j + 1) N).card := by
    refine le_pow_mul_of_pow_mul_le (A := (j : ℝ) + 1) (B := (j : ℝ)) (by positivity) hJ
      (by positivity) _ (by exact_mod_cast hR0) ?_
    rw [hxeq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb : ((tuples (j + 1) N).card : ℝ) ≤ x * (tuples (j + 2) N).card := by
    refine le_pow_mul_of_pow_mul_le (A := (j : ℝ) + 2) (B := (j : ℝ) + 1) (by positivity)
      (by positivity) (by positivity) _ (by exact_mod_cast hR1) ?_
    rw [hxeq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hc : ((tuples (j + 2) N).card : ℝ) ≤ x * (tuples (j + 3) N).card := by
    refine le_pow_mul_of_pow_mul_le (A := (j : ℝ) + 3) (B := (j : ℝ) + 2) (by positivity)
      (by positivity) (by positivity) _ (by exact_mod_cast hR2) ?_
    rw [hxeq]
  have hP' : 16 * (((tuples (j + 1) N).card : ℝ) * (tuples (j + 3) N).card) ≤
      ((tuples (j + 2) N).card : ℝ) * (tuples (j + 2) N).card := by
    have h := le_pow_mul_of_pow_mul_le (A := ((j : ℝ) + 2) ^ 2)
      (B := ((j : ℝ) + 1) * ((j : ℝ) + 3)) (y := 1 - 1 / (((j + 2 : ℕ) : ℝ) ^ 2))
      (u := ((tuples (j + 1) N).card : ℝ) * (tuples (j + 3) N).card)
      (v := ((tuples (j + 2) N).card : ℝ) * (tuples (j + 2) N).card)
      (by positivity) (by positivity) (by positivity) _ (by exact_mod_cast hP) (by
        push_cast
        rw [div_le_iff₀ (by positivity)]
        field_simp
        ring_nf
        rfl)
    have hc2 : (0 : ℝ) ≤ ((tuples (j + 2) N).card : ℝ) * (tuples (j + 2) N).card := by positivity
    have h2 := mul_le_mul_of_nonneg_right hE2 hc2
    linarith
  have hfin := final_inequality (J := (j : ℝ)) (w1 := (rankNumber N (j + 1) : ℝ))
    (w2 := (rankNumber N (j + 2) : ℝ)) (w3 := (rankNumber N (j + 2 + 1) : ℝ)) hJ hF1
    (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    ha hb hc hE1 hP'
    (by rw [← hF2]; exact_mod_cast hL)
    (by exact_mod_cast hU1)
    (by rw [← hF3]; exact_mod_cast hU3)
  exact_mod_cast hfin

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.tuples
#print axioms OMA.S_oeis_a369713.mem_tuples
#print axioms OMA.S_oeis_a369713.card_tuples
#print axioms OMA.S_oeis_a369713.pow_omega_mul_le
#print axioms OMA.S_oeis_a369713.choose_step
#print axioms OMA.S_oeis_a369713.zeta_pow_ratio
#print axioms OMA.S_oeis_a369713.zeta_pow_logconcave
#print axioms OMA.S_oeis_a369713.eraseIdx_idxOf_one
#print axioms OMA.S_oeis_a369713.card_tuples_le
#print axioms OMA.S_oeis_a369713.rankNumber_le_tuples
#print axioms OMA.S_oeis_a369713.one_sub_inv_pow_le_exp
#print axioms OMA.S_oeis_a369713.le_pow_mul_of_pow_mul_le
#print axioms OMA.S_oeis_a369713.final_inequality
#print axioms OMA.S_oeis_a369713.manyColours
