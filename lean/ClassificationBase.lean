import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cover
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Preorder.Chain
import Mathlib.Algebra.Order.Group.End

-- Declarations below, up to the section "Automorphisms paper", are copied verbatim from FactorizationHall.lean.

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

theorem refines_card_lt {n : ℕ} {x y : Multiset ℕ}
    (hy : y ∈ factorizations n) (hne : x ≠ y) (h : Refines x y) : y.card < x.card := by
  obtain ⟨hle, he⟩ := refines_card hy h
  exact lt_of_le_of_ne hle (fun h => hne (he h))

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

private theorem empty_or_cons (x : Multiset ℕ) : x = 0 ∨ ∃ t s, x = t ::ₘ s := by
  induction x using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons t s _ => exact Or.inr ⟨t, s, rfl⟩

open Classical in
noncomputable def pairMerges (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  ((x.powersetCard 2).map (fun s => ({s.prod} : Multiset ℕ) + (x - s))).toFinset

private theorem pair_merge_properties {n : ℕ} {x z : Multiset ℕ}
    (hx : x ∈ factorizations n) (hz : z ∈ pairMerges x) :
    z ∈ factorizations n ∧ z.card + 1 = x.card ∧ Refines x z := by
  classical
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨hs, hc⟩ := Multiset.mem_powersetCard.mp hs
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
  obtain ⟨t, rfl⟩ := exists_add_of_le hs
  have ha : 2 ≤ a := factorization_factors hx a (by simp)
  have hb : 2 ≤ b := factorization_factors hx b (by simp)
  have ht : ∀ u ∈ t, 2 ≤ u := fun u hu => factorization_factors hx u (by simp [hu])
  have hz_eq : ({({a, b} : Multiset ℕ).prod} : Multiset ℕ) + ({a, b} + t - {a, b}) = (a * b) ::ₘ t := by simp
  rw [hz_eq]
  refine ⟨?_, ?_, ?_⟩
  · apply mem_factorizations_iff.mpr
    constructor
    · simpa [mul_assoc] using factorization_prod hx
    · intro u hu
      rcases Multiset.mem_cons.mp hu with rfl | hu
      · nlinarith
      · exact ht u hu
  · simp
  · refine ⟨({a, b} : Multiset ℕ) ::ₘ t.map (fun u => ({u} : Multiset ℕ)), ?_, ?_⟩
    · simp only [Multiset.sum_cons, Multiset.sum_map_singleton]
    · simp

private theorem card_sum_eq_of_singletons (b : Multiset (Multiset ℕ))
    (h : ∀ c ∈ b, c.card = 1) : b.sum.card = b.card := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons c b ih =>
    have hc := h c (by simp)
    have hb := ih (fun d hd => h d (by simp [hd]))
    simp [hc, hb, Nat.add_comm]

private theorem strict_refines_pair {n : ℕ} {x y : Multiset ℕ}
    (hy : y ∈ factorizations n) (hne : x ≠ y) (hxy : Refines x y) :
    ∃ z ∈ pairMerges x, Refines z y := by
  classical
  obtain ⟨b, rfl, rfl⟩ := hxy
  have hex : ∃ c ∈ b, 2 ≤ c.card := by
    by_contra hh
    push Not at hh
    have hsingle : ∀ c ∈ b, c.card = 1 := by
      intro c hc
      have hlt := hh c hc
      have hc0 : c ≠ 0 := by
        intro he
        have hp := factorization_factors hy c.prod (Multiset.mem_map_of_mem _ hc)
        simp [he] at hp
      have hpos := Multiset.card_pos.mpr hc0
      omega
    have he := (refines_card hy (show Refines b.sum (b.map Multiset.prod) from ⟨b, rfl, rfl⟩)).2
    apply hne
    apply he
    simpa using (card_sum_eq_of_singletons b hsingle).symm
  obtain ⟨c, hc, hc2⟩ := hex
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
  obtain rfl | ⟨a, w, rfl⟩ := empty_or_cons c
  · simp at hc2
  obtain rfl | ⟨d, w, rfl⟩ := empty_or_cons w
  · simp at hc2
  let z : Multiset ℕ := (a * d) ::ₘ (w + v.sum)
  refine ⟨z, ?_, ?_⟩
  · apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_map.mpr
    refine ⟨({a, d} : Multiset ℕ), Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩, ?_⟩
    · simp only [Multiset.sum_cons, Multiset.insert_eq_cons, Multiset.cons_add]
      exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
    · simp [z, Multiset.cons_add]
  · refine ⟨((a * d) ::ₘ w) ::ₘ v, ?_, ?_⟩
    · simp [z]
    · simp [mul_assoc]

/-- Replacing exactly two factor occurrences by their product. -/
def ElementaryMerge (x y : Multiset ℕ) : Prop :=
  ∃ a b : ℕ, ∃ s : Multiset ℕ, x = a ::ₘ b ::ₘ s ∧ y = (a * b) ::ₘ s

lemma mem_pairMerges_iff {x y : Multiset ℕ} :
    y ∈ pairMerges x ↔ ElementaryMerge x y := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp h)
    obtain ⟨hs, hc⟩ := Multiset.mem_powersetCard.mp hs
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
    obtain ⟨t, rfl⟩ := exists_add_of_le hs
    exact ⟨a, b, t, by simp, by simp⟩
  · rintro ⟨a, b, s, rfl, rfl⟩
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_map.mpr
    refine ⟨{a, b}, Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩, ?_⟩
    · exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
    · simp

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

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## Automorphisms paper, Section 3: two structural lemmas

Dictionary with the paper (`papers/automorphisms/paper.md`). The paper works with
`V_λ`, the multiset partitions of a multiset of colours with multiplicities `λ`; here
`Factorization n` is the poset of factorizations of `n` (the colours are the prime factors
of `n`, `λ` is the prime signature of `n`, a block is a factor `> 1`, and the mass of a block
is its number of prime factors). A *singleton block* `e_i` of the paper is a factor that is a
prime `p`; the *singleton coatom* `c_i = {e_i, λ - e_i}` is the factorization `{p, n / p}`;
the rank `N - b(π)` corresponds to `Ω(n) - card`, so "same rank" is "same number of factors". -/

/-- A block whose product is a prime `p` and whose members are all `≥ 2` is `{p}`. -/
theorem eq_singleton_of_prod_prime {B : Multiset ℕ} {p : ℕ} (hp : p.Prime)
    (h2 : ∀ a ∈ B, 2 ≤ a) (hB : B.prod = p) : B = {p} := by
  rcases empty_or_cons B with rfl | ⟨a, s, rfl⟩
  · simp only [Multiset.prod_zero] at hB
    exact absurd hB.symm hp.one_lt.ne'
  · rw [Multiset.prod_cons] at hB
    have ha : 2 ≤ a := h2 a (Multiset.mem_cons_self a s)
    have hs1 : s.prod = 1 := by
      rcases Nat.prime_mul_iff.mp (hB ▸ hp) with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · omega
    have hs0 : s = 0 := by
      rcases empty_or_cons s with rfl | ⟨c, t, rfl⟩
      · rfl
      · exfalso
        have hc : 2 ≤ c := h2 c (by simp)
        rw [Multiset.prod_cons] at hs1
        have := Nat.eq_one_of_mul_eq_one_right hs1
        omega
    subst hs0
    simp only [Multiset.prod_zero, mul_one] at hB
    simp [hB]

/-- If `x` (all members `≥ 2`) refines `y` and the prime `p` is a member of `y`, then
`{p}` is one of the groups: there is a block of the grouping equal to `{p}`, and `p ∈ x`. -/
theorem prime_mem_of_refines {x y : Multiset ℕ} {p : ℕ} (hp : p.Prime)
    (hx : ∀ a ∈ x, 2 ≤ a) (h : Refines x y) (hpy : p ∈ y) : p ∈ x := by
  obtain ⟨b, rfl, rfl⟩ := h
  obtain ⟨B, hB, hBp⟩ := Multiset.mem_map.mp hpy
  have hB2 : ∀ a ∈ B, 2 ≤ a := fun a ha => hx a (Multiset.mem_join.mpr ⟨B, hB, ha⟩)
  have hBe := eq_singleton_of_prod_prime hp hB2 hBp
  subst hBe
  exact Multiset.mem_join.mpr ⟨{p}, hB, Multiset.mem_singleton_self p⟩

/-- Cancelling a common prime factor: `p :: s` refines `p :: t` iff `s` refines `t`
(proof of Lemma 3.1(b) of the paper: the group of the added block `e_i` is a single block). -/
theorem refines_cons_prime_iff {p : ℕ} (hp : p.Prime) {s t : Multiset ℕ}
    (hs : ∀ a ∈ s, 2 ≤ a) : Refines (p ::ₘ s) (p ::ₘ t) ↔ Refines s t := by
  constructor
  · rintro ⟨b, hb, hm⟩
    have hmem : p ∈ b.map Multiset.prod := by rw [hm]; exact Multiset.mem_cons_self p t
    obtain ⟨B, hB, hBp⟩ := Multiset.mem_map.mp hmem
    have hB2 : ∀ a ∈ B, 2 ≤ a := by
      intro a ha
      have hab : a ∈ b.sum := Multiset.mem_join.mpr ⟨B, hB, ha⟩
      rw [hb] at hab
      rcases Multiset.mem_cons.mp hab with rfl | h
      · exact hp.two_le
      · exact hs a h
    have hBe := eq_singleton_of_prod_prime hp hB2 hBp
    subst hBe
    obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hB
    refine ⟨b', ?_, ?_⟩
    · rw [Multiset.sum_cons, Multiset.singleton_add] at hb
      exact (Multiset.cons_inj_right p).mp hb
    · rw [Multiset.map_cons, Multiset.prod_singleton] at hm
      exact (Multiset.cons_inj_right p).mp hm
  · rintro ⟨b, rfl, rfl⟩
    refine ⟨{p} ::ₘ b, ?_, ?_⟩
    · simp [Multiset.singleton_add]
    · simp

theorem prime_mul_div {n p : ℕ} (hpn : p ∣ n) : p * (n / p) = n := Nat.mul_div_cancel' hpn

/-- The singleton coatom `c_p = {p, n / p}` (the paper's `c_i = {e_i, λ - e_i}`). -/
def singletonCoatom {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) :
    Factorization n :=
  ⟨{p, n / p}, mem_factorizations_iff.mpr ⟨by simp [prime_mul_div hpn], by
    intro a ha
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hp.two_le
    · omega⟩⟩

/-- **Lemma 3.1(a)** of the paper. A factorization lies below the singleton coatom
`{p, n / p}` if and only if it has the prime `p` as a factor (the paper: "has a block equal
to `e_i`"). Hypotheses: `p` is a prime dividing `n` and `n / p > 1` (the paper's
`N ≥ 2`, `λ_i ≥ 1`). -/
theorem le_singletonCoatom_iff {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (x : Factorization n) : x ≤ singletonCoatom hp hpn h1 ↔ p ∈ x.val := by
  have hx2 := factorization_factors x.property
  constructor
  · intro h
    exact prime_mem_of_refines hp hx2 h (by simp [singletonCoatom])
  · intro h
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h
    have hprod : s.prod = n / p := by
      have hx := factorization_prod x.property
      rw [hs, Multiset.prod_cons] at hx
      have hp0 : 0 < p := hp.pos
      rw [← hx, Nat.mul_div_cancel_left _ hp0]
    show Refines x.val {p, n / p}
    rw [hs, Multiset.insert_eq_cons]
    have hs2 : ∀ a ∈ s, 2 ≤ a := fun a ha => hx2 a (by rw [hs]; exact Multiset.mem_cons_of_mem ha)
    refine (refines_cons_prime_iff hp hs2).mpr ?_
    simpa [hprod] using refines_singleton s

/-- The map `ι_p : σ ↦ σ ⊎ {p}` from factorizations of `n / p` to factorizations of `n`
(the paper's `ι_i`). -/
def addPrime {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ : Factorization (n / p)) :
    Factorization n :=
  ⟨p ::ₘ σ.val, mem_factorizations_iff.mpr ⟨by
    rw [Multiset.prod_cons, factorization_prod σ.property, prime_mul_div hpn], by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hp.two_le
    · exact factorization_factors σ.property a ha⟩⟩

theorem addPrime_val {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ : Factorization (n / p)) :
    (addPrime hp hpn σ).val = p ::ₘ σ.val := rfl

/-- `ι_p` preserves rank: it adds exactly one factor. -/
theorem addPrime_card {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ : Factorization (n / p)) :
    (addPrime hp hpn σ).val.card = σ.val.card + 1 := by
  simp [addPrime_val]

/-- **Lemma 3.1(b), first half.** `ι_p` is an order embedding:
`σ ⊎ {p} ≤ τ ⊎ {p} ↔ σ ≤ τ`. -/
theorem addPrime_le_iff {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ τ : Factorization (n / p)) :
    addPrime hp hpn σ ≤ addPrime hp hpn τ ↔ σ ≤ τ :=
  refines_cons_prime_iff hp (factorization_factors σ.property)

/-- **Lemma 3.1(b) of the paper.** For a prime `p` dividing `n` with `n / p > 1`,
`σ ↦ σ ⊎ {p}` is an order isomorphism from the factorizations of `n / p` onto the lower
interval below the singleton coatom `{p, n / p}`; its inverse deletes one factor `p`.
(The paper: `ι_i : V_{λ - e_i} → [0̂, c_i]` is an isomorphism; rank preservation is
`addPrime_card`.) -/
def lowerIntervalIso {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) :
    Factorization (n / p) ≃o Set.Iic (singletonCoatom hp hpn h1) where
  toFun σ := ⟨addPrime hp hpn σ,
    (le_singletonCoatom_iff hp hpn h1 _).mpr (Multiset.mem_cons_self p σ.val)⟩
  invFun x := ⟨x.val.val.erase p, mem_factorizations_iff.mpr ⟨by
      have h := (le_singletonCoatom_iff hp hpn h1 x.val).mp x.property
      have hx : p * (x.val.val.erase p).prod = n := by
        rw [← Multiset.prod_cons, Multiset.cons_erase h]; exact factorization_prod x.val.property
      exact (Nat.mul_div_cancel_left _ hp.pos).symm.trans (congrArg (· / p) hx), by
      intro a ha
      exact factorization_factors x.val.property a (Multiset.mem_of_mem_erase ha)⟩⟩
  left_inv σ := Subtype.ext (Multiset.erase_cons_head p σ.val)
  right_inv x := Subtype.ext (Subtype.ext
    (Multiset.cons_erase ((le_singletonCoatom_iff hp hpn h1 x.val).mp x.property)))
  map_rel_iff' := by
    intro σ τ
    exact addPrime_le_iff hp hpn σ τ

/-! ### Lemma 3.2 -/

/-! ### An exceptional automorphism: `n = 16`

The paper's exceptional shape `λ = (4)`: in `V_(4)` (integer partitions of 4, i.e. the
factorizations of `2^4 = 16`) the two coatoms `{2, 8}` and `{4, 4}` (the paper's `{1,3}` and
`{2,2}`) can be exchanged by an automorphism. -/

attribute [local irreducible] factorizations

/-! ### Rank: order automorphisms preserve the number of factors

The paper's Proposition 2.1 (grading) is used in Corollary 3.3 only through "an automorphism
preserves rank". Here: the coheight of a factorization (the length of the longest chain above
it) is its number of factors minus one, so every order automorphism preserves the number of
factors. -/

/-- The coheight of a factorization is its number of factors minus one. -/
theorem coheight_eq_card_sub_one {n : ℕ} : ∀ k, ∀ x : Factorization n, x.val.card = k →
    Order.coheight x = ((k - 1 : ℕ) : ℕ∞) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hk
  apply le_antisymm
  · rw [Order.coheight_le_coe_iff]
    intro y hy
    have hlt : y.val.card < x.val.card :=
      refines_card_lt y.property (fun h => hy.ne (Subtype.ext h)) hy.le
    rw [ih _ (hk ▸ hlt) y rfl]
    have hy1 : 1 ≤ y.val.card := by
      by_contra h0
      have h0' : y.val = 0 := Multiset.card_eq_zero.mp (by omega)
      have hn : n = 1 := by
        have := factorization_prod y.property
        rw [h0', Multiset.prod_zero] at this
        exact this.symm
      subst hn
      apply hy.ne
      apply Subtype.ext
      rw [factorization_one x.property, h0']
    exact_mod_cast (by omega : y.val.card - 1 < k - 1)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k - 1 = 0 := by omega
      rw [this]
      exact bot_le
    · obtain ⟨a, b, s, hx⟩ : ∃ a b s, x.val = a ::ₘ b ::ₘ s := by
        rcases empty_or_cons x.val with h | ⟨a, t, ht⟩
        · rw [h] at hk; simp at hk; omega
        rcases empty_or_cons t with h | ⟨b, s, hs⟩
        · rw [ht, h] at hk; simp at hk; omega
        exact ⟨a, b, s, by rw [ht, hs]⟩
      have hz : ((a * b) ::ₘ s) ∈ pairMerges x.val :=
        mem_pairMerges_iff.mpr ⟨a, b, s, hx, rfl⟩
      obtain ⟨hzmem, hzc, hxz⟩ := pair_merge_properties x.property hz
      let z : Factorization n := ⟨(a * b) ::ₘ s, hzmem⟩
      have hxz' : x < z := by
        refine lt_of_le_of_ne hxz ?_
        intro h
        have hc : x.val.card = ((a * b) ::ₘ s).card :=
          congrArg (fun w : Factorization n => w.val.card) h
        omega
      have hzk : z.val.card = k - 1 := by
        show ((a * b) ::ₘ s).card = k - 1
        omega
      have h1 := Order.coheight_add_one_le hxz'
      rw [ih (k - 1) (by omega) z hzk] at h1
      have : k - 1 = (k - 1 - 1) + 1 := by omega
      rw [this]
      exact_mod_cast h1

/-- Every order isomorphism between factorization posets of the same `n` preserves the number
of factors (the paper: an automorphism of `V_λ` preserves rank, Proposition 2.1). -/
theorem orderIso_card {n : ℕ} (ψ : Factorization n ≃o Factorization n) (x : Factorization n) :
    (ψ x).val.card = x.val.card := by
  have h := Order.coheight_orderIso ψ x
  rw [coheight_eq_card_sub_one _ (ψ x) rfl, coheight_eq_card_sub_one _ x rfl] at h
  have h' : (ψ x).val.card - 1 = x.val.card - 1 := by exact_mod_cast h
  by_cases hn : n = 1
  · subst hn
    rw [factorization_one (ψ x).property, factorization_one x.property]
  · have hpos : ∀ w : Factorization n, 1 ≤ w.val.card := by
      intro w
      by_contra h0
      have h0' : w.val = 0 := Multiset.card_eq_zero.mp (by omega)
      have := factorization_prod w.property
      rw [h0', Multiset.prod_zero] at this
      exact hn this.symm
    have := hpos x
    have := hpos (ψ x)
    omega

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! ## Automorphisms paper, Sections 4 and 7: the induction step

Continuation of the dictionary above: `ψ` is an automorphism of the factorization poset of `n`
(the paper's `V_λ`). Fixing a singleton coatom `c_p = {p, n / p}`, it restricts to the lower
interval `[0̂, c_p]`, which `lowerIntervalIso` identifies with the factorizations of `n / p`
(the paper's `V_{λ - e_i}`); `inducedAut` is the paper's `τ = ι_i⁻¹ ψ ι_i`. -/

/-! ### The starting point `2^6 = 64`: the factorization poset of 64 is rigid

The paper's base case `V_(6)` (integer partitions of 6, eleven elements). Names of the eleven
factorizations (partition of the exponent 6 in brackets):
`T = {64}` (6), `F = {2,32}` (1+5), `G = {4,16}` (2+4), `H = {8,8}` (3+3),
`C = {2,2,16}` (1+1+4), `D = {2,4,8}` (1+2+3), `E = {4,4,4}` (2+2+2),
`A = {2,2,2,8}` (1+1+1+3), `B = {2,2,4,4}` (1+1+2+2), `S = {2,2,2,2,4}`, `Z = {2,2,2,2,2,2}`.
Proof: an automorphism preserves the number of factors (`orderIso_card`); `E` is the only
three-factor element below a single two-factor element, so it is fixed; then `G` (above `E`),
`B` (below `E`), `A`, `D` (below every two-factor element), `C`, `F` (above `C`, not `G`), `H`
are fixed in turn. All order facts are finite checks by `decide`. -/

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! ## One colour: every automorphism of the factorizations of `p ^ n` (`n ≥ 6`) is trivial

The paper's Corollary 1.3 for one colour (`V_(n)`, the integer partitions of `n` under merging).

### The one-colour poset does not depend on the prime

`powOrderIso`: the factorizations of `p ^ n` and of `q ^ n` are order-isomorphic (replace every
factor `p ^ e` by `q ^ e`). -/

/-! ### Covers, hooks and the coatom `{p, p ^ (n - 1)}`

A different proof from the paper's Theorem 5.2 (which compares the numbers `X` of elements in
four parts of an interval with `p_3(n - 1)`). Here, in the language of partitions of the
exponent `n`:
* the *hooks* `h_k = {k, 1^(n-k)}` are fixed one by one, starting from the bottom `h_1`:
  the upper covers of `h_k` are `h_(k+1)` and `g_k = {k, 2, 1^(n-k-2)}`, and `h_(k+1)` has at
  most two upper covers while `g_k` (`k ≥ 2`) has three, so an automorphism fixing `h_k` fixes
  `h_(k+1)` (`hook_step`, up to `h_(n-2)`);
* hence it permutes the two upper covers `c_1 = h_(n-1) = {n-1, 1}` and `c_2 = {n-2, 2}` of
  `h_(n-2)`; for `n ≥ 8` every element with `⌊n/2⌋` parts lies below `c_2`, while the element
  `{2, …, 2}` (or `{3, 2, …, 2}`) with `⌊n/2⌋` parts does not lie below `c_1`; so `c_1` is fixed
  (`fix_coatom_one`). -/

/-- `y` covers `x`: `x ≤ y` with exactly one factor fewer. -/
def Cov {m : ℕ} (x y : Factorization m) : Prop := x ≤ y ∧ y.val.card + 1 = x.val.card

theorem cov_map {m : ℕ} (ψ : Factorization m ≃o Factorization m) {x y : Factorization m}
    (h : Cov x y) : Cov (ψ x) (ψ y) :=
  ⟨ψ.monotone h.1, by rw [orderIso_card, orderIso_card]; exact h.2⟩

theorem merge_of_cov {m : ℕ} {x y : Factorization m} (h : Cov x y) :
    ElementaryMerge x.val y.val := by
  obtain ⟨hle, hc⟩ := h
  have hne : x.val ≠ y.val := fun e => by rw [e] at hc; omega
  obtain ⟨z, hz, hzy⟩ := strict_refines_pair y.property hne hle
  obtain ⟨-, hzc, -⟩ := pair_merge_properties x.property hz
  have hzy' : z = y.val := (refines_card y.property hzy).2 (by omega)
  rw [← hzy']
  exact mem_pairMerges_iff.mp hz

theorem cov_of_merge {m : ℕ} {x y : Factorization m} (h : ElementaryMerge x.val y.val) :
    Cov x y := by
  obtain ⟨-, hc, hr⟩ := pair_merge_properties x.property (mem_pairMerges_iff.mpr h)
  exact ⟨hr, hc⟩

theorem replicate_eq_cons {r d b : ℕ} {X : Multiset ℕ} (h : Multiset.replicate r d = b ::ₘ X) :
    b = d ∧ 1 ≤ r ∧ X = Multiset.replicate (r - 1) d := by
  have hb : b ∈ Multiset.replicate r d := by rw [h]; exact Multiset.mem_cons_self b X
  have hbd := Multiset.eq_of_mem_replicate hb
  subst hbd
  cases r with
  | zero => simp at h
  | succ r =>
    rw [Multiset.replicate_succ] at h
    exact ⟨rfl, by omega, by simpa using ((Multiset.cons_inj_right b).mp h).symm⟩

/-! ### The induction, and the case `n = 7` -/

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! ## Several colours: automorphisms fixing every singleton coatom

The core of the paper's Theorem 4.2 (Steps 2–3): an automorphism of the factorization poset of
`n` that fixes every singleton coatom `c_q = {q, n / q}` is the identity (`CoreRigid n`).

The paper deduces it from the full theorem for `n / q` (the induction hypothesis H1) together
with faithfulness. Here it is proved by a *different, local* argument that never uses the
full theorem for smaller `n`:
* the induced automorphism `τ_q` of the factorizations of `n / q` (`inducedAut`) fixes every
  singleton coatom `c'_r` of `n / q` with `r ≠ q` (`inducedAut_fix`, Lemma 3.1(c));
* if `q ^ 2 ∣ n`, it also fixes `c'_q`, because `ψ` fixes `x_q = {q, q, n / q^2}`
  (`fix_xq`): `ψ x_q` lies below `c_q`, so it is `{q, a, b}` with `a b = n / q`; if neither
  `a` nor `b` is `q` and `a ≠ b`, the element `{q, a, b}` has three distinct upper covers
  `{qa, b}`, `{a, qb}`, `{q, ab}`, while `x_q` has at most two, `{q^2, n / q^2}` and
  `{q, n / q}` — impossible for an automorphism. The remaining case `n / q = a^2` with
  `a ≠ q` is `fix_xq_bad`, used inside the induction of `coreRigid_all`;
* so `τ_q` fixes every singleton coatom of `n / q`, and `CoreRigid (n / q)` makes it the
  identity; when every `τ_q` is the identity, `ψ` fixes every factorization with a prime
  factor, and Corollary 3.3 (`cor33_aut`) applies (`aut_eq_refl_of_inducedAut_eq_refl`). -/

/-- Merging the first two factors of a factorization. -/
def mergeF {n : ℕ} (x : Factorization n) (a b : ℕ) (s : Multiset ℕ)
    (h : x.val = a ::ₘ b ::ₘ s) : Factorization n :=
  ⟨(a * b) ::ₘ s, by
    have hp := factorization_prod x.property
    have h2 := factorization_factors x.property
    rw [h] at hp h2
    apply mem_factorizations_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons, Multiset.prod_cons] at hp
      rw [Multiset.prod_cons, ← hp, mul_assoc]
    · intro t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · have ha := h2 a (Multiset.mem_cons_self _ _)
        have hb := h2 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        nlinarith
      · exact h2 t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))⟩

theorem cov_mergeF {n : ℕ} (x : Factorization n) (a b : ℕ) (s : Multiset ℕ)
    (h : x.val = a ::ₘ b ::ₘ s) : Cov x (mergeF x a b s h) :=
  cov_of_merge ⟨a, b, s, h, rfl⟩

/-! ### The core for one colour -/

/-! ### The automorphisms that come from the primes (`W1`)

`primeMap f` extends a map `f` of the primes multiplicatively (`∏ q^e ↦ ∏ f(q)^e`);
`primeMapIso` is the induced order isomorphism of factorization posets (apply `primeMap f` to
every factor), for any `f`, `g` that are mutually inverse on the divisors. For a permutation `π`
of the primes of `n` preserving exponents (the paper's colour permutations), `f = π`,
`g = π⁻¹` give an automorphism of the factorizations of `n`. The paper's Theorem 1.1 is
`AutFromPrimes n`; `autFromPrimes_of_coreRigid` reduces it to the core `CoreRigid n` plus the
statement that every automorphism agrees on the singleton coatoms with one coming from the
primes (the paper's (C) and the colour correction of Theorem 4.2). -/

/-! ### The remaining case: `n / q` a square

When `q ^ 2 ∣ n` and `n / q = a ^ 2` with `a ≠ q` (so `n = q^(2k+1) m^2`, `k ≥ 1`, `m > 1`),
`fix_xq_or` leaves `ψ x_q ∈ {x_q, {q, a, a}}`. Take a prime `s ≠ q` dividing `n`; then `n / s` is
not a square (the exponent of `q` is odd), so `τ_s` is the identity by induction and `ψ` fixes
every factorization containing `s`. If `ψ x_q = {q, a, a}`, the cover `{q^2, n / q^2}` of `x_q`
goes to the cover `{qa, a}` (the other cover `c_q` is fixed). Splitting off `s` gives a
factorization `z ∋ s` below `{qa, a}` but not below `{q^2, n / q^2}` (no factors of `z` multiply
to `q^2`); `z` is fixed, a contradiction (`fix_xq_bad`). -/

/-! ### Singleton coatoms are recognised locally (`W3`, the paper's (C)) for cube-free `n`

Call two coatoms *adjacent* if they have a common lower cover, and a coatom *universal* if it
is adjacent to every other coatom; automorphisms preserve both notions (`universal_map`).
* Every singleton coatom `{q, n / q}` is universal (`singletonCoatom_universal`): for a coatom
  `{u, v}` with `q ∣ u`, `u = q x`, the factorization `{q, x, v}` lies below both.
* Two adjacent coatoms `c ≠ c'` share the structure of a 3-part factorization, so some factor
  of `c'` divides some factor of `c` (`adj_part`).
* For cube-free `n`, a coatom `{a, b}` with neither factor prime is not universal: if `a`, `b`
  are coprime, with primes `p ∣ a`, `r ∣ b`, the coatom `{p r, n / (p r)}` is not adjacent
  to it;
  if they share a prime `p`, use `{p^2, n / p^2}` (`not_universal_cubefree`).
Hence every automorphism maps singleton coatoms to singleton coatoms
(`map_singletonCoatom_cubefree`). This replaces the paper's counting invariant `D` by a local
one. (Universality characterises the singleton coatoms exactly when all exponents are `≤ 2`;
for a prime of exponent `≥ 3`, `{p^2, n / p^2}` is also universal.) -/

/-- Two coatoms are adjacent if they have a common lower cover. -/
def Adj {n : ℕ} (c c' : Factorization n) : Prop := ∃ x, Cov x c ∧ Cov x c'

/-- A coatom adjacent to every other coatom. -/
def UniversalCoatom {n : ℕ} (c : Factorization n) : Prop :=
  c.val.card = 2 ∧ ∀ c' : Factorization n, c'.val.card = 2 → c' = c ∨ Adj c c'

theorem universal_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {c : Factorization n}
    (h : UniversalCoatom c) : UniversalCoatom (ψ c) := by
  refine ⟨by rw [orderIso_card]; exact h.1, fun c' hc' => ?_⟩
  rcases h.2 (ψ.symm c') (by rw [orderIso_card]; exact hc') with e | ⟨x, h1, h2⟩
  · left
    rw [← e, OrderIso.apply_symm_apply]
  · right
    refine ⟨ψ x, cov_map ψ h1, ?_⟩
    have := cov_map ψ h2
    rwa [OrderIso.apply_symm_apply] at this

theorem mem_two {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = n) :
    a ::ₘ b ::ₘ 0 ∈ factorizations n := by
  apply mem_factorizations_iff.mpr
  refine ⟨by simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one]; exact h, ?_⟩
  intro t ht
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact ha
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact hb
  · simp at ht

theorem mem_three {n a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : a * b * c = n) :
    a ::ₘ b ::ₘ c ::ₘ 0 ∈ factorizations n := by
  apply mem_factorizations_iff.mpr
  refine ⟨by simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one]; rw [← h, mul_assoc], ?_⟩
  intro t ht
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact ha
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact hb
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact hc
  · simp at ht

theorem mem_pair {x a b : ℕ} (h : x ∈ a ::ₘ b ::ₘ 0) : x = a ∨ x = b := by
  rcases Multiset.mem_cons.mp h with h | h
  · exact Or.inl h
  rcases Multiset.mem_cons.mp h with h | h
  · exact Or.inr h
  · simp at h

theorem two_vals {n : ℕ} (c : Factorization n) {a b : ℕ} (hc : c.val = a ::ₘ b ::ₘ 0) :
    2 ≤ a ∧ 2 ≤ b ∧ a * b = n := by
  have hp := factorization_prod c.property
  have h2 := factorization_factors c.property
  rw [hc] at hp h2
  exact ⟨h2 a (Multiset.mem_cons_self _ _),
    h2 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)), by simpa using hp⟩

theorem adj_singleton_aux {n q u v : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (c' : Factorization n) (hc' : c'.val = u ::ₘ v ::ₘ 0) (hqu : q ∣ u) :
    c' = singletonCoatom hq hqn h1 ∨ Adj (singletonCoatom hq hqn h1) c' := by
  obtain ⟨hu2, hv2, huv⟩ := two_vals c' hc'
  obtain ⟨x, rfl⟩ := hqu
  have hnq : n / q = x * v := by rw [← huv, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
  by_cases hx : x = 1
  · subst hx
    left
    apply Subtype.ext
    rw [hc']
    show _ = ({q, n / q} : Multiset ℕ)
    rw [hnq, mul_one, one_mul]
    rfl
  · right
    have hx2 : 2 ≤ x := by
      rcases Nat.lt_or_ge x 2 with h | h
      · interval_cases x
        · simp at hu2
        · exact absurd rfl hx
      · exact h
    let z : Factorization n := ⟨q ::ₘ x ::ₘ v ::ₘ 0, mem_three hq.two_le hx2 hv2 huv⟩
    refine ⟨z, ?_, ?_⟩
    · apply cov_of_merge
      refine ⟨x, v, q ::ₘ 0, ?_, ?_⟩
      · show q ::ₘ x ::ₘ v ::ₘ 0 = x ::ₘ v ::ₘ q ::ₘ 0
        rw [Multiset.cons_swap q x, Multiset.cons_swap q v]
      · show ({q, n / q} : Multiset ℕ) = (x * v) ::ₘ q ::ₘ 0
        rw [hnq, Multiset.insert_eq_cons]
        exact Multiset.cons_swap _ _ _
    · exact cov_of_merge ⟨q, x, v ::ₘ 0, rfl, hc'⟩

/-- **Every singleton coatom is universal.** -/
theorem singletonCoatom_universal {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) :
    UniversalCoatom (singletonCoatom hq hqn h1) := by
  refine ⟨by show ({q, n / q} : Multiset ℕ).card = 2; simp, fun c' hc' => ?_⟩
  obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.mp hc'
  have hc'' : c'.val = u ::ₘ v ::ₘ 0 := by rw [huv]; rfl
  obtain ⟨-, -, hp⟩ := two_vals c' hc''
  have hd : q ∣ u * v := by rw [hp]; exact hqn
  rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
  · exact adj_singleton_aux hq hqn h1 c' hc'' h
  · exact adj_singleton_aux hq hqn h1 c' (by rw [hc'']; exact Multiset.cons_swap _ _ _) h

theorem perm_three (a b c : ℕ) : a ::ₘ b ::ₘ ({c} : Multiset ℕ) = c ::ₘ a ::ₘ b ::ₘ 0 := by
  rw [show ({c} : Multiset ℕ) = c ::ₘ 0 from rfl, Multiset.cons_swap b c, Multiset.cons_swap a c]

/-- Two distinct adjacent coatoms: some factor of `c'` divides some factor of `c`. -/
theorem adj_part {n : ℕ} {c c' : Factorization n} (h : Adj c c') (hc : c.val.card = 2)
    (hne : c' ≠ c) : ∃ y ∈ c'.val, ∃ P ∈ c.val, y ∣ P := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨s1, s2, S, hx, hcv⟩ := merge_of_cov h1
  obtain ⟨s1', s2', S', hx', hcv'⟩ := merge_of_cov h2
  have hS : S.card = 1 := by rw [hcv, Multiset.card_cons] at hc; omega
  obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hS
  have hS' : S'.card = 1 := by
    have := congrArg Multiset.card (hx.symm.trans hx')
    simp only [Multiset.card_cons, Multiset.card_singleton] at this
    omega
  obtain ⟨t', rfl⟩ := Multiset.card_eq_one.mp hS'
  have hyc : t' ∈ c'.val := by
    rw [hcv']; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self t')
  have hPc : s1 * s2 ∈ c.val := by rw [hcv]; exact Multiset.mem_cons_self _ _
  have ht' : t' ∈ s1 ::ₘ s2 ::ₘ ({t} : Multiset ℕ) := by
    rw [← hx, hx']
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self t'))
  rcases Multiset.mem_cons.mp ht' with e | ht'
  · exact ⟨t', hyc, s1 * s2, hPc, e ▸ dvd_mul_right _ _⟩
  rcases Multiset.mem_cons.mp ht' with e | ht'
  · exact ⟨t', hyc, s1 * s2, hPc, e ▸ dvd_mul_left _ _⟩
  · rw [Multiset.mem_singleton] at ht'
    subst ht'
    exfalso
    apply hne
    apply Subtype.ext
    have e : s1' ::ₘ s2' ::ₘ 0 = s1 ::ₘ s2 ::ₘ 0 := by
      have h3 := hx'.symm.trans hx
      rw [perm_three, perm_three] at h3
      exact (Multiset.cons_inj_right t').mp h3
    have hpr := congrArg Multiset.prod e
    simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hpr
    rw [hcv', hcv, hpr]

/-! ### The colour correction (`W4`), and Theorem 1.1 for squarefree `n`

If every automorphism maps each singleton coatom `c_q` to a singleton coatom `c_{q'}` with the
same exponent (`CoatomMapProp`, the paper's (C) plus exponent preservation), then the induced
map `q ↦ q'` of the primes (`coatomPerm`) is a bijection preserving exponents, the automorphism
`primeMapIso` it defines agrees with `ψ` on the singleton coatoms, and `CoreRigid n`
(`coreRigid_all`) forces them to be equal (`autFromPrimes_of_coatomMap`). For squarefree `n`
both hypotheses hold (`map_singletonCoatom_cubefree`), giving Theorem 1.1 for every squarefree
`n` (`autFromPrimes_sqfree`; the classical `Aut(Π_k) = S_k`). -/

theorem pair_eq {x u y v : ℕ} (h : ({x, u} : Multiset ℕ) = {y, v}) :
    (x = y ∧ u = v) ∨ (x = v ∧ u = y) := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_eq_cons] at h
  rcases h with ⟨h1, h2⟩ | ⟨-, cs, h1, h2⟩
  · exact Or.inl ⟨h1, Multiset.singleton_inj.mp h2⟩
  · right
    have hy : y ∈ ({u} : Multiset ℕ) := by rw [h1]; exact Multiset.mem_cons_self _ _
    have hx : x ∈ ({v} : Multiset ℕ) := by rw [h2]; exact Multiset.mem_cons_self _ _
    exact ⟨Multiset.mem_singleton.mp hx, (Multiset.mem_singleton.mp hy).symm⟩

/-! ### Exponent preservation (`W4`) by atoms outside a singleton coatom, and Theorem 1.1 for
cube-free `n`

Local invariant: the atoms (upper covers of the bottom) that are *not* below a singleton
coatom `c_p` are the merges of two prime factors that use up every copy of `p`. If `p^2 ∣ n`
there is at most one (`atom_out_unique`: it must be `{p^2} ∪ rest`); if `p ∥ n` and `n` has two
further primes `r ≠ s`, the merges `{p r} ∪ …` and `{p s} ∪ …` give two
(`two_atoms_out`). Automorphisms fix the bottom and preserve covers, so they cannot map `c_q`
with `q ∥ n` to `c_p` with `p^2 ∣ n` (`not_sq_of_map`). For cube-free `n` this is exactly
exponent preservation, except for `n = p^2 q`, where the swap of the two coatoms is a genuine
non-prime automorphism (mass 3). This replaces the paper's shape recovery (H2) by a count of
atoms (one versus at least two). -/

theorem prime_of_mem_bot {n : ℕ} (hn : 0 < n) {t : ℕ}
    (ht : t ∈ (factorizationBottom hn).val) : t.Prime :=
  Nat.prime_of_mem_primeFactorsList (by exact Multiset.mem_coe.mp ht)

theorem mem_bot {n t : ℕ} (hn : 0 < n) (ht : t.Prime) (htn : t ∣ n) :
    t ∈ (factorizationBottom hn).val := by
  show t ∈ (n.primeFactorsList : Multiset ℕ)
  rw [Multiset.mem_coe]
  exact (Nat.mem_primeFactorsList hn.ne').mpr ⟨ht, htn⟩

/-! ### Theorem 1.1 for one colour, and the general case from (C)

* One colour (`autFromPrimes_prime_pow`): from `one_colour_rigid`.
* General `n`: the atoms outside `c_p` number `ω - 1`, `1` or `0` according as `p ∥ n`,
  `p^2 ∥ n` or `p^3 ∣ n` (`atom_qr`, `atom_out_sq`, `no_atom_out`). So an automorphism with
  `ψ c_q = c_p` keeps the exponent class `min(e, 3)` (`cube_iff_of_map`, `not_sq_of_map`),
  except for `n = p^2 q`. Hence (C) alone gives Theorem 1.1 whenever all exponents `≥ 3` are
  equal (`autFromPrimes_of_C`). What remains open in this local approach is (C) itself when
  some exponent is `≥ 3` (universality no longer characterises singleton coatoms: `{p^2, n/p^2}`
  is also universal), and the separation of different exponents `≥ 3`. -/

/-- The paper's (C): automorphisms map singleton coatoms to singleton coatoms. -/
def SingletonCoatomsPreserved (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
    ∃ q', q'.Prime ∧ q' ∣ n ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'}

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! # Several colours, part 2: exponents, (C) for a second family, faithfulness

Results of this part (all by local arguments, no finite computation):
* `count_eq_of_map` (`X2`): an automorphism with `ψ c_q = c_p` has `e_q = e_p`, for every
  `n ≠ a^2 b`. Hence `autFromPrimes_of_SCP`: Theorem 1.1 follows from (C) alone, for every
  `n ≠ q^5, a^2 b`.
* `map_singleton_small`: (C) for every singleton coatom `c_q` with `e_q ≤ 2`, in every `n`.
* `scp_big`, `autFromPrimes_big` (`X1`, `X3` for a family): (C) and Theorem 1.1 when one prime
  has exponent `≥ 6` and all others `≤ 2`; with `autFromPrimes_cubefree` this gives
  `autFromPrimes_of_one_big`.
* `primeMapIso_faithful`, `cardFactors_eq_of_iso` (`X4`, parts).
Not reached: (C) when two primes have exponent `≥ 3`, or one prime has exponent `3`, `4` or `5`
(the induction of `fix_big_of_fix_small` removes the other primes one at a time and needs the
rigidity of the one-colour poset of `p^a`, proved only for `a ≥ 6`, and needs the other
singleton coatoms to be fixed first, known only for exponents `≤ 2`);
the full shape recovery of Theorem 1.2. -/

/-! ## Exponents from the elements outside a singleton coatom (`X2`)

Write `B` for the bottom (the prime factors with multiplicity), `Ω = card B`, `e = count q B`.
An element `x` is outside `c_q` iff `q ∉ x`. Writing `x` as products of blocks of `B`, a block
other than `{q}` holds at most `2 (card - 1)` copies of `q` (`block_count`), so
`e + 2 card x ≤ 2 Ω` for every `x` outside `c_q` (`count_add_card_le`). Equality forces every
block to be a prime `≠ q` or `{q, q}` (`block_eq`), so for even `e` there is exactly one
element outside `c_q` of card `Ω - e/2` (`out_unique_even`), while for odd `e ≥ 3` there are two
(`{q^3, q^2, …}` and `{q r, q^2, …}`), and for `e = 1` there are `ω - 1`. These are statements
about the order alone (`OutAt`, `UniqAt`), so an automorphism with `ψ c_q = c_p` gives
`⌈e_q/2⌉ = ⌈e_p/2⌉` and the same parity, i.e. `e_q = e_p`, except for `n = p^2 q`
(`count_eq_of_map`). This generalises the atom count of `not_sq_of_map` / `cube_iff_of_map`
(the case `⌈e/2⌉ = 1`) and replaces the paper's H2 by a local argument. -/

theorem not_prime_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ (a * b).Prime := by
  intro h
  rcases Nat.prime_mul_iff.mp h with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega

/-! ## (C) for every prime of exponent `≤ 2`, in every `n`

A non-singleton coatom `{a, b}` with an atom outside it is not universal
(`singleton_of_universal_out`): if the atom merges the primes `s, t`, then `s t ∤ a`, `s t ∤ b`
(else the atom lies below, `atom_le_of_dvd`), and the coatom `{s t, n / (s t)}` shares no
divisibility with `{a, b}`. A singleton coatom `c_q` with `e_q ≤ 2` has an atom outside
(`atom_out_of_not_cube`), and automorphisms preserve atoms, `≤` and universality, so they map
such `c_q` to singleton coatoms (`map_singleton_small`). -/

/-! ## (C) when exactly one prime has exponent `≥ 3`, and it is `≥ 6` (`X1`, a family)

Local argument, by strong induction on `n` (`fix_big_of_fix_small`): let `p` be the only prime
with `p^3 ∣ n` (and `p^6 ∣ n`), and let `ψ` fix `c_s` for every other prime `s`. Take such an
`s = r`. The induced `τ_r` on `n / r` fixes `c'_s` for `s ≠ r, p` (Lemma 3.1(c)) and `c'_r`
(it maps `c'_r` to a singleton coatom by `map_singleton_small`, of the same exponent by
`count_eq_of_map`, and the others are taken); by induction it fixes `c'_p`, so `τ_r = id` by
`coreRigid_all`, and `ψ` fixes every factorization containing `r`. In particular it fixes
`y = {p, r, n / (p r)} < c_p`, so `ψ c_p` is an upper cover of `y`: `c_p`, `c_r` (taken) or
`{p r, n / (p r)}`. The last is excluded by the elements outside: every atom lies below `c_p`
(`p^3 ∣ n`), but if `r^2 ∥ n` the atom `{r^2, …}` is not below `{p r, n/(p r)}`, and if `r ∥ n`
the element `{p^2 r, …}` of card `Ω - 2` is not, while every element of card `Ω - 2` lies below
`c_p` (`e_p ≥ 5`, `count_add_card_le`). The base is one colour (`one_colour_rigid`). -/

/-- Two primes with the same singleton coatom are equal (when `n ≠ t t'`). -/
theorem prime_eq_of_val {n t t' : ℕ} (ht' : t' ∣ n) (h : ({t, n / t} : Multiset ℕ) = {t', n / t'})
    (hne : n ≠ t * t') : t = t' := by
  rcases pair_eq h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1
  · exfalso; apply hne
    rw [h1, Nat.div_mul_cancel ht']

/-! ## Summary theorem (`X3`) and faithfulness (`X4`) -/

/-- An order isomorphism between factorization posets maps the bottom to the bottom. -/
theorem iso_bot {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (e : Factorization n ≃o Factorization m) :
    e (factorizationBottom hn) = factorizationBottom hm := by
  apply le_antisymm
  · have h := e.monotone (factorizationBottom_le hn (e.symm (factorizationBottom hm)))
    rwa [OrderIso.apply_symm_apply] at h
  · exact factorizationBottom_le hm _

/-- **Part of Theorem 1.2 (`X4`)**: isomorphic factorization posets have the same number of
prime factors with multiplicity, `Ω(n) = Ω(m)` (for `n, m ≥ 2`). -/
theorem cardFactors_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) :
    n.primeFactorsList.length = m.primeFactorsList.length := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have h := Order.coheight_orderIso e (factorizationBottom hn0)
  rw [iso_bot hn0 hm0 e, coheight_eq_card_sub_one _ _ rfl,
    coheight_eq_card_sub_one _ (factorizationBottom hn0) rfl] at h
  have h' : (factorizationBottom hm0).val.card - 1 = (factorizationBottom hn0).val.card - 1 := by
    exact_mod_cast h
  have c1 : (factorizationBottom hn0).val.card = n.primeFactorsList.length := Multiset.coe_card _
  have c2 : (factorizationBottom hm0).val.card = m.primeFactorsList.length := Multiset.coe_card _
  have l1 : n.primeFactorsList ≠ [] := fun h => by
    rcases (Nat.primeFactorsList_eq_nil n).mp h with h | h <;> omega
  have l2 : m.primeFactorsList ≠ [] := fun h => by
    rcases (Nat.primeFactorsList_eq_nil m).mp h with h | h <;> omega
  have p1 := List.length_pos_of_ne_nil l1
  have p2 := List.length_pos_of_ne_nil l2
  omega

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## (C) for every `n` with two distinct primes except `n = p^3 r`; Theorems 1.1 and 1.2

Plan (after the paper proof `ANS-255`, "condition (C), local proof"; differences are noted):

* **Universal coatoms** (`universal_form`, `ANS-255` Lemmas A1, A2): a universal coatom is
  `c_{p,k} = {p^k, n/p^k}` with `k = 1` (a singleton coatom) or `p ∣ n/p^k`. Non-universality is
  shown by exhibiting a coatom `{u, n/u}` with `u` incomparable under divisibility to both
  factors (`not_universal_of_quad`). In case (i) of A1, `u = s t` suffices (ANS-255 uses
  `u = s t^{e_t}`).
* **Common lower covers** (`common_lower_eq`, Lemma C1 in the case used, one side a singleton
  coatom; `two_common_generic`, Lemma C2): `c_p` and `c_{p,k}` (`k ≥ 2`) have two common lower
  covers, while `c_q` and `{r^j, n/r^j}` (`r ≠ q`) have at most one.
* **Lower-cover count** `L = lowerCount` (Lemmas L0, L1): `L({a, b}) = coat(a) + coat(b)` for
  `a ≠ b` (`lowerCount_pair`), `coat(x) = ⌊(τ(x) - 1)/2⌋` (`coat_formula`), hence
  `L(c_{p,k}) = ⌊k/2⌋ + ⌊((e-k+1) T - 1)/2⌋` (`lowerCount_pk`) and `L(c_{p,k}) ≤ L(c_p)`, with
  equality only for `k = 2`, `T = τ(R_p) ∈ {2, 3}` (`3` only for even `e`) (`L_ineq`).
* **(C)** (`scp_general`): if `ψ c_q = c_{p,k}` with `k ≥ 2`, then `ψ⁻¹ c_p = c_{q,j}`, `j ≥ 2`,
  and `L(c_p) = L(c_{q,j}) ≤ L(c_q) = L(c_{p,k}) ≤ L(c_p)`. `ANS-255` needs strict inequality and
  so excludes `n = p^e r` (`e ≥ 3`) and `n = p^e r^2` (`e` even), treating `(5,1)`, `(4,2)` by
  hand with a count `D2`. Here the equality case is closed for all such `n` by a new invariant
  (`TwoThin`): `c_{p,2}` has two lower covers with at most two upper covers each
  (`{p, p, n/p^2}`, `{p^2, p^2, n/p^4}`, needs `p^4 ∣ n`, `twoThin_p2`), while `c_q` has at
  most one unless `n / q` is a square (`not_twoThin_singleton`), and `τ(n/q) = e_q τ(R_q)` is
  even in the equality case. The only remaining exception is `n = p^3 r`, where (C) is false.
* **Theorem 1.1** (`autFromPrimes_multi`, `autFromPrimes_of_six`): with `autFromPrimes_of_SCP`
  and `autFromPrimes_prime_pow`, every automorphism comes from the primes when `Ω(n) ≥ 6`,
  and for every `n` with two distinct primes other than `a^2 b` and `p^3 r`.
* **Theorem 1.2** (`expMultiset_eq_of_iso`): the same argument works for isomorphisms
  `Factorization n ≃o Factorization m` (`scp_iso`); singleton coatoms correspond, their lower
  intervals give `Factorization (n/q) ≃o Factorization (m/σ q)` (`quotIso`), and a strong
  induction on `Ω` with a counting step (`count_step`) recovers the exponents. -/

instance factorization_finite (n : ℕ) : Finite (Factorization n) :=
  (factorizations n).finite_toSet.to_subtype

/-- A coatom given by a pair of factors. -/
def pairF {n : ℕ} (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = n) : Factorization n :=
  ⟨a ::ₘ b ::ₘ 0, mem_two ha hb h⟩

theorem pair_eq' {x u y v : ℕ} (h : x ::ₘ u ::ₘ 0 = y ::ₘ v ::ₘ 0) :
    (x = y ∧ u = v) ∨ (x = v ∧ u = y) := pair_eq h

theorem dvd_of_mul_eq_of_dvd {a b u v : ℕ} (h : u * v = a * b) (ha : 0 < a) (hva : v ∣ a) :
    b ∣ u := by
  obtain ⟨w, rfl⟩ := hva
  have hv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  refine ⟨w, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hv
  rw [mul_comm v u, h]; ring

/-- **Non-adjacency test** (`ANS-255`, Lemma 0b, one direction): if `u v = n` and `u` is
incomparable under divisibility with both `a` and `b`, the coatom `{a, b}` is not universal
(the coatom `{u, v}` is not adjacent to it). -/
theorem not_universal_of_quad {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (u v : ℕ) (huv : u * v = n)
    (h1 : ¬ u ∣ a) (h2 : ¬ u ∣ b) (h3 : ¬ a ∣ u) (h4 : ¬ b ∣ u) : ¬ UniversalCoatom c := by
  rintro ⟨hc2, hU⟩
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  have hu2 : 2 ≤ u := by
    rcases Nat.lt_or_ge u 2 with h | h
    · interval_cases u
      · exact absurd (dvd_zero a) h3
      · exact absurd (one_dvd a) h1
    · exact h
  have hv2 : 2 ≤ v := by
    rcases Nat.lt_or_ge v 2 with h | h
    · interval_cases v
      · simp at huv; subst huv; nlinarith
      · rw [mul_one] at huv
        exact absurd ⟨b, by rw [huv, hab]⟩ h3
    · exact h
  let c' : Factorization n := pairF u v hu2 hv2 huv
  have hne : c' ≠ c := by
    intro e
    have : u ∈ c.val := by rw [← e]; show u ∈ u ::ₘ v ::ₘ 0; exact Multiset.mem_cons_self _ _
    rw [hc] at this
    rcases mem_pair this with h | h
    · exact h1 (h ▸ dvd_rfl)
    · exact h2 (h ▸ dvd_rfl)
  rcases hU c' (by simp [c', pairF]) with e | hadj
  · exact hne e
  obtain ⟨y, hy, P, hP, hyP⟩ := adj_part hadj hc2 hne
  rw [hc] at hP
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  rcases mem_pair hy with hy | hy <;> rcases mem_pair hP with hP | hP <;> rw [hy, hP] at hyP
  · exact h1 hyP
  · exact h2 hyP
  · exact h4 (dvd_of_mul_eq_of_dvd (huv.trans hab.symm) ha0 hyP)
  · exact h3 (dvd_of_mul_eq_of_dvd (by rw [huv, ← hab, mul_comm]) hb0 hyP)

theorem prime_eq_of_dvd_pow {s t k : ℕ} (hs : s.Prime) (ht : t.Prime) (h : s ∣ t ^ k) : s = t :=
  (Nat.prime_dvd_prime_iff_eq hs ht).mp (hs.dvd_of_dvd_pow h)

/-- Case (ii) of `ANS-255`, Lemma A1: two distinct primes dividing both `a` and `b`. -/
theorem not_universal_shared {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s ≠ t)
    (hsa : s ∣ a) (hsb : s ∣ b) (hta : t ∣ a) (htb : t ∣ b) : ¬ UniversalCoatom c := by
  intro hU
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hn0 : n ≠ 0 := by rw [← hab]; exact mul_ne_zero ha0 hb0
  set M := max (a.factorization s) (b.factorization s) with hM
  have hfa : 1 ≤ a.factorization s := (hs.pow_dvd_iff_le_factorization ha0).mp (by simpa using hsa)
  have hfb : 1 ≤ b.factorization s := (hs.pow_dvd_iff_le_factorization hb0).mp (by simpa using hsb)
  have hun : s ^ (M + 1) ∣ n := by
    rw [hs.pow_dvd_iff_le_factorization hn0, ← hab, Nat.factorization_mul ha0 hb0]
    simp only [Finsupp.add_apply]
    omega
  refine not_universal_of_quad c hc (s ^ (M + 1)) (n / s ^ (M + 1)) (Nat.mul_div_cancel' hun)
    ?_ ?_ ?_ ?_ hU
  · rw [hs.pow_dvd_iff_le_factorization ha0]; omega
  · rw [hs.pow_dvd_iff_le_factorization hb0]; omega
  · intro h
    exact hst (prime_eq_of_dvd_pow ht hs (dvd_trans hta h)).symm
  · intro h
    exact hst (prime_eq_of_dvd_pow ht hs (dvd_trans htb h)).symm

theorem other_prime {x s : ℕ} (hx : 2 ≤ x) (hpp : ∀ p k, p.Prime → x ≠ p ^ k) :
    ∃ t, t.Prime ∧ t ∣ x ∧ t ≠ s := by
  by_contra h
  push Not at h
  exact hpp s _ (by
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    have := h p hp hpx; subst this; exact hp)
    (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hd hdx => h _ hd hdx))

/-- **`ANS-255`, Lemma A1**: in a universal coatom `{a, b}`, `a` or `b` is a prime power. -/
theorem universal_primePow {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (hU : UniversalCoatom c) :
    ∃ p k, p.Prime ∧ (a = p ^ k ∨ b = p ^ k) := by
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  by_contra hno
  push Not at hno
  have hpa : ∀ p k, p.Prime → a ≠ p ^ k := fun p k hp => (hno p k hp).1
  have hpb : ∀ p k, p.Prime → b ≠ p ^ k := fun p k hp => (hno p k hp).2
  have hc' : c.val = b ::ₘ a ::ₘ 0 := by rw [hc]; exact Multiset.cons_swap _ _ _
  by_cases hi : ∃ s, s.Prime ∧ s ∣ a ∧ ¬ s ∣ b
  · obtain ⟨s, hs, hsa, hsb⟩ := hi
    by_cases hj : ∃ t, t.Prime ∧ t ∣ b ∧ ¬ t ∣ a
    · obtain ⟨t, ht, htb, hta⟩ := hj
      obtain ⟨s2, hs2, hs2a, hs2s⟩ := other_prime ha2 hpa (s := s)
      obtain ⟨t2, ht2, ht2b, ht2t⟩ := other_prime hb2 hpb (s := t)
      have hst : s * t ∣ n := hab ▸ mul_dvd_mul hsa htb
      refine not_universal_of_quad c hc (s * t) (n / (s * t)) (Nat.mul_div_cancel' hst)
        ?_ ?_ ?_ ?_ hU
      · exact fun h => hta (dvd_trans (dvd_mul_left t s) h)
      · exact fun h => hsb (dvd_trans (dvd_mul_right s t) h)
      · intro h
        rcases (Nat.Prime.dvd_mul hs2).mp (dvd_trans hs2a h) with h' | h'
        · exact hs2s ((Nat.prime_dvd_prime_iff_eq hs2 hs).mp h')
        · exact hta ((Nat.prime_dvd_prime_iff_eq hs2 ht).mp h' ▸ hs2a)
      · intro h
        rcases (Nat.Prime.dvd_mul ht2).mp (dvd_trans ht2b h) with h' | h'
        · exact hsb ((Nat.prime_dvd_prime_iff_eq ht2 hs).mp h' ▸ ht2b)
        · exact ht2t ((Nat.prime_dvd_prime_iff_eq ht2 ht).mp h')
    · push Not at hj
      obtain ⟨t, ht, htb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
      obtain ⟨t2, ht2, ht2b, ht2t⟩ := other_prime hb2 hpb (s := t)
      exact not_universal_shared c hc' ht ht2 (Ne.symm ht2t) htb (hj t ht htb) ht2b
        (hj t2 ht2 ht2b) hU
  · push Not at hi
    obtain ⟨s, hs, hsa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    obtain ⟨s2, hs2, hs2a, hs2s⟩ := other_prime ha2 hpa (s := s)
    exact not_universal_shared c hc hs hs2 (Ne.symm hs2s) hsa (hi s hs hsa) hs2a
      (hi s2 hs2 hs2a) hU

theorem universal_form_aux {n : ℕ} (c : Factorization n) {a b p k : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (hU : UniversalCoatom c) (hp : p.Prime) (ha : a = p ^ k) :
    ∃ p k, p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ n ∧ c.val = p ^ k ::ₘ (n / p ^ k) ::ₘ 0 ∧
      (k = 1 ∨ p ∣ n / p ^ k) := by
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  subst ha
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at ha2
    · exact h
  have hpk : p ^ k ∣ n := ⟨b, hab.symm⟩
  have hb : n / p ^ k = b := by rw [← hab, Nat.mul_div_cancel_left _ (by positivity)]
  by_cases hk1 : k = 1
  · exact ⟨p, k, hp, hk, hpk, by rw [hb, hc], Or.inl hk1⟩
  by_cases hpb : p ∣ b
  · exact ⟨p, k, hp, hk, hpk, by rw [hb, hc], Or.inr (hb ▸ hpb)⟩
  by_cases hbp : b.Prime
  · refine ⟨b, 1, hbp, le_rfl, ⟨p ^ k, by rw [← hab, mul_comm, pow_one]⟩, ?_, Or.inl rfl⟩
    rw [pow_one, hc, ← hab, Nat.mul_div_cancel _ hbp.pos]
    exact Multiset.cons_swap _ _ _
  exfalso
  obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hrp : r ≠ p := fun e => hpb (e ▸ hrb)
  have hk2 : 2 ≤ k := by omega
  have hprn : p * r ∣ n := hab ▸ mul_dvd_mul (dvd_pow_self p (by omega)) hrb
  apply not_universal_of_quad c hc (p * r) (n / (p * r)) (Nat.mul_div_cancel' hprn) _ _ _ _ hU
  · exact fun h => hrp (prime_eq_of_dvd_pow hr hp (dvd_trans (dvd_mul_left r p) h))
  · exact fun h => hpb (dvd_trans (dvd_mul_right p r) h)
  · intro h
    have h2 : p * p ∣ p * r := dvd_trans (by rw [← pow_two]; exact pow_dvd_pow p hk2) h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos h2)).symm
  · intro h
    have hcop : Nat.Coprime b p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb))
    have hbr : b ∣ r := hcop.dvd_of_dvd_mul_left h
    rcases (Nat.dvd_prime hr).mp hbr with h' | h'
    · omega
    · exact hbp (h' ▸ hr)

/-- **Universal coatoms** (`ANS-255`, Lemmas A1 and A2): every universal coatom is
`{p^k, n / p^k}` with `k = 1` (a singleton coatom) or `p ∣ n / p^k`. -/
theorem universal_form {n : ℕ} (c : Factorization n) (hU : UniversalCoatom c) :
    ∃ p k, p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ n ∧ c.val = p ^ k ::ₘ (n / p ^ k) ::ₘ 0 ∧
      (k = 1 ∨ p ∣ n / p ^ k) := by
  obtain ⟨a, b, hab0⟩ := Multiset.card_eq_two.mp hU.1
  have hc : c.val = a ::ₘ b ::ₘ 0 := by rw [hab0]; rfl
  obtain ⟨p, k, hp, h | h⟩ := universal_primePow c hc hU
  · exact universal_form_aux c hc hU hp h
  · exact universal_form_aux c (by rw [hc]; exact Multiset.cons_swap _ _ _) hU hp h

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- Two coatoms with two distinct common lower covers (`ANS-255`'s double adjacency DA). -/
def TwoCommon {n : ℕ} (c c' : Factorization n) : Prop :=
  ∃ x x', x ≠ x' ∧ Cov x c ∧ Cov x c' ∧ Cov x' c ∧ Cov x' c'

theorem cov_map_iff {m : ℕ} (ψ : Factorization m ≃o Factorization m) {x y : Factorization m} :
    Cov (ψ x) (ψ y) ↔ Cov x y := by
  refine ⟨fun h => ?_, cov_map ψ⟩
  have := cov_map ψ.symm h
  simpa using this

theorem twoCommon_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {c c' : Factorization n}
    (h : TwoCommon c c') : TwoCommon (ψ c) (ψ c') := by
  obtain ⟨x, x', hne, h1, h2, h3, h4⟩ := h
  exact ⟨ψ x, ψ x', fun e => hne (ψ.injective e), cov_map ψ h1, cov_map ψ h2, cov_map ψ h3,
    cov_map ψ h4⟩

theorem card_of_cov_pair {n : ℕ} {x c : Factorization n} (h : Cov x c) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) :
    ∃ s1 s2 t, x.val = s1 ::ₘ s2 ::ₘ t ::ₘ 0 ∧ c.val = (s1 * s2) ::ₘ t ::ₘ 0 := by
  obtain ⟨s1, s2, S, hx, hcv⟩ := merge_of_cov h
  have hS : S.card = 1 := by
    have := congrArg Multiset.card (hcv.symm.trans hc)
    simp at this; omega
  obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hS
  exact ⟨s1, s2, t, hx, hcv⟩

theorem eq_three_of_mem {x : Multiset ℕ} (hc : x.card = 3) {a b : ℕ} (ha : a ∈ x) (hb : b ∈ x)
    (hab : a ≠ b) : ∃ w, x = a ::ₘ b ::ₘ w ::ₘ 0 := by
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hb' : b ∈ s := (Multiset.mem_cons.mp hb).resolve_left (Ne.symm hab)
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hb'
  simp only [Multiset.card_cons] at hc
  obtain ⟨w, rfl⟩ := Multiset.card_eq_one.mp (by omega : s'.card = 1)
  exact ⟨w, rfl⟩

theorem mem_three' {x a b c : ℕ} (h : x ∈ a ::ₘ b ::ₘ c ::ₘ 0) : x = a ∨ x = b ∨ x = c := by
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h
  exact h

/-- **`ANS-255`, Lemma C1** (the case used: one side a singleton coatom `c_q`, the other
`{r^j, n / r^j}` with `r ≠ q`, different from `c_q`): every common lower cover is
`{q, r^j, n / (q r^j)}`, so there is at most one. -/
theorem common_lower_eq {n q r j : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hqn : q ∣ n) (h1 : 1 < n / q) (d : Factorization n)
    (hd : d.val = r ^ j ::ₘ (n / r ^ j) ::ₘ 0) (hne : d ≠ singletonCoatom hq hqn h1)
    {x : Factorization n} (hx1 : Cov x (singletonCoatom hq hqn h1)) (hx2 : Cov x d) :
    x.val = q ::ₘ r ^ j ::ₘ (n / (q * r ^ j)) ::ₘ 0 := by
  have hqx : q ∈ x.val := (le_singletonCoatom_iff hq hqn h1 x).mp hx1.1
  obtain ⟨s1, s2, t, hx, hdv⟩ := card_of_cov_pair hx2 hd
  have hx3 : x.val.card = 3 := by rw [hx]; simp
  have hxp := factorization_prod x.property
  have hx2' := factorization_factors x.property
  have hn0 : n ≠ 0 := by
    intro h; subst h
    have := hx2' q hqx
    have h0 : (0 : ℕ) ∈ x.val := by
      rw [hx] at hxp ⊢
      simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hxp
      rcases Nat.mul_eq_zero.mp hxp with h | h
      · rw [h]; exact Multiset.mem_cons_self _ _
      rcases Nat.mul_eq_zero.mp h with h | h
      · rw [h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      · rw [h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          (Multiset.mem_cons_self _ _))
    have := hx2' 0 h0; omega
  have hrj : r ^ j ∈ x.val := by
    rcases pair_eq' (hdv.symm.trans hd) with ⟨h12, ht⟩ | ⟨h12, ht⟩
    · exfalso
      rw [hx] at hqx
      rcases mem_three' hqx with e | e | e
      · exact hqr (prime_eq_of_dvd_pow hq hr (by rw [← h12, e]; exact dvd_mul_right _ _))
      · exact hqr (prime_eq_of_dvd_pow hq hr (by rw [← h12, e]; exact dvd_mul_left _ _))
      · apply hne
        apply Subtype.ext
        rw [hd]
        show _ = ({q, n / q} : Multiset ℕ)
        have hnq : n = r ^ j * q := by
          rw [e, ht]; exact (two_vals d hd).2.2.symm
        have hq' : n / q = r ^ j := by rw [hnq, Nat.mul_div_cancel _ hq.pos]
        rw [hq', e, ht]
        exact Multiset.cons_swap _ _ _
    · rw [hx, ← ht]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hqrj : q ≠ r ^ j := by
    intro e
    rcases Nat.eq_zero_or_pos j with hj | hj
    · rw [hj, pow_zero] at e; exact hq.one_lt.ne' e
    · exact hqr (prime_eq_of_dvd_pow hq hr ⟨1, by rw [mul_one, e]⟩)
  obtain ⟨w, hw⟩ := eq_three_of_mem hx3 hqx hrj hqrj
  rw [hw]
  congr 2
  rw [hw] at hxp
  simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hxp
  have hpos : 0 < q * r ^ j := Nat.mul_pos hq.pos (pow_pos hr.pos _)
  rw [← hxp, ← mul_assoc, Nat.mul_div_cancel_left _ hpos]

/-- **`ANS-255`, Lemma C2** in a generic form: with `n = p A (p m')`, the coatoms `c_p` and
`{p A, p m'}` have the two distinct common lower covers `{p, A, p m'}` and `{p, p A, m'}`
(provided `m' ≠ A`). -/
theorem two_common_generic {n p A m' : ℕ} (hp : p.Prime) (hA : 2 ≤ A) (hm' : 2 ≤ m')
    (hne : m' ≠ A) (hn : p * A * (p * m') = n) (hpn : p ∣ n) (h1 : 1 < n / p)
    (c : Factorization n) (hc : c.val = (p * A) ::ₘ (p * m') ::ₘ 0) :
    TwoCommon (singletonCoatom hp hpn h1) c := by
  have hp2 := hp.two_le
  have hnp : n / p = A * (p * m') := by
    rw [← hn, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hcp : (singletonCoatom hp hpn h1).val = p ::ₘ (n / p) ::ₘ 0 := rfl
  let x : Factorization n := ⟨p ::ₘ A ::ₘ (p * m') ::ₘ 0,
    mem_three hp2 hA (by nlinarith) hn⟩
  let x' : Factorization n := ⟨p ::ₘ (p * A) ::ₘ m' ::ₘ 0,
    mem_three hp2 (by nlinarith) hm' (by rw [← hn]; ring)⟩
  refine ⟨x, x', ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have e0 : p ::ₘ A ::ₘ (p * m') ::ₘ 0 = p ::ₘ (p * A) ::ₘ m' ::ₘ 0 := congrArg Subtype.val e
    have e' := (Multiset.cons_inj_right p).mp e0
    rcases pair_eq' e' with ⟨h, -⟩ | ⟨h, -⟩
    · nlinarith
    · exact hne h.symm
  · apply cov_of_merge
    refine ⟨A, p * m', p ::ₘ 0, ?_, ?_⟩
    · show p ::ₘ A ::ₘ (p * m') ::ₘ 0 = A ::ₘ (p * m') ::ₘ p ::ₘ 0
      rw [Multiset.cons_swap p A, Multiset.cons_swap p (p * m')]
    · rw [hcp, hnp]; exact Multiset.cons_swap _ _ _
  · apply cov_of_merge
    exact ⟨p, A, (p * m') ::ₘ 0, rfl, hc⟩
  · apply cov_of_merge
    refine ⟨p * A, m', p ::ₘ 0, ?_, ?_⟩
    · show p ::ₘ (p * A) ::ₘ m' ::ₘ 0 = (p * A) ::ₘ m' ::ₘ p ::ₘ 0
      rw [Multiset.cons_swap p (p * A), Multiset.cons_swap p m']
    · rw [hcp, hnp, show p * A * m' = A * (p * m') by ring]; exact Multiset.cons_swap _ _ _
  · apply cov_of_merge
    refine ⟨p, m', (p * A) ::ₘ 0, ?_, ?_⟩
    · show p ::ₘ (p * A) ::ₘ m' ::ₘ 0 = p ::ₘ m' ::ₘ (p * A) ::ₘ 0
      rw [Multiset.cons_swap (p * A) m']
    · rw [hc]; exact Multiset.cons_swap _ _ _

/-- The number of lower covers of an element (`ANS-255`'s `L`). -/
noncomputable def lowerCount {n : ℕ} (c : Factorization n) : ℕ :=
  Nat.card {x : Factorization n // Cov x c}

theorem lowerCount_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) (c : Factorization n) :
    lowerCount (ψ c) = lowerCount c := by
  unfold lowerCount
  refine Nat.card_congr (Equiv.subtypeEquiv ψ.symm.toEquiv (fun x => ?_))
  have := (cov_map_iff ψ (x := ψ.symm x) (y := c))
  simpa using this

/-- `x` has at most two upper covers. -/
def AtMostTwoUp {n : ℕ} (x : Factorization n) : Prop :=
  ∀ y1 y2 y3 : Factorization n, Cov x y1 → Cov x y2 → Cov x y3 → y1 = y2 ∨ y1 = y3 ∨ y2 = y3

theorem atMostTwoUp_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {x : Factorization n}
    (h : AtMostTwoUp x) : AtMostTwoUp (ψ x) := by
  intro y1 y2 y3 h1 h2 h3
  have k1 := cov_map ψ.symm h1
  have k2 := cov_map ψ.symm h2
  have k3 := cov_map ψ.symm h3
  simp only [OrderIso.symm_apply_apply] at k1 k2 k3
  rcases h _ _ _ k1 k2 k3 with e | e | e
  · left; exact ψ.symm.injective e
  · right; left; exact ψ.symm.injective e
  · right; right; exact ψ.symm.injective e

/-- A coatom with two distinct lower covers having at most two upper covers each. -/
def TwoThin {n : ℕ} (c : Factorization n) : Prop :=
  ∃ x x', x ≠ x' ∧ Cov x c ∧ Cov x' c ∧ AtMostTwoUp x ∧ AtMostTwoUp x'

theorem twoThin_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {c : Factorization n}
    (h : TwoThin c) : TwoThin (ψ c) := by
  obtain ⟨x, x', hne, h1, h2, h3, h4⟩ := h
  exact ⟨ψ x, ψ x', fun e => hne (ψ.injective e), cov_map ψ h1, cov_map ψ h2,
    atMostTwoUp_map ψ h3, atMostTwoUp_map ψ h4⟩

/-- An element `{a, a, b}` has at most two upper covers, `{a a, b}` and `{a b, a}`. -/
theorem atMostTwoUp_of_rep {n : ℕ} (x : Factorization n) {a b : ℕ}
    (hx : x.val = a ::ₘ a ::ₘ b ::ₘ 0) : AtMostTwoUp x := by
  have hx2 := factorization_factors x.property
  have hxp := factorization_prod x.property
  rw [hx] at hx2 hxp
  simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hxp
  have ha : 2 ≤ a := hx2 a (Multiset.mem_cons_self _ _)
  have hb : 2 ≤ b := hx2 b (by simp)
  have key : ∀ y : Factorization n, Cov x y →
      y.val = (a * a) ::ₘ b ::ₘ 0 ∨ y.val = (a * b) ::ₘ a ::ₘ 0 := by
    intro y hy
    obtain ⟨s1, s2, S, hx', hy'⟩ := merge_of_cov hy
    rw [hx] at hx'
    have hS : S.card = 1 := by
      have := congrArg Multiset.card hx'; simp at this; omega
    obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hS
    have hpr := congrArg Multiset.prod hx'
    simp only [Multiset.prod_cons, Multiset.prod_zero, Multiset.prod_singleton, mul_one] at hpr
    have ht : t ∈ a ::ₘ a ::ₘ b ::ₘ 0 := by rw [hx']; simp
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [hy']
    rcases mem_three' ht with e | e | e <;> rw [e] at hpr ⊢
    · right
      have : s1 * s2 = a * b := by
        apply Nat.eq_of_mul_eq_mul_right ha0
        rw [show s1 * s2 * a = s1 * (s2 * a) by ring, ← hpr]; ring
      rw [this]; rfl
    · right
      have : s1 * s2 = a * b := by
        apply Nat.eq_of_mul_eq_mul_right ha0
        rw [show s1 * s2 * a = s1 * (s2 * a) by ring, ← hpr]; ring
      rw [this]; rfl
    · left
      have : s1 * s2 = a * a := by
        apply Nat.eq_of_mul_eq_mul_right hb0
        rw [show s1 * s2 * b = s1 * (s2 * b) by ring, ← hpr]; ring
      rw [this]; rfl
  intro y1 y2 y3 h1 h2 h3
  have e : ∀ y z : Factorization n, y.val = z.val → y = z := fun y z h => Subtype.ext h
  rcases key y1 h1 with k1 | k1 <;> rcases key y2 h2 with k2 | k2 <;>
    rcases key y3 h3 with k3 | k3
  all_goals first
    | exact Or.inl (e _ _ (k1.trans k2.symm))
    | exact Or.inr (Or.inl (e _ _ (k1.trans k3.symm)))
    | exact Or.inr (Or.inr (e _ _ (k2.trans k3.symm)))

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The factorizations `{d, x / d}` of `x` into two factors, indexed by the smaller factor
`d` (`2 ≤ d`, `d * d ≤ x`). Their number is `ANS-255`'s `coat(x)`. -/
def coatSet (x : ℕ) : Finset ℕ := x.divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ x)

theorem mem_coatSet {x d : ℕ} : d ∈ coatSet x ↔ d ∣ x ∧ x ≠ 0 ∧ 2 ≤ d ∧ d * d ≤ x := by
  simp [coatSet, Nat.mem_divisors, and_assoc]

theorem tau_split {x : ℕ} (hx : x ≠ 0) :
    x.divisors.card = 2 * (x.divisors.filter (fun d => d * d < x)).card +
      (x.divisors.filter (fun d => d * d = x)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := x.divisors) (fun d => d * d < x)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := x.divisors.filter (fun d => ¬ d * d < x)) (fun d => d * d = x)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : x.divisors.filter (fun d => ¬ d * d < x ∧ d * d = x) =
      x.divisors.filter (fun d => d * d = x) :=
    Finset.filter_congr (fun d _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact lt_irrefl _, h⟩⟩)
  have e2 : x.divisors.filter (fun d => ¬ d * d < x ∧ ¬ d * d = x) =
      x.divisors.filter (fun d => x < d * d) :=
    Finset.filter_congr (fun d _ => ⟨fun h => lt_of_le_of_ne (not_lt.mp h.1) (Ne.symm h.2),
      fun h => ⟨not_lt.mpr h.le, ne_of_gt h⟩⟩)
  rw [e1, e2] at h2
  have e3 : (x.divisors.filter (fun d => d * d < x)).card =
      (x.divisors.filter (fun d => x < d * d)).card := by
    apply Finset.card_nbij' (fun d => x / d) (fun d => x / d)
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨had, -⟩, hlt⟩ := ha
      refine ⟨⟨Nat.div_dvd_of_dvd had, hx⟩, ?_⟩
      have hab := Nat.mul_div_cancel' had
      set b := x / a
      have hlt' : a < b := by
        by_contra h; push Not at h
        have : a * b ≤ a * a := Nat.mul_le_mul_left a h
        omega
      nlinarith
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hb ⊢
      obtain ⟨⟨hbd, -⟩, hlt⟩ := hb
      refine ⟨⟨Nat.div_dvd_of_dvd hbd, hx⟩, ?_⟩
      have hab := Nat.mul_div_cancel' hbd
      set a := x / b
      have hlt' : a < b := by
        by_contra h; push Not at h
        have : b * b ≤ b * a := Nat.mul_le_mul_left b h
        omega
      have hb0 : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at hab; omega
        · exact h
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0]; omega
      · have := Nat.mul_lt_mul_of_pos_right hlt' h0; omega
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha
      exact Nat.div_div_self ha.1.1 hx
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha
      exact Nat.div_div_self ha.1.1 hx
  omega

theorem sq_card_le_one (x : ℕ) : (x.divisors.filter (fun d => d * d = x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact Nat.mul_self_inj.mp (ha.2.trans hb.2.symm)

theorem coat_split {x : ℕ} (hx : 2 ≤ x) :
    (coatSet x).card + 1 = (x.divisors.filter (fun d => d * d < x)).card +
      (x.divisors.filter (fun d => d * d = x)).card := by
  have hx0 : x ≠ 0 := by omega
  have h1 := Finset.card_filter_add_card_filter_not
    (s := x.divisors.filter (fun d => d * d ≤ x)) (fun d => d * d < x)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have e1 : x.divisors.filter (fun d => d * d ≤ x ∧ d * d < x) =
      x.divisors.filter (fun d => d * d < x) :=
    Finset.filter_congr (fun d _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩)
  have e2 : x.divisors.filter (fun d => d * d ≤ x ∧ ¬ d * d < x) =
      x.divisors.filter (fun d => d * d = x) :=
    Finset.filter_congr (fun d _ => ⟨fun h => le_antisymm h.1 (not_lt.mp h.2),
      fun h => ⟨h.le, by rw [h]; exact lt_irrefl _⟩⟩)
  rw [e1, e2] at h1
  have h2 := Finset.card_filter_add_card_filter_not
    (s := x.divisors.filter (fun d => d * d ≤ x)) (fun d => 2 ≤ d)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e3 : x.divisors.filter (fun d => d * d ≤ x ∧ 2 ≤ d) = coatSet x :=
    Finset.filter_congr (fun d _ => and_comm)
  have e4 : (x.divisors.filter (fun d => d * d ≤ x ∧ ¬ 2 ≤ d)).card = 1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨1, ?_⟩
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, -⟩, -, h2⟩
      rcases Nat.lt_or_ge d 1 with h | h
      · have : d = 0 := by omega
        subst this; simp at hd; omega
      · omega
    · rintro rfl
      exact ⟨⟨one_dvd _, hx0⟩, by omega, by omega⟩
  rw [e3, e4] at h2
  omega

/-- `coat(x) = ⌊(τ(x) - 1) / 2⌋` (`ANS-255`, Lemma L0). -/
theorem coat_formula {x : ℕ} (hx : 2 ≤ x) : (coatSet x).card = (x.divisors.card - 1) / 2 := by
  have h1 := tau_split (show x ≠ 0 by omega)
  have h2 := coat_split hx
  have h3 := sq_card_le_one x
  omega

/-- A square has an odd number of divisors. -/
theorem tau_sq_odd {y : ℕ} (hy : y ≠ 0) : (y * y).divisors.card % 2 = 1 := by
  have hx : y * y ≠ 0 := mul_ne_zero hy hy
  have h1 := tau_split hx
  have h3 := sq_card_le_one (y * y)
  have h4 : 1 ≤ ((y * y).divisors.filter (fun d => d * d = y * y)).card := by
    apply Finset.card_pos.mpr
    exact ⟨y, by simp [Nat.mem_divisors, hy]⟩
  omega

theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]; simp

theorem rot3 (u v w : ℕ) : u ::ₘ v ::ₘ w ::ₘ 0 = w ::ₘ u ::ₘ v ::ₘ 0 := by
  rw [Multiset.cons_swap v w, Multiset.cons_swap u w]

theorem eq_of_coat_pair {a d d' : ℕ} (hd : d ∈ coatSet a) (hd' : d' ∈ coatSet a)
    (h : d ::ₘ (a / d) ::ₘ 0 = d' ::ₘ (a / d') ::ₘ 0) : d = d' := by
  rw [mem_coatSet] at hd hd'
  rcases pair_eq' h with ⟨e, -⟩ | ⟨e1, e2⟩
  · exact e
  · have l1 : d ≤ a / d := (Nat.le_div_iff_mul_le (by omega)).mpr hd.2.2.2
    have l2 : d' ≤ a / d' := (Nat.le_div_iff_mul_le (by omega)).mpr hd'.2.2.2
    omega

/-- **`ANS-255`, Lemma L0**: the lower covers of `{a, b}` (`a ≠ b`) are `{d, a/d, b}` and
`{a, d, b/d}`, so their number is `coat(a) + coat(b)`. -/
theorem lowerCount_pair {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (hab : a ≠ b) :
    lowerCount c = (coatSet a).card + (coatSet b).card := by
  obtain ⟨ha2, hb2, hprod⟩ := two_vals c hc
  have big : ∀ {u d : ℕ}, d ∈ coatSet u → 2 ≤ d ∧ 2 ≤ u / d ∧ d * (u / d) = u := by
    intro u d hd
    rw [mem_coatSet] at hd
    obtain ⟨hdu, hu0, hd2, hdd⟩ := hd
    have l1 : d ≤ u / d := (Nat.le_div_iff_mul_le (by omega)).mpr hdd
    exact ⟨hd2, by omega, Nat.mul_div_cancel' hdu⟩
  let F : {d // d ∈ coatSet a} ⊕ {d // d ∈ coatSet b} → {x : Factorization n // Cov x c} :=
    Sum.elim
      (fun d => ⟨⟨d.1 ::ₘ (a / d.1) ::ₘ b ::ₘ 0, mem_three (big d.2).1 (big d.2).2.1 hb2
          (by rw [(big d.2).2.2, hprod])⟩,
        cov_of_merge ⟨d.1, a / d.1, b ::ₘ 0, rfl, by rw [hc, (big d.2).2.2]⟩⟩)
      (fun d => ⟨⟨d.1 ::ₘ (b / d.1) ::ₘ a ::ₘ 0, mem_three (big d.2).1 (big d.2).2.1 ha2
          (by rw [(big d.2).2.2, mul_comm, hprod])⟩,
        cov_of_merge ⟨d.1, b / d.1, a ::ₘ 0, rfl, by
          rw [hc, (big d.2).2.2]; exact Multiset.cons_swap _ _ _⟩⟩)
  have Fval : ∀ s, (F s).1.val = Sum.elim (fun d : {d // d ∈ coatSet a} =>
      d.1 ::ₘ (a / d.1) ::ₘ b ::ₘ 0) (fun d : {d // d ∈ coatSet b} =>
      d.1 ::ₘ (b / d.1) ::ₘ a ::ₘ 0) s := by
    intro s; cases s <;> rfl
  have mixed : ∀ (d : {d // d ∈ coatSet a}) (d' : {d // d ∈ coatSet b}),
      d.1 ::ₘ (a / d.1) ::ₘ b ::ₘ 0 ≠ d'.1 ::ₘ (b / d'.1) ::ₘ a ::ₘ 0 := by
    intro d d' h
    have hbm : b ∈ d'.1 ::ₘ (b / d'.1) ::ₘ a ::ₘ 0 := by rw [← h]; simp
    have hd' := d'.2
    rw [mem_coatSet] at hd'
    obtain ⟨-, -, hd2, hdd⟩ := hd'
    rcases mem_three' hbm with e | e | e
    · rw [← e] at hdd; nlinarith
    · have : b / d'.1 < b := Nat.div_lt_self (by omega) (by omega)
      omega
    · exact hab e.symm
  have hinj : Function.Injective F := by
    intro s s' h
    have hv := congrArg (fun z : {x : Factorization n // Cov x c} => z.1.val) h
    simp only [Fval] at hv
    rcases s with d | d <;> rcases s' with d' | d' <;> simp only [Sum.elim_inl, Sum.elim_inr] at hv
    · congr 1; apply Subtype.ext
      rw [rot3, rot3 d'.1] at hv
      exact eq_of_coat_pair d.2 d'.2 ((Multiset.cons_inj_right b).mp hv)
    · exact absurd hv (mixed d d')
    · exact absurd hv.symm (mixed d' d)
    · congr 1; apply Subtype.ext
      rw [rot3, rot3 d'.1] at hv
      exact eq_of_coat_pair d.2 d'.2 ((Multiset.cons_inj_right a).mp hv)
  have hsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    obtain ⟨s1, s2, t, hxv, hcv⟩ := card_of_cov_pair hx hc
    have hx2 := factorization_factors x.property
    rw [hxv] at hx2
    have hs1 : 2 ≤ s1 := hx2 s1 (by simp)
    have hs2 : 2 ≤ s2 := hx2 s2 (by simp)
    have key : ∀ u, s1 * s2 = u →
        ∃ d ∈ coatSet u, d ::ₘ (u / d) ::ₘ 0 = s1 ::ₘ s2 ::ₘ 0 := by
      intro u hu
      by_cases h : s1 * s1 ≤ u
      · refine ⟨s1, mem_coatSet.mpr ⟨⟨s2, hu.symm⟩, by nlinarith, hs1, h⟩, ?_⟩
        rw [← hu, Nat.mul_div_cancel_left _ (by omega)]
      · have hlt : s2 < s1 := by
          by_contra h'; push Not at h'
          exact h (hu ▸ Nat.mul_le_mul_left s1 h')
        refine ⟨s2, mem_coatSet.mpr ⟨⟨s1, by rw [← hu, mul_comm]⟩, by nlinarith, hs2,
          by rw [← hu]; exact Nat.mul_le_mul_right s2 hlt.le⟩, ?_⟩
        rw [← hu, Nat.mul_div_cancel _ (by omega)]
        exact Multiset.cons_swap _ _ _
    rcases pair_eq' (hcv.symm.trans hc) with ⟨h12, ht⟩ | ⟨h12, ht⟩
    · obtain ⟨d, hd, hdv⟩ := key a h12
      refine ⟨Sum.inl ⟨d, hd⟩, Subtype.ext (Subtype.ext ?_)⟩
      rw [Fval]
      simp only [Sum.elim_inl]
      rw [hxv, ht, rot3, rot3 s1, hdv]
    · obtain ⟨d, hd, hdv⟩ := key b h12
      refine ⟨Sum.inr ⟨d, hd⟩, Subtype.ext (Subtype.ext ?_)⟩
      rw [Fval]
      simp only [Sum.elim_inr]
      rw [hxv, ht, rot3, rot3 s1, hdv]
  unfold lowerCount
  rw [← Nat.card_eq_of_bijective F ⟨hinj, hsurj⟩, Nat.card_sum]
  simp

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- `n = p^e R` with `R = n / p^e` coprime to `p`, and `R ≥ 2` when another prime divides `n`. -/
theorem ordCompl_facts {n p r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hr : r.Prime) (hrn : r ∣ n)
    (hrp : r ≠ p) :
    p ^ n.factorization p * (n / p ^ n.factorization p) = n ∧
      Nat.Coprime p (n / p ^ n.factorization p) ∧ r ∣ n / p ^ n.factorization p ∧
      2 ≤ n / p ^ n.factorization p := by
  have h1 := Nat.ordProj_mul_ordCompl_eq_self n p
  have h2 := Nat.coprime_ordCompl hp hn
  have hcop : Nat.Coprime r (p ^ n.factorization p) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  have h3 : r ∣ n / p ^ n.factorization p := by
    rw [← h1] at hrn; exact hcop.dvd_of_dvd_mul_left hrn
  have hR0 : n / p ^ n.factorization p ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact hn h1.symm
  exact ⟨h1, h2, h3, le_trans hr.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hR0) h3)⟩

theorem div_pow_eq {n p k : ℕ} (hp : p.Prime) (hk : k ≤ n.factorization p) :
    n / p ^ k = p ^ (n.factorization p - k) * (n / p ^ n.factorization p) := by
  have h1 := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpk : 0 < p ^ k := pow_pos hp.pos _
  set e := n.factorization p
  set R := n / p ^ e
  rw [show n = p ^ k * (p ^ (e - k) * R) by
    rw [← mul_assoc, ← pow_add, show k + (e - k) = e by omega, h1]]
  exact Nat.mul_div_cancel_left _ hpk

theorem tau_div_pow {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hk : k ≤ n.factorization p) :
    (n / p ^ k).divisors.card =
      (n.factorization p - k + 1) * (n / p ^ n.factorization p).divisors.card := by
  rw [div_pow_eq hp hk, Nat.Coprime.card_divisors_mul
    (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn)), tau_prime_pow hp]

/-- **`ANS-255`, Lemma L1 (formula)**: `L(c_{p,k}) = ⌊k/2⌋ + ⌊((e-k+1) T - 1)/2⌋`. -/
theorem lowerCount_pk {n p r k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hr : r.Prime) (hrn : r ∣ n)
    (hrp : r ≠ p) (hk : 1 ≤ k) (hke : k ≤ n.factorization p) (c : Factorization n)
    (hc : c.val = p ^ k ::ₘ (n / p ^ k) ::ₘ 0) :
    lowerCount c = k / 2 + ((n.factorization p - k + 1) *
      (n / p ^ n.factorization p).divisors.card - 1) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := ordCompl_facts hn hp hr hrn hrp
  have hne : p ^ k ≠ n / p ^ k := by
    intro e
    rw [div_pow_eq hp hke] at e
    have hR : n / p ^ n.factorization p ∣ p ^ k := e ▸ dvd_mul_left _ _
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k (Nat.coprime_comm.mp h2)) hR
    omega
  obtain ⟨ha2, hb2, -⟩ := two_vals c hc
  rw [lowerCount_pair c hc hne, coat_formula ha2, coat_formula hb2, tau_prime_pow hp,
    tau_div_pow hn hp hke]
  simp

/-- **`ANS-255`, Lemma L1 (inequality)**, as arithmetic. -/
theorem L_ineq {e k T : ℕ} (hk : 2 ≤ k) (hke : k + 1 ≤ e) (hT : 2 ≤ T) :
    k / 2 + ((e - k + 1) * T - 1) / 2 ≤ (e * T - 1) / 2 ∧
    (k / 2 + ((e - k + 1) * T - 1) / 2 = (e * T - 1) / 2 →
      k = 2 ∧ (T = 2 ∨ (T = 3 ∧ e % 2 = 0))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = m + 3 + f := ⟨e - (m + 3), by omega⟩
  have he : m + 3 + f - (m + 2) + 1 = f + 2 := by omega
  rw [he]
  have hsplit : (m + 3 + f) * T = (f + 2) * T + (m + 1) * T := by ring
  rw [hsplit]
  rcases (show T = 2 ∨ T = 3 ∨ 4 ≤ T by omega) with rfl | rfl | hT4
  · constructor
    · omega
    · intro h; omega
  · constructor
    · omega
    · intro h; omega
  · have hD : 4 * (m + 1) ≤ (m + 1) * T := by nlinarith
    have hA : 2 ≤ (f + 2) * T := by nlinarith
    generalize (m + 1) * T = D at hD ⊢
    generalize (f + 2) * T = A at hA ⊢
    constructor
    · omega
    · intro h; omega

/-- A number with exactly two divisors is prime. -/
theorem prime_of_tau_two {R : ℕ} (h : R.divisors.card = 2) : R.Prime := by
  have hR0 : R ≠ 0 := by rintro rfl; simp at h
  have hR1 : R ≠ 1 := by rintro rfl; simp at h
  have hsub : ({1, R} : Finset ℕ) ⊆ R.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [Nat.mem_divisors, hR0]
  have hc : ({1, R} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hR1)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h, hc])
  refine Nat.prime_def.mpr ⟨by omega, fun m hm => ?_⟩
  have : m ∈ R.divisors := Nat.mem_divisors.mpr ⟨hm, hR0⟩
  rw [← heq] at this
  simpa using this

theorem two_le_tau {R : ℕ} (hR : 2 ≤ R) : 2 ≤ R.divisors.card := by
  have hsub : ({1, R} : Finset ℕ) ⊆ R.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [Nat.mem_divisors] <;> omega
  have hc : ({1, R} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  exact hc ▸ Finset.card_le_card hsub

/-- **`c_{p,2}` has two thin lower covers** when `p^4 ∣ n` and `n / p^4` has a prime other
than `p`: `{p, p, n/p^2}` and `{p^2, p^2, n/p^4}`, each with at most two upper covers.
(This replaces `ANS-255`'s count `D2` for the shapes `(5,1)`, `(4,2)`, and covers every
`n = p^e r`, `p^e r^2` with `e ≥ 4`.) -/
theorem twoThin_p2 {n p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) (h4 : p ^ 4 ∣ n)
    (hrw : r ∣ n / p ^ 4) (hn : n ≠ 0) (c : Factorization n)
    (hc : c.val = p ^ 2 ::ₘ (n / p ^ 2) ::ₘ 0) : TwoThin c := by
  set w := n / p ^ 4 with hw
  have hp2 := hp.two_le
  have hnw : p ^ 4 * w = n := Nat.mul_div_cancel' h4
  have hw0 : w ≠ 0 := by intro h; rw [h, mul_zero] at hnw; exact hn hnw.symm
  have hw2 : 2 ≤ w := le_trans hr.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hrw)
  have hn2 : n / p ^ 2 = p ^ 2 * w := by
    rw [← hnw, show p ^ 4 = p ^ 2 * p ^ 2 by ring, mul_assoc,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
  have hpp : 2 ≤ p ^ 2 := by nlinarith
  let x1 : Factorization n := ⟨p ::ₘ p ::ₘ (n / p ^ 2) ::ₘ 0,
    mem_three hp2 hp2 (by rw [hn2]; nlinarith) (by rw [hn2, ← hnw]; ring)⟩
  let x2 : Factorization n := ⟨p ^ 2 ::ₘ p ^ 2 ::ₘ w ::ₘ 0,
    mem_three hpp hpp hw2 (by rw [← hnw]; ring)⟩
  refine ⟨x1, x2, ?_, ?_, ?_, atMostTwoUp_of_rep x1 rfl, atMostTwoUp_of_rep x2 rfl⟩
  · intro e
    have hm : p ∈ p ^ 2 ::ₘ p ^ 2 ::ₘ w ::ₘ 0 := by
      have : p ∈ x1.val := by
        show p ∈ p ::ₘ p ::ₘ (n / p ^ 2) ::ₘ 0; exact Multiset.mem_cons_self _ _
      rw [e] at this; exact this
    rcases mem_three' hm with h | h | h
    · nlinarith
    · nlinarith
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (h ▸ hrw))
  · apply cov_of_merge
    exact ⟨p, p, (n / p ^ 2) ::ₘ 0, rfl, by rw [hc, sq]⟩
  · apply cov_of_merge
    refine ⟨p ^ 2, w, p ^ 2 ::ₘ 0, ?_, ?_⟩
    · show p ^ 2 ::ₘ p ^ 2 ::ₘ w ::ₘ 0 = p ^ 2 ::ₘ w ::ₘ p ^ 2 ::ₘ 0
      rw [Multiset.cons_swap (p ^ 2) w]
    · rw [hc, hn2]; exact Multiset.cons_swap _ _ _

/-- A lower cover of `c_q` with at most two upper covers is `{q, q, n/q^2}`, unless `n / q`
is a square. -/
theorem thin_lower_singleton {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (x : Factorization n) (hx : Cov x (singletonCoatom hq hqn h1)) (hT : AtMostTwoUp x) :
    x.val = q ::ₘ q ::ₘ (n / q / q) ::ₘ 0 ∨ ∃ y, n / q = y * y := by
  have hqx : q ∈ x.val := (le_singletonCoatom_iff hq hqn h1 x).mp hx.1
  have hx3 : x.val.card = 3 := by
    have := hx.2; rw [← this]; rfl
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hqx
  have hS2 : S.card = 2 := by rw [hS] at hx3; simp at hx3; omega
  obtain ⟨y, z, hyz⟩ := Multiset.card_eq_two.mp hS2
  have hxv : x.val = q ::ₘ y ::ₘ z ::ₘ 0 := by rw [hS, hyz]; rfl
  have hx2 := factorization_factors x.property
  have hxp := factorization_prod x.property
  rw [hxv] at hx2 hxp
  simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hxp
  have hy2 : 2 ≤ y := hx2 y (by simp)
  have hz2 : 2 ≤ z := hx2 z (by simp)
  have hq2 := hq.two_le
  have hnq : n / q = y * z := by rw [← hxp, Nat.mul_div_cancel_left _ hq.pos]
  by_cases hyz' : y = z
  · exact Or.inr ⟨y, by rw [hnq, hyz']⟩
  by_cases hyq : y = q
  · left
    rw [hxv, hyq, hnq, hyq, Nat.mul_div_cancel_left _ hq.pos]
  by_cases hzq : z = q
  · left
    rw [hxv, hzq, hnq, hzq, Nat.mul_div_cancel _ hq.pos, Multiset.cons_swap y q]
  exfalso
  let Y1 : Factorization n := pairF (q * y) z (by nlinarith) hz2 (by rw [← hxp]; ring)
  let Y2 : Factorization n := pairF (q * z) y (by nlinarith) hy2 (by rw [← hxp]; ring)
  let Y3 : Factorization n := pairF (y * z) q (by nlinarith) hq2 (by rw [← hxp]; ring)
  have c1 : Cov x Y1 := cov_of_merge ⟨q, y, z ::ₘ 0, hxv, rfl⟩
  have c2 : Cov x Y2 := cov_of_merge ⟨q, z, y ::ₘ 0, by rw [hxv, Multiset.cons_swap y z], rfl⟩
  have c3 : Cov x Y3 := cov_of_merge ⟨y, z, q ::ₘ 0, by rw [hxv, rot3 y z q], rfl⟩
  rcases hT Y1 Y2 Y3 c1 c2 c3 with e | e | e
  · have e' : (q * y) ::ₘ z ::ₘ 0 = (q * z) ::ₘ y ::ₘ 0 := congrArg Subtype.val e
    rcases pair_eq' e' with ⟨h, -⟩ | ⟨h, -⟩
    · exact hyz' (Nat.eq_of_mul_eq_mul_left hq.pos h)
    · nlinarith
  · have e' : (q * y) ::ₘ z ::ₘ 0 = (y * z) ::ₘ q ::ₘ 0 := congrArg Subtype.val e
    rcases pair_eq' e' with ⟨-, h⟩ | ⟨h, -⟩
    · exact hzq h
    · nlinarith
  · have e' : (q * z) ::ₘ y ::ₘ 0 = (y * z) ::ₘ q ::ₘ 0 := congrArg Subtype.val e
    rcases pair_eq' e' with ⟨-, h⟩ | ⟨h, -⟩
    · exact hyq h
    · nlinarith

theorem not_twoThin_singleton {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (hsq : ¬ ∃ y, n / q = y * y) : ¬ TwoThin (singletonCoatom hq hqn h1) := by
  rintro ⟨x, x', hne, h1x, h2x, t1, t2⟩
  rcases thin_lower_singleton hq hqn h1 x h1x t1 with e1 | e1
  · rcases thin_lower_singleton hq hqn h1 x' h2x t2 with e2 | e2
    · exact hne (Subtype.ext (e1.trans e2.symm))
    · exact hsq e2
  · exact hsq e1

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

theorem one_lt_div_prime {n p r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime)
    (hrn : r ∣ n) (hrp : r ≠ p) : 1 < n / p := by
  have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr hrp
  have h1 : r ∣ n / p := by
    rw [← Nat.mul_div_cancel' hpn] at hrn; exact hcop.dvd_of_dvd_mul_left hrn
  have h0 : n / p ≠ 0 := by
    intro h; have := Nat.mul_div_cancel' hpn; rw [h, mul_zero] at this; exact hn this.symm
  exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h1)

/-- **(C) for every `n` with two distinct primes, except `n = p^3 r`** (`ANS-255`,
Theorem C-local, extended). Let `ψ c_q = c_{p,k}` with `k ≥ 2`. By `C2`, `c_p` and `c_{p,k}`
have two common lower covers, so `d = ψ⁻¹ c_p` (universal) and `c_q` do too; by `C1`,
`d = c_{q,j}` with `j ≥ 2`. Then `L(c_p) = L(d) ≤ L(c_q) = L(c_{p,k}) ≤ L(c_p)` (`L1`), so both
inequalities are equalities: `k = j = 2` and `τ(R_p), τ(R_q) ∈ {2, 3}` (`3` only with even
exponent). Equality is where `ANS-255` stops (its excluded families); here it is closed by a
new invariant: `c_{p,2}` has two lower covers with at most two upper covers each
(`twoThin_p2`, needs `e_p ≥ 4`, which fails only for `n = p^3 r`), while `c_q` has at most one
when `n / q` is not a square (`not_twoThin_singleton`), and `τ(n / q) = e_q τ(R_q)` is even. -/
theorem scp_general {n : ℕ} (hn : n ≠ 0)
    (htwo : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (h31 : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r) :
    SingletonCoatomsPreserved n := by
  intro ψ q hq hqn h1
  obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htwo
  have other : ∀ p, ∃ r, r.Prime ∧ r ∣ n ∧ r ≠ p := fun p => by
    by_cases h : a0 = p
    · exact ⟨b0, hb0, hb0n, fun e => hab0 (h.trans e.symm)⟩
    · exact ⟨a0, ha0, ha0n, h⟩
  set c' := ψ (singletonCoatom hq hqn h1) with hc'def
  have hU' : UniversalCoatom c' := universal_map ψ (singletonCoatom_universal hq hqn h1)
  obtain ⟨p, k, hp, hk1, hpk, hc', hk⟩ := universal_form c' hU'
  by_cases hk1' : k = 1
  · subst hk1'
    refine ⟨p, hp, by simpa using hpk, ?_⟩
    rw [hc', pow_one]; rfl
  exfalso
  have hpm : p ∣ n / p ^ k := hk.resolve_left hk1'
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r, hr, hrn, hrp⟩ := other p
  have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by omega)) hpk
  have h1p : 1 < n / p := one_lt_div_prime hn hp hpn hr hrn hrp
  have hnk : p ^ k * (n / p ^ k) = n := Nat.mul_div_cancel' hpk
  have hcop_r : ∀ i, Nat.Coprime r (p ^ i) :=
    fun i => Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  -- `C2`: `c_p` and `c' = c_{p,k}` have two common lower covers
  have hTC : TwoCommon (singletonCoatom hp hpn h1p) c' := by
    have hm : p * (n / p ^ k / p) = n / p ^ k := Nat.mul_div_cancel' hpm
    have hA : p * p ^ (k - 1) = p ^ k := by
      rw [← pow_succ']; congr 1; omega
    have hn' : p ^ (k + 1) * (n / p ^ k / p) = n := by
      rw [pow_succ, mul_assoc, hm, hnk]
    have hrm : r ∣ n / p ^ k / p := by
      have := hrn; rw [← hn'] at this; exact (hcop_r _).dvd_of_dvd_mul_left this
    have hm0 : n / p ^ k / p ≠ 0 := by
      intro h; rw [h, mul_zero] at hn'; exact hn hn'.symm
    apply two_common_generic hp (A := p ^ (k - 1)) (m' := n / p ^ k / p)
    · exact le_trans hp.two_le (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega))
    · exact le_trans hr.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hrm)
    · intro e
      rw [e] at hrm
      exact hrp (prime_eq_of_dvd_pow hr hp hrm)
    · rw [hA, hm, hnk]
    · rw [hc', hA, hm]
  set d := ψ.symm (singletonCoatom hp hpn h1p) with hd_def
  have hψd : ψ d = singletonCoatom hp hpn h1p := by simp [hd_def]
  have hψc : ψ.symm c' = singletonCoatom hq hqn h1 := by simp [hc'def]
  have hTC' : TwoCommon d (singletonCoatom hq hqn h1) := by
    have := twoCommon_map ψ.symm hTC
    rwa [hψc] at this
  have hUd : UniversalCoatom d := universal_map ψ.symm (singletonCoatom_universal hp hpn h1p)
  obtain ⟨r', j, hr', hj1, hrj, hd, hj⟩ := universal_form d hUd
  have hdne : d ≠ singletonCoatom hq hqn h1 := by
    intro e
    have hcc : c' = singletonCoatom hp hpn h1p := by rw [hc'def, ← e, hψd]
    have hv : p ^ k ::ₘ (n / p ^ k) ::ₘ 0 = p ::ₘ (n / p) ::ₘ 0 := by
      rw [← hc', hcc]; rfl
    rcases pair_eq' hv with ⟨h, -⟩ | ⟨-, h'⟩
    · have : p ^ k = p ^ 1 := by rw [h, pow_one]
      exact hk1' (Nat.pow_right_injective hp.two_le this)
    · have : r ∣ n / p ^ k := by
        have := hrn; rw [← hnk] at this; exact (hcop_r k).dvd_of_dvd_mul_left this
      rw [h'] at this
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp this)
  by_cases hr'q : r' = q
  · subst hr'q
    have hj1' : j ≠ 1 := by
      rintro rfl
      apply hdne
      apply Subtype.ext
      rw [hd, pow_one]; rfl
    have hqm : r' ∣ n / r' ^ j := hj.resolve_left hj1'
    have hj2 : 2 ≤ j := by omega
    obtain ⟨s, hs, hsn, hsq⟩ := other r'
    -- exponents
    have hep : k + 1 ≤ n.factorization p := by
      have : p ^ (k + 1) ∣ n := by
        rw [pow_succ, ← hnk]; exact Nat.mul_dvd_mul_left _ hpm
      exact (hp.pow_dvd_iff_le_factorization hn).mp this
    have heq : j + 1 ≤ n.factorization r' := by
      have : r' ^ (j + 1) ∣ n := by
        rw [pow_succ, ← Nat.mul_div_cancel' hrj]; exact Nat.mul_dvd_mul_left _ hqm
      exact (hq.pow_dvd_iff_le_factorization hn).mp this
    obtain ⟨-, -, hrR, hR2⟩ := ordCompl_facts hn hp hr hrn hrp
    obtain ⟨-, -, hsR, hS2⟩ := ordCompl_facts hn hq hs hsn hsq
    have hTp := two_le_tau hR2
    have hTq := two_le_tau hS2
    -- the four lower-cover counts
    have Lc' := lowerCount_pk hn hp hr hrn hrp hk1 (by omega) c' hc'
    have Lcp := lowerCount_pk hn hp hr hrn hrp le_rfl (by omega) (singletonCoatom hp hpn h1p)
      (by rw [pow_one]; rfl)
    have Ld := lowerCount_pk hn hq hs hsn hsq hj1 (by omega) d hd
    have Lcq := lowerCount_pk hn hq hs hsn hsq le_rfl (by omega) (singletonCoatom hq hqn h1)
      (by rw [pow_one]; rfl)
    have m1 := lowerCount_map ψ d
    have m2 := lowerCount_map ψ (singletonCoatom hq hqn h1)
    rw [hψd] at m1
    rw [← hc'def] at m2
    have ip := L_ineq hk2 hep hTp
    have iq := L_ineq hj2 heq hTq
    have e1 : n.factorization p - 1 + 1 = n.factorization p := by omega
    have e2 : n.factorization r' - 1 + 1 = n.factorization r' := by omega
    rw [e1] at Lcp
    rw [e2] at Lcq
    simp only [Nat.reduceDiv, zero_add] at Lcp Lcq
    have eqp := ip.2 (by omega)
    have eqq := iq.2 (by omega)
    obtain ⟨rfl, hTp'⟩ := eqp
    obtain ⟨-, hTq'⟩ := eqq
    -- `e_p ≥ 4`
    have he4 : 4 ≤ n.factorization p := by
      by_contra hlt
      have he3 : n.factorization p = 3 := by omega
      have hT2 : (n / p ^ n.factorization p).divisors.card = 2 := by omega
      have hRp := prime_of_tau_two hT2
      have hRne : n / p ^ n.factorization p ≠ p := by
        intro e
        have h2 := Nat.coprime_ordCompl hp hn
        rw [e] at h2
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h2 dvd_rfl)
      apply h31 p _ hp hRp (Ne.symm hRne)
      have := Nat.ordProj_mul_ordCompl_eq_self n p
      rw [he3] at this ⊢
      exact this.symm
    have hthin : TwoThin c' := by
      apply twoThin_p2 hp hr hrp ((hp.pow_dvd_iff_le_factorization hn).mpr he4) _ hn c' hc'
      rw [div_pow_eq hp he4]; exact dvd_mul_of_dvd_right hrR _
    have hthin' : TwoThin (singletonCoatom hq hqn h1) := by
      have := twoThin_map ψ.symm hthin; rwa [hψc] at this
    apply not_twoThin_singleton hq hqn h1 _ hthin'
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; omega
    have hodd := tau_sq_odd hy0
    rw [← hy] at hodd
    have ht := tau_div_pow hn hq (k := 1) (by omega)
    rw [pow_one, e2] at ht
    rw [ht] at hodd
    rcases hTq' with h | ⟨h, he⟩
    · rw [h] at hodd; omega
    · rw [h] at hodd
      have : n.factorization r' * 3 % 2 = 0 := by omega
      omega
  · obtain ⟨x, x', hne, hx1, hx2, hx1', hx2'⟩ := hTC'
    have e1 := common_lower_eq hq hr' (Ne.symm hr'q) hqn h1 d hd hdne hx2 hx1
    have e2 := common_lower_eq hq hr' (Ne.symm hr'q) hqn h1 d hd hdne hx2' hx1'
    exact hne (Subtype.ext (e1.trans e2.symm))

theorem length_pfl_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## Isomorphisms between different `n` and `m` (towards the shape theorem 1.2)

The local invariants above are order-theoretic, so they transfer along any order isomorphism
`Factorization n ≃o Factorization m`; the proof of `scp_general` then shows that such an
isomorphism maps singleton coatoms to singleton coatoms (`scp_iso`). -/

theorem one_le_card_of_two_le {n : ℕ} (hn : 2 ≤ n) (w : Factorization n) : 1 ≤ w.val.card := by
  by_contra h0
  have h0' : w.val = 0 := Multiset.card_eq_zero.mp (by omega)
  have := factorization_prod w.property
  rw [h0', Multiset.prod_zero] at this
  omega

theorem iso_card {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    (x : Factorization n) : (e x).val.card = x.val.card := by
  have h := Order.coheight_orderIso e x
  rw [coheight_eq_card_sub_one _ (e x) rfl, coheight_eq_card_sub_one _ x rfl] at h
  have h' : (e x).val.card - 1 = x.val.card - 1 := by exact_mod_cast h
  have := one_le_card_of_two_le hn x
  have := one_le_card_of_two_le hm (e x)
  omega

theorem cov_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    {x y : Factorization n} (h : Cov x y) : Cov (e x) (e y) :=
  ⟨e.monotone h.1, by rw [iso_card hn hm, iso_card hn hm]; exact h.2⟩

theorem cov_iso_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    {x y : Factorization n} : Cov (e x) (e y) ↔ Cov x y := by
  refine ⟨fun h => ?_, cov_iso hn hm e⟩
  have := cov_iso hm hn e.symm h
  simpa using this

theorem universal_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    {c : Factorization n} (h : UniversalCoatom c) : UniversalCoatom (e c) := by
  refine ⟨by rw [iso_card hn hm]; exact h.1, fun c' hc' => ?_⟩
  rcases h.2 (e.symm c') (by rw [iso_card hm hn]; exact hc') with h' | ⟨x, h1, h2⟩
  · left
    rw [← h', OrderIso.apply_symm_apply]
  · right
    refine ⟨e x, cov_iso hn hm e h1, ?_⟩
    have := cov_iso hn hm e h2
    rwa [OrderIso.apply_symm_apply] at this

theorem twoCommon_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) {c c' : Factorization n} (h : TwoCommon c c') :
    TwoCommon (e c) (e c') := by
  obtain ⟨x, x', hne, h1, h2, h3, h4⟩ := h
  exact ⟨e x, e x', fun h => hne (e.injective h), cov_iso hn hm e h1, cov_iso hn hm e h2,
    cov_iso hn hm e h3, cov_iso hn hm e h4⟩

theorem lowerCount_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) (c : Factorization n) :
    lowerCount (e c) = lowerCount c := by
  unfold lowerCount
  refine Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv (fun x => ?_))
  have := cov_iso_iff hn hm e (x := e.symm x) (y := c)
  simpa using this

theorem atMostTwoUp_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) {x : Factorization n} (h : AtMostTwoUp x) :
    AtMostTwoUp (e x) := by
  intro y1 y2 y3 h1 h2 h3
  have k1 := cov_iso hm hn e.symm h1
  have k2 := cov_iso hm hn e.symm h2
  have k3 := cov_iso hm hn e.symm h3
  simp only [OrderIso.symm_apply_apply] at k1 k2 k3
  rcases h _ _ _ k1 k2 k3 with h | h | h
  · left; exact e.symm.injective h
  · right; left; exact e.symm.injective h
  · right; right; exact e.symm.injective h

theorem twoThin_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    {c : Factorization n} (h : TwoThin c) : TwoThin (e c) := by
  obtain ⟨x, x', hne, h1, h2, h3, h4⟩ := h
  exact ⟨e x, e x', fun h => hne (e.injective h), cov_iso hn hm e h1, cov_iso hn hm e h2,
    atMostTwoUp_iso hn hm e h3, atMostTwoUp_iso hn hm e h4⟩

/-- **(C) for isomorphisms**: if `n` and `m` both have two distinct primes and `m` is not of the
form `p^3 r`, every order isomorphism `Factorization n ≃o Factorization m` maps singleton
coatoms to singleton coatoms. Same proof as `scp_general`. -/
theorem scp_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htwo : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (htwo' : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m)
    (h31 : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r)
    (ψ : Factorization n ≃o Factorization m) (q : ℕ) (hq : q.Prime) (hqn : q ∣ n)
    (h1 : 1 < n / q) :
    ∃ q', q'.Prime ∧ q' ∣ m ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', m / q'} := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htwo
  obtain ⟨a1, b1, ha1, hb1, hab1, ha1m, hb1m⟩ := htwo'
  have other : ∀ p, ∃ r, r.Prime ∧ r ∣ n ∧ r ≠ p := fun p => by
    by_cases h : a0 = p
    · exact ⟨b0, hb0, hb0n, fun e => hab0 (h.trans e.symm)⟩
    · exact ⟨a0, ha0, ha0n, h⟩
  have other' : ∀ p, ∃ r, r.Prime ∧ r ∣ m ∧ r ≠ p := fun p => by
    by_cases h : a1 = p
    · exact ⟨b1, hb1, hb1m, fun e => hab1 (h.trans e.symm)⟩
    · exact ⟨a1, ha1, ha1m, h⟩
  set c' := ψ (singletonCoatom hq hqn h1) with hc'def
  have hU' : UniversalCoatom c' := universal_iso hn hm ψ (singletonCoatom_universal hq hqn h1)
  obtain ⟨p, k, hp, hk1, hpk, hc', hk⟩ := universal_form c' hU'
  by_cases hk1' : k = 1
  · subst hk1'
    refine ⟨p, hp, by simpa using hpk, ?_⟩
    rw [hc', pow_one]; rfl
  exfalso
  have hpm : p ∣ m / p ^ k := hk.resolve_left hk1'
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r, hr, hrn, hrp⟩ := other' p
  have hpn : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hpk
  have h1p : 1 < m / p := one_lt_div_prime hm0 hp hpn hr hrn hrp
  have hnk : p ^ k * (m / p ^ k) = m := Nat.mul_div_cancel' hpk
  have hcop_r : ∀ i, Nat.Coprime r (p ^ i) :=
    fun i => Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  have hTC : TwoCommon (singletonCoatom hp hpn h1p) c' := by
    have hm : p * (m / p ^ k / p) = m / p ^ k := Nat.mul_div_cancel' hpm
    have hA : p * p ^ (k - 1) = p ^ k := by
      rw [← pow_succ']; congr 1; omega
    have hn' : p ^ (k + 1) * (m / p ^ k / p) = m := by
      rw [pow_succ, mul_assoc, hm, hnk]
    have hrm : r ∣ m / p ^ k / p := by
      have := hrn; rw [← hn'] at this; exact (hcop_r _).dvd_of_dvd_mul_left this
    have hm0' : m / p ^ k / p ≠ 0 := by
      intro h; rw [h, mul_zero] at hn'; exact hm0 hn'.symm
    apply two_common_generic hp (A := p ^ (k - 1)) (m' := m / p ^ k / p)
    · exact le_trans hp.two_le (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega))
    · exact le_trans hr.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0') hrm)
    · intro e
      rw [e] at hrm
      exact hrp (prime_eq_of_dvd_pow hr hp hrm)
    · rw [hA, hm, hnk]
    · rw [hc', hA, hm]
  set d := ψ.symm (singletonCoatom hp hpn h1p) with hd_def
  have hψd : ψ d = singletonCoatom hp hpn h1p := by simp [hd_def]
  have hψc : ψ.symm c' = singletonCoatom hq hqn h1 := by simp [hc'def]
  have hTC' : TwoCommon d (singletonCoatom hq hqn h1) := by
    have := twoCommon_iso hm hn ψ.symm hTC
    rwa [hψc] at this
  have hUd : UniversalCoatom d :=
    universal_iso hm hn ψ.symm (singletonCoatom_universal hp hpn h1p)
  obtain ⟨r', j, hr', hj1, hrj, hd, hj⟩ := universal_form d hUd
  have hdne : d ≠ singletonCoatom hq hqn h1 := by
    intro e
    have hcc : c' = singletonCoatom hp hpn h1p := by rw [hc'def, ← e, hψd]
    have hv : p ^ k ::ₘ (m / p ^ k) ::ₘ 0 = p ::ₘ (m / p) ::ₘ 0 := by
      rw [← hc', hcc]; rfl
    rcases pair_eq' hv with ⟨h, -⟩ | ⟨-, h'⟩
    · have : p ^ k = p ^ 1 := by rw [h, pow_one]
      exact hk1' (Nat.pow_right_injective hp.two_le this)
    · have : r ∣ m / p ^ k := by
        have := hrn; rw [← hnk] at this; exact (hcop_r k).dvd_of_dvd_mul_left this
      rw [h'] at this
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp this)
  by_cases hr'q : r' = q
  · subst hr'q
    have hj1' : j ≠ 1 := by
      rintro rfl
      apply hdne
      apply Subtype.ext
      rw [hd, pow_one]; rfl
    have hqm : r' ∣ n / r' ^ j := hj.resolve_left hj1'
    have hj2 : 2 ≤ j := by omega
    obtain ⟨s, hs, hsn, hsq⟩ := other r'
    have hep : k + 1 ≤ m.factorization p := by
      have : p ^ (k + 1) ∣ m := by
        rw [pow_succ, ← hnk]; exact Nat.mul_dvd_mul_left _ hpm
      exact (hp.pow_dvd_iff_le_factorization hm0).mp this
    have heq : j + 1 ≤ n.factorization r' := by
      have : r' ^ (j + 1) ∣ n := by
        rw [pow_succ, ← Nat.mul_div_cancel' hrj]; exact Nat.mul_dvd_mul_left _ hqm
      exact (hq.pow_dvd_iff_le_factorization hn0).mp this
    obtain ⟨-, -, hrR, hR2⟩ := ordCompl_facts hm0 hp hr hrn hrp
    obtain ⟨-, -, hsR, hS2⟩ := ordCompl_facts hn0 hq hs hsn hsq
    have hTp := two_le_tau hR2
    have hTq := two_le_tau hS2
    have Lc' := lowerCount_pk hm0 hp hr hrn hrp hk1 (by omega) c' hc'
    have Lcp := lowerCount_pk hm0 hp hr hrn hrp le_rfl (by omega) (singletonCoatom hp hpn h1p)
      (by rw [pow_one]; rfl)
    have Ld := lowerCount_pk hn0 hq hs hsn hsq hj1 (by omega) d hd
    have Lcq := lowerCount_pk hn0 hq hs hsn hsq le_rfl (by omega) (singletonCoatom hq hqn h1)
      (by rw [pow_one]; rfl)
    have m1 := lowerCount_iso hn hm ψ d
    have m2 := lowerCount_iso hn hm ψ (singletonCoatom hq hqn h1)
    rw [hψd] at m1
    rw [← hc'def] at m2
    have ip := L_ineq hk2 hep hTp
    have iq := L_ineq hj2 heq hTq
    have e1 : m.factorization p - 1 + 1 = m.factorization p := by omega
    have e2 : n.factorization r' - 1 + 1 = n.factorization r' := by omega
    rw [e1] at Lcp
    rw [e2] at Lcq
    simp only [Nat.reduceDiv, zero_add] at Lcp Lcq
    have eqp := ip.2 (by omega)
    have eqq := iq.2 (by omega)
    obtain ⟨rfl, hTp'⟩ := eqp
    obtain ⟨-, hTq'⟩ := eqq
    have he4 : 4 ≤ m.factorization p := by
      by_contra hlt
      have he3 : m.factorization p = 3 := by omega
      have hT2 : (m / p ^ m.factorization p).divisors.card = 2 := by omega
      have hRp := prime_of_tau_two hT2
      have hRne : m / p ^ m.factorization p ≠ p := by
        intro e
        have h2 := Nat.coprime_ordCompl hp hm0
        rw [e] at h2
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h2 dvd_rfl)
      apply h31 p _ hp hRp (Ne.symm hRne)
      have := Nat.ordProj_mul_ordCompl_eq_self m p
      rw [he3] at this ⊢
      exact this.symm
    have hthin : TwoThin c' := by
      apply twoThin_p2 hp hr hrp ((hp.pow_dvd_iff_le_factorization hm0).mpr he4) _ hm0 c' hc'
      rw [div_pow_eq hp he4]; exact dvd_mul_of_dvd_right hrR _
    have hthin' : TwoThin (singletonCoatom hq hqn h1) := by
      have := twoThin_iso hm hn ψ.symm hthin; rwa [hψc] at this
    apply not_twoThin_singleton hq hqn h1 _ hthin'
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; omega
    have hodd := tau_sq_odd hy0
    rw [← hy] at hodd
    have ht := tau_div_pow hn0 hq (k := 1) (by omega)
    rw [pow_one, e2] at ht
    rw [ht] at hodd
    rcases hTq' with h | ⟨h, he⟩
    · rw [h] at hodd; omega
    · rw [h] at hodd
      have : n.factorization r' * 3 % 2 = 0 := by omega
      omega
  · obtain ⟨x, x', hne, hx1, hx2, hx1', hx2'⟩ := hTC'
    have e1 := common_lower_eq hq hr' (Ne.symm hr'q) hqn h1 d hd hdne hx2 hx1
    have e2 := common_lower_eq hq hr' (Ne.symm hr'q) hqn h1 d hd hdne hx2' hx1'
    exact hne (Subtype.ext (e1.trans e2.symm))

/-- An order isomorphism restricts to the lower sets. -/
def iicIso {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β) (a : α) :
    Set.Iic a ≃o Set.Iic (e a) where
  toFun x := ⟨e x.1, e.monotone x.2⟩
  invFun y := ⟨e.symm y.1, by
    have := e.symm.monotone y.2; simpa using this⟩
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' := by
    intro x y
    show e x.1 ≤ e y.1 ↔ x.1 ≤ y.1
    exact e.le_iff_le

/-- If `e c_q = c'_{q'}`, then `e` induces `Factorization (n / q) ≃o Factorization (m / q')`
(Lemma 3.1(b), `lowerIntervalIso`, on both sides). -/
noncomputable def quotIso {n m q q' : ℕ} (e : Factorization n ≃o Factorization m)
    (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) (hq' : q'.Prime) (hq'm : q' ∣ m)
    (h1' : 1 < m / q') (he : e (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'm h1') :
    Factorization (n / q) ≃o Factorization (m / q') :=
  ((lowerIntervalIso hq hqn h1).trans (iicIso e _)).trans
    ((OrderIso.setCongr _ _ (by rw [he])).trans (lowerIntervalIso hq' hq'm h1').symm)

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## Exponent counts and atoms (for the shape theorem) -/

/-- The number of primes whose exponent in `n` is at least `t`. Two numbers have the same
multiset of exponents iff these counts agree for every `t ≥ 1`. -/
def expCount (n t : ℕ) : ℕ := (n.primeFactors.filter (fun p => t ≤ n.factorization p)).card

theorem omega_sum (x : ℕ) :
    x.primeFactorsList.length = ∑ p ∈ x.primeFactors, x.factorization p := by
  rw [← Multiset.coe_card, ← Multiset.toFinset_sum_count_eq]
  simp only [Multiset.coe_count, Nat.primeFactorsList_count_eq]
  rfl

theorem mem_expFilter {x t p : ℕ} (ht : 1 ≤ t) :
    p ∈ x.primeFactors.filter (fun p => t ≤ x.factorization p) ↔ t ≤ x.factorization p := by
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega

theorem expCount_div {n q t : ℕ} (hq : q.Prime) (hqn : q ∣ n) (ht : 1 ≤ t) :
    expCount (n / q) t + (if n.factorization q = t then 1 else 0) = expCount n t := by
  have hf : ∀ p, (n / q).factorization p = n.factorization p - (if p = q then 1 else 0) := by
    intro p
    rw [Nat.factorization_div hqn, hq.factorization, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h : p = q
    · subst h; simp
    · simp [Ne.symm h, h]
  unfold expCount
  by_cases he : n.factorization q = t
  · rw [if_pos he]
    have hmem : q ∈ n.primeFactors.filter (fun p => t ≤ n.factorization p) :=
      (mem_expFilter ht).mpr he.ge
    have hs : (n / q).primeFactors.filter (fun p => t ≤ (n / q).factorization p) =
        (n.primeFactors.filter (fun p => t ≤ n.factorization p)).erase q := by
      ext p
      rw [mem_expFilter ht, Finset.mem_erase, mem_expFilter ht, hf]
      by_cases h : p = q
      · subst h; simp only [if_true, ne_eq, not_true_eq_false, false_and, iff_false]; omega
      · simp [h]
    rw [hs, Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.mpr ⟨q, hmem⟩
    omega
  · rw [if_neg he, add_zero]
    congr 1
    ext p
    rw [mem_expFilter ht, mem_expFilter ht, hf]
    by_cases h : p = q
    · subst h; simp only [if_true]; omega
    · simp [h]

theorem expCount_pow {p k t : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    expCount (p ^ k) t = if t ≤ k then 1 else 0 := by
  unfold expCount
  rw [Nat.primeFactors_prime_pow hk hp, Finset.filter_singleton]
  have : (p ^ k).factorization p = k := by simp [Nat.factorization_pow, hp.factorization]
  rw [this]
  split_ifs <;> simp

/-- **The counting step**: if, for every `i ∈ P`, removing one unit from the exponent `a i`
and from `b i` changes the counts in the same way, then the counts agree. Needs `|P| ≥ 2`. -/
theorem count_step_lt {P : Finset ℕ} (hP : 2 ≤ P.card) (a b : ℕ → ℕ) (hb : ∀ i ∈ P, 1 ≤ b i)
    (H : ∀ i ∈ P, ∀ t, 1 ≤ t → (P.filter (fun j => t ≤ a j)).card + (if b i = t then 1 else 0) =
      (P.filter (fun j => t ≤ b j)).card + (if a i = t then 1 else 0))
    (t : ℕ) (ht : 1 ≤ t) :
    ¬ (P.filter (fun j => t ≤ b j)).card < (P.filter (fun j => t ≤ a j)).card := by
  intro hlt
  have hall : ∀ i ∈ P, a i = t ∧ b i ≠ t := by
    intro i hi
    have := H i hi t ht
    by_cases h1 : a i = t <;> by_cases h2 : b i = t <;> simp only [h1, h2, if_true, if_false] at this
    · omega
    · exact ⟨h1, h2⟩
    · omega
    · omega
  obtain ⟨i0, hi0⟩ : ∃ i, i ∈ P := Finset.card_pos.mp (by omega)
  have hf : b i0 ≠ t := (hall i0 hi0).2
  have hf1 : 1 ≤ b i0 := hb i0 hi0
  have H0 := H i0 hi0 (b i0) hf1
  rw [if_pos rfl, if_neg (by rw [(hall i0 hi0).1]; exact Ne.symm hf)] at H0
  have hallb : ∀ i ∈ P, b i = b i0 := by
    intro i hi
    have := H i hi (b i0) hf1
    have hai : a i ≠ b i0 := by rw [(hall i hi).1]; exact Ne.symm hf
    by_contra h
    simp only [if_neg hai, if_neg h] at this
    omega
  rcases Nat.lt_or_gt_of_ne hf with hlt' | hgt
  · have h1 : (P.filter (fun j => t ≤ b j)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi; rw [hallb i hi]; omega
    have h2 : (P.filter (fun j => t ≤ a j)).card = P.card := by
      rw [Finset.filter_true_of_mem]; intro i hi; rw [(hall i hi).1]
    have := H i0 hi0 t ht
    rw [if_neg hf, if_pos (hall i0 hi0).1, h1, h2] at this
    omega
  · have h1 : (P.filter (fun j => b i0 ≤ a j)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi; rw [(hall i hi).1]; omega
    have h2 : (P.filter (fun j => b i0 ≤ b j)).card = P.card := by
      rw [Finset.filter_true_of_mem]; intro i hi; rw [hallb i hi]
    rw [h1, h2] at H0
    omega

theorem count_step {P : Finset ℕ} (hP : 2 ≤ P.card) (a b : ℕ → ℕ) (ha : ∀ i ∈ P, 1 ≤ a i)
    (hb : ∀ i ∈ P, 1 ≤ b i)
    (H : ∀ i ∈ P, ∀ t, 1 ≤ t → (P.filter (fun j => t ≤ a j)).card + (if b i = t then 1 else 0) =
      (P.filter (fun j => t ≤ b j)).card + (if a i = t then 1 else 0))
    (t : ℕ) (ht : 1 ≤ t) :
    (P.filter (fun j => t ≤ a j)).card = (P.filter (fun j => t ≤ b j)).card := by
  have h1 := count_step_lt hP a b hb H t ht
  have h2 := count_step_lt hP b a ha (fun i hi s hs => (H i hi s hs).symm) t ht
  omega

/-! ### Atoms -/

/-- Two distinct atoms. -/
def TwoAtoms {n : ℕ} (hn : 0 < n) : Prop :=
  ∃ a1 a2 : Factorization n, a1 ≠ a2 ∧ Cov (factorizationBottom hn) a1 ∧
    Cov (factorizationBottom hn) a2

theorem twoAtoms_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    (h : TwoAtoms (show 0 < n by omega)) : TwoAtoms (show 0 < m by omega) := by
  obtain ⟨a1, a2, hne, h1, h2⟩ := h
  have hb := iso_bot (show 0 < n by omega) (show 0 < m by omega) e
  refine ⟨e a1, e a2, fun h => hne (e.injective h), ?_, ?_⟩
  · have := cov_iso hn hm e h1; rwa [hb] at this
  · have := cov_iso hn hm e h2; rwa [hb] at this

/-- A prime power has exactly one atom. -/
theorem not_twoAtoms_pow {p k : ℕ} (hp : p.Prime) (hpos : 0 < p ^ k) : ¬ TwoAtoms hpos := by
  have hbot : (factorizationBottom hpos).val = Multiset.replicate k p := by
    show ((p ^ k).primeFactorsList : Multiset ℕ) = _
    rw [Nat.Prime.primeFactorsList_pow hp, Multiset.coe_replicate]
  have key : ∀ a : Factorization (p ^ k), Cov (factorizationBottom hpos) a →
      a.val = (p * p) ::ₘ Multiset.replicate (k - 1 - 1) p := by
    intro a ha
    obtain ⟨s1, s2, S, hx, hy⟩ := merge_of_cov ha
    rw [hbot] at hx
    obtain ⟨e1, -, hX⟩ := replicate_eq_cons hx
    obtain ⟨e2, -, hX'⟩ := replicate_eq_cons hX.symm
    rw [hy, e1, e2, hX']
  rintro ⟨a1, a2, hne, h1, h2⟩
  exact hne (Subtype.ext ((key a1 h1).trans (key a2 h2).symm))

/-- With two distinct primes and `Ω ≥ 3`, there are two distinct atoms. -/
theorem twoAtoms_multi {n p r : ℕ} (hn : 0 < n) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpn : p ∣ n) (hrn : r ∣ n) (h3 : 3 ≤ n.primeFactorsList.length) : TwoAtoms hn := by
  set B := factorizationBottom hn
  have hcard : B.val.card = n.primeFactorsList.length := Multiset.coe_card _
  obtain ⟨B1, hB1⟩ := Multiset.exists_cons_of_mem (mem_bot hn hp hpn)
  have hrB1 : r ∈ B1 := by
    have := mem_bot hn hr hrn
    rw [hB1] at this
    exact (Multiset.mem_cons.mp this).resolve_left (Ne.symm hpr)
  obtain ⟨B2, hB2⟩ := Multiset.exists_cons_of_mem hrB1
  have hB2c : 1 ≤ B2.card := by
    rw [hB1, hB2] at hcard; simp at hcard; omega
  obtain ⟨s, B3, hB3⟩ : ∃ s B3, B2 = s ::ₘ B3 := by
    obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B2.card)
    obtain ⟨B3, h⟩ := Multiset.exists_cons_of_mem hs
    exact ⟨s, B3, h⟩
  have hBv : B.val = p ::ₘ r ::ₘ s ::ₘ B3 := by rw [hB1, hB2, hB3]
  have hprime : ∀ t ∈ B3, t.Prime := fun t ht => prime_of_mem_bot hn (by
    rw [hBv]; simp [ht])
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  let a1 := mergeF B p r (s ::ₘ B3) hBv
  have ha1 : p * r ∈ a1.val := Multiset.mem_cons_self _ _
  have hpr1 : ¬ (p * r).Prime := not_prime_mul hp2 hr2
  by_cases hsr : s = r
  · have hBv' : B.val = r ::ₘ s ::ₘ p ::ₘ B3 := by
      rw [hBv, hsr, Multiset.cons_swap p r, Multiset.cons_swap p r]
    let a2 := mergeF B r s (p ::ₘ B3) hBv'
    refine ⟨a1, a2, ?_, cov_mergeF B p r _ hBv, cov_mergeF B r s _ hBv'⟩
    intro e
    have : p * r ∈ (r * s) ::ₘ p ::ₘ B3 := by
      have h := ha1; rw [e] at h; exact h
    rw [hsr] at this
    rcases Multiset.mem_cons.mp this with h | h
    · exact hpr (Nat.eq_of_mul_eq_mul_right hr.pos h)
    rcases Multiset.mem_cons.mp h with h | h
    · nlinarith
    · exact hpr1 (hprime _ h)
  · have hBv' : B.val = p ::ₘ s ::ₘ r ::ₘ B3 := by
      rw [hBv, Multiset.cons_swap r s]
    let a2 := mergeF B p s (r ::ₘ B3) hBv'
    refine ⟨a1, a2, ?_, cov_mergeF B p r _ hBv, cov_mergeF B p s _ hBv'⟩
    intro e
    have : p * r ∈ (p * s) ::ₘ r ::ₘ B3 := by
      have h := ha1; rw [e] at h; exact h
    rcases Multiset.mem_cons.mp this with h | h
    · exact hsr (Nat.eq_of_mul_eq_mul_left hp.pos h).symm
    rcases Multiset.mem_cons.mp h with h | h
    · nlinarith
    · exact hpr1 (hprime _ h)

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

theorem one_le_fac_of_mem {x p : ℕ} (h : p ∈ x.primeFactors) : 1 ≤ x.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h; omega

/-- For `Ω(x) = 3` with at least two distinct primes, the counts depend only on `ω(x)`. -/
theorem expCount_three {x : ℕ} (h3 : x.primeFactorsList.length = 3)
    (hw : 2 ≤ x.primeFactors.card) (t : ℕ) (ht : 1 ≤ t) :
    expCount x t = if t = 1 then x.primeFactors.card else if t = 2 then 3 - x.primeFactors.card
      else 0 := by
  set P := x.primeFactors
  have hsum : ∑ p ∈ P, x.factorization p = 3 := (omega_sum x).symm.trans h3
  have hpos : ∀ p ∈ P, 1 ≤ x.factorization p := fun p hp => one_le_fac_of_mem hp
  have hsum' : ∑ p ∈ P, (x.factorization p - 1) + P.card = 3 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← hsum]
    exact Finset.sum_congr rfl (fun p hp => by have := hpos p hp; omega)
  unfold expCount
  by_cases h1 : t = 1
  · subst h1
    rw [if_pos rfl, Finset.filter_true_of_mem (fun p hp => hpos p hp)]
  rw [if_neg h1]
  set F := P.filter (fun p => t ≤ x.factorization p)
  have hF : F.card • (t - 1) ≤ ∑ p ∈ F, (x.factorization p - 1) :=
    Finset.card_nsmul_le_sum F _ _ (fun p hp => by
      have := (Finset.mem_filter.mp hp).2; omega)
  have hFP : ∑ p ∈ F, (x.factorization p - 1) ≤ ∑ p ∈ P, (x.factorization p - 1) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [smul_eq_mul] at hF
  by_cases h2 : t = 2
  · subst h2
    rw [if_pos rfl]
    have hle : F.card ≤ 3 - P.card := by omega
    by_cases hw3 : P.card = 2
    · have hne : ∑ p ∈ P, (x.factorization p - 1) ≠ 0 := by omega
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have : p ∈ F := Finset.mem_filter.mpr ⟨hp, by omega⟩
      have := Finset.card_pos.mpr ⟨p, this⟩
      omega
    · omega
  · rw [if_neg h2]
    have : F.card * 2 ≤ F.card * (t - 1) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem len_div {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hn : n ≠ 0) :
    n.primeFactorsList.length = (n / q).primeFactorsList.length + 1 := by
  have hd : n / q ≠ 0 := by
    intro h; have := Nat.mul_div_cancel' hqn; rw [h, mul_zero] at this; exact hn this.symm
  conv_lhs => rw [← Nat.mul_div_cancel' hqn]
  rw [length_pfl_mul hq.ne_zero hd, Nat.primeFactorsList_prime hq]
  simp; omega

theorem pp_or_two {x : ℕ} (hx : 2 ≤ x) :
    (∃ p, p.Prime ∧ x = p ^ x.primeFactorsList.length) ∨
      ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ x ∧ b ∣ x := by
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  by_cases h : ∀ d, d.Prime → d ∣ x → d = p
  · exact Or.inl ⟨p, hp, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      (fun hd hdx => h _ hd hdx)⟩
  · push Not at h
    obtain ⟨d, hd, hdx, hdp⟩ := h
    exact Or.inr ⟨d, p, hd, hp, hdp, hdx, hpx⟩

theorem not_twoAtoms_of_eq {n p k : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n = p ^ k) :
    ¬ TwoAtoms hn := by
  subst h; exact not_twoAtoms_pow hp hn

theorem len_pow {p k : ℕ} (hp : p.Prime) : (p ^ k).primeFactorsList.length = k := by
  rw [Nat.Prime.primeFactorsList_pow hp, List.length_replicate]

theorem expCount_cube_mul {a b t : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ht : 1 ≤ t) : expCount (a ^ 3 * b) t = (if t ≤ 3 then 1 else 0) + if t ≤ 1 then 1 else 0 := by
  have h := expCount_div (n := a ^ 3 * b) hb (dvd_mul_left b _) ht
  rw [Nat.mul_div_cancel _ hb.pos, expCount_pow ha (by norm_num)] at h
  have hf : (a ^ 3 * b).factorization b = 1 := by
    rw [Nat.factorization_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero, Finsupp.add_apply,
      Nat.factorization_pow, ha.factorization, hb.factorization]
    simp [Finsupp.single_apply, hab]
  rw [hf] at h
  rw [← h]
  congr 1
  by_cases h1 : t = 1
  · simp [h1]
  · rw [if_neg (Ne.symm h1), if_neg (by omega)]

/-- The singleton coatoms of `n` and `m` correspond under an isomorphism (both directions of
`scp_iso`). -/
theorem sigma_exists {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htn : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (htm : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m)
    (h31n : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r)
    (h31m : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r)
    (h3n : 3 ≤ n.primeFactorsList.length) (h3m : 3 ≤ m.primeFactorsList.length)
    (e : Factorization n ≃o Factorization m) :
    ∃ σ : ℕ → ℕ, (∀ q ∈ n.primeFactors, σ q ∈ m.primeFactors) ∧
      (∀ q ∈ n.primeFactors, ∀ q2 ∈ n.primeFactors, σ q = σ q2 → q = q2) ∧
      (∀ q' ∈ m.primeFactors, ∃ q ∈ n.primeFactors, σ q = q') ∧
      ∀ q ∈ n.primeFactors, ∀ (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        (e (singletonCoatom hq hqn h1)).val = {σ q, m / σ q} := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have h1of : ∀ {x : ℕ}, x ≠ 0 → (∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ x ∧ b ∣ x) →
      ∀ q, q.Prime → q ∣ x → 1 < x / q := by
    intro x hx ⟨a, b, ha, hb, hab, hax, hbx⟩ q hq hqx
    by_cases h : a = q
    · exact one_lt_div_prime hx hq hqx hb hbx (fun e => hab (h.trans e.symm))
    · exact one_lt_div_prime hx hq hqx ha hax h
  have hnq2 : ∀ {x : ℕ}, 3 ≤ x.primeFactorsList.length → ∀ q q2, q.Prime → q2.Prime →
      x ≠ q * q2 := by
    intro x h3 q q2 hq hq2 e
    rw [e, length_pfl_mul hq.ne_zero hq2.ne_zero, Nat.primeFactorsList_prime hq,
      Nat.primeFactorsList_prime hq2] at h3
    simp at h3
  have hex : ∀ q ∈ n.primeFactors, ∃ q', q' ∈ m.primeFactors ∧
      ∀ (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        (e (singletonCoatom hq hqn h1)).val = {q', m / q'} := by
    intro q hqP
    have hq := Nat.prime_of_mem_primeFactors hqP
    have hqn := Nat.dvd_of_mem_primeFactors hqP
    obtain ⟨q', hq', hq'm, hv⟩ := scp_iso hn hm htn htm h31m e q hq hqn (h1of hn0 htn q hq hqn)
    exact ⟨q', Nat.mem_primeFactors.mpr ⟨hq', hq'm, hm0⟩, fun _ _ _ => hv⟩
  choose! σ hσP hσv using hex
  refine ⟨σ, hσP, ?_, ?_, fun q hq hq' hqn h1 => hσv q hq hq' hqn h1⟩
  · intro q hqP q2 hq2P hσ
    have hq := Nat.prime_of_mem_primeFactors hqP
    have hqn := Nat.dvd_of_mem_primeFactors hqP
    have hq2 := Nat.prime_of_mem_primeFactors hq2P
    have hq2n := Nat.dvd_of_mem_primeFactors hq2P
    have h1 := h1of hn0 htn q hq hqn
    have h12 := h1of hn0 htn q2 hq2 hq2n
    have he : e (singletonCoatom hq hqn h1) = e (singletonCoatom hq2 hq2n h12) := by
      apply Subtype.ext
      rw [hσv q hqP hq hqn h1, hσv q2 hq2P hq2 hq2n h12, hσ]
    have hc := congrArg Subtype.val (e.injective he)
    exact prime_eq_of_val hq2n hc (hnq2 h3n q q2 hq hq2)
  · intro q' hq'P
    have hq' := Nat.prime_of_mem_primeFactors hq'P
    have hq'm := Nat.dvd_of_mem_primeFactors hq'P
    have h1' := h1of hm0 htm q' hq' hq'm
    obtain ⟨q, hq, hqn, hv⟩ := scp_iso hm hn htm htn h31n e.symm q' hq' hq'm h1'
    have h1 := h1of hn0 htn q hq hqn
    have hqP : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
    refine ⟨q, hqP, ?_⟩
    have hs : e.symm (singletonCoatom hq' hq'm h1') = singletonCoatom hq hqn h1 :=
      Subtype.ext hv
    have he : e (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'm h1' := by
      rw [← hs]; simp
    have hv2 := hσv q hqP hq hqn h1
    rw [he] at hv2
    have hσm := Nat.dvd_of_mem_primeFactors (hσP q hqP)
    exact (prime_eq_of_val hσm hv2 (hnq2 h3m q' (σ q) hq'
      (Nat.prime_of_mem_primeFactors (hσP q hqP)))).symm

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

theorem two_le_card_primeFactors {x : ℕ} (hx : x ≠ 0)
    (h : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ x ∧ b ∣ x) : 2 ≤ x.primeFactors.card := by
  obtain ⟨a, b, ha, hb, hab, hax, hbx⟩ := h
  have hsub : ({a, b} : Finset ℕ) ⊆ x.primeFactors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨ha, hax, hx⟩
    · exact Nat.mem_primeFactors.mpr ⟨hb, hbx, hx⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hab] at this

/-- An `n` with two primes, not of the form `p^3 r`, is not isomorphic to an `a^3 b`. -/
theorem no_iso_cube {n m a b : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htn : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (h31n : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (hmab : m = a ^ 3 * b)
    (e : Factorization n ≃o Factorization m) : False := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have htm : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m :=
    ⟨a, b, ha, hb, hab, hmab ▸ dvd_mul_of_dvd_left (dvd_pow_self a (by norm_num)) b,
      hmab ▸ dvd_mul_left b _⟩
  have hbm : b ∣ m := hmab ▸ dvd_mul_left b _
  have h1b : 1 < m / b := one_lt_div_prime hm0 hb hbm ha
    (hmab ▸ dvd_mul_of_dvd_left (dvd_pow_self a (by norm_num)) b) hab
  have hmb : m / b = a ^ 3 := by rw [hmab, Nat.mul_div_cancel _ hb.pos]
  have hlm : m.primeFactorsList.length = 4 := by
    rw [hmab, length_pfl_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero, len_pow ha,
      Nat.primeFactorsList_prime hb]; rfl
  have hln : n.primeFactorsList.length = 4 := (cardFactors_eq_of_iso hn hm e).trans hlm
  obtain ⟨q, hq, hqn, hv⟩ := scp_iso hm hn htm htn h31n e.symm b hb hbm h1b
  obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htn
  have h1q : 1 < n / q := by
    by_cases h : a0 = q
    · exact one_lt_div_prime hn0 hq hqn hb0 hb0n (fun e => hab0 (h.trans e.symm))
    · exact one_lt_div_prime hn0 hq hqn ha0 ha0n h
  have he : e.symm (singletonCoatom hb hbm h1b) = singletonCoatom hq hqn h1q := Subtype.ext hv
  have e' := quotIso e.symm hb hbm h1b hq hqn h1q he
  have hlq : (n / q).primeFactorsList.length = 3 := by
    have := len_div hq hqn hn0; omega
  rcases pp_or_two (show 2 ≤ n / q by omega) with ⟨s, hs, hqs⟩ | ⟨c, d, hc, hd, hcd, hcn, hdn⟩
  · rw [hlq] at hqs
    have hnq : n = s ^ 3 * q := by rw [← hqs, Nat.div_mul_cancel hqn]
    by_cases hsq : s = q
    · subst hsq
      have hn4 : n = s ^ 4 := by rw [hnq]; ring
      rw [hn4] at ha0n hb0n
      exact hab0 ((prime_eq_of_dvd_pow ha0 hs ha0n).trans (prime_eq_of_dvd_pow hb0 hs hb0n).symm)
    · exact h31n s q hs hq hsq hnq
  · have h2 := twoAtoms_multi (show 0 < n / q by omega) hc hd hcd hcn hdn (by omega)
    have h2' := twoAtoms_iso (by omega) (by omega) e'.symm h2
    exact not_twoAtoms_of_eq ha (show 0 < m / b by omega) hmb h2'

/-- **Theorem 1.2 (shape recovery), counting form**: if `Factorization n ≃o Factorization m`
with `Ω(n) ≥ 3`, then for every `t ≥ 1` the numbers of primes of exponent `≥ t` agree, i.e.
`n` and `m` have the same multiset of exponents. (For `Ω(n) ≤ 2` the only exceptions are
`1, p` and `p q, r^2`.) Strong induction on `Ω`: singleton coatoms correspond (`scp_iso`,
`sigma_exists`), the lower intervals give `Factorization (n / q) ≃o Factorization (m / σ q)`
(`quotIso`), and `count_step` recovers the counts; the base `Ω = 3` uses `ω`, prime powers are
separated by atoms, and `p^3 r` by `no_iso_cube`. -/
theorem shape_aux (N : ℕ) : ∀ n m : ℕ, n.primeFactorsList.length = N → 3 ≤ N → 2 ≤ n →
    2 ≤ m → (Factorization n ≃o Factorization m) → ∀ t, 1 ≤ t → expCount n t = expCount m t := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n m hN h3 hn hm e t ht
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hNm : m.primeFactorsList.length = N := (cardFactors_eq_of_iso hn hm e).symm.trans hN
  rcases pp_or_two hn with ⟨p, hp, hnp⟩ | htn <;> rcases pp_or_two hm with ⟨r, hr, hmr⟩ | htm
  · rw [hnp, hmr, expCount_pow hp (by omega), expCount_pow hr (by omega), hN, hNm]
  · exfalso
    obtain ⟨a, b, ha, hb, hab, han, hbn⟩ := htm
    have := twoAtoms_iso hm hn e.symm
      (twoAtoms_multi (show 0 < m by omega) ha hb hab han hbn (by omega))
    exact not_twoAtoms_of_eq hp _ hnp this
  · exfalso
    obtain ⟨a, b, ha, hb, hab, han, hbn⟩ := htn
    have := twoAtoms_iso hn hm e
      (twoAtoms_multi (show 0 < n by omega) ha hb hab han hbn (by omega))
    exact not_twoAtoms_of_eq hr _ hmr this
  · by_cases h31n : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r
    · by_cases h31m : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r
      · obtain ⟨σ, hσP, hσinj, hσsurj, hσv⟩ :=
          sigma_exists hn hm htn htm h31n h31m (by omega) (by omega) e
        have hwn := two_le_card_primeFactors hn0 htn
        have hcount : ∀ s, expCount m s =
            (n.primeFactors.filter (fun q => s ≤ m.factorization (σ q))).card := by
          intro s
          unfold expCount
          symm
          apply Finset.card_bij (fun q _ => σ q)
          · intro q hq
            rw [Finset.mem_filter] at hq ⊢
            exact ⟨hσP q hq.1, hq.2⟩
          · intro a ha b hb h
            exact hσinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 h
          · intro q' hq'
            obtain ⟨q, hq, hqq⟩ := hσsurj q' (Finset.mem_filter.mp hq').1
            refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, hqq⟩
            rw [hqq]; exact (Finset.mem_filter.mp hq').2
        have hcard : n.primeFactors.card = m.primeFactors.card :=
          Finset.card_bij (fun q _ => σ q) hσP (fun a ha b hb h => hσinj a ha b hb h)
            (fun q' hq' => by obtain ⟨q, hq, h⟩ := hσsurj q' hq'; exact ⟨q, hq, h⟩)
        rcases (show N = 3 ∨ 4 ≤ N by omega) with hN3 | hN4
        · rw [expCount_three (hN.trans hN3) hwn t ht,
            expCount_three (hNm.trans hN3) (hcard ▸ hwn) t ht, hcard]
        · rw [hcount t]
          refine count_step hwn n.factorization (fun q => m.factorization (σ q))
            (fun i hi => one_le_fac_of_mem hi) (fun i hi => one_le_fac_of_mem (hσP i hi))
            ?_ t ht
          intro q hqP s hs
          have hq := Nat.prime_of_mem_primeFactors hqP
          have hqn := Nat.dvd_of_mem_primeFactors hqP
          have hq' := Nat.prime_of_mem_primeFactors (hσP q hqP)
          have hq'm := Nat.dvd_of_mem_primeFactors (hσP q hqP)
          obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htn
          obtain ⟨a1, b1, ha1, hb1, hab1, ha1m, hb1m⟩ := htm
          have h1 : 1 < n / q := by
            by_cases h : a0 = q
            · exact one_lt_div_prime hn0 hq hqn hb0 hb0n (fun e => hab0 (h.trans e.symm))
            · exact one_lt_div_prime hn0 hq hqn ha0 ha0n h
          have h1' : 1 < m / σ q := by
            by_cases h : a1 = σ q
            · exact one_lt_div_prime hm0 hq' hq'm hb1 hb1m (fun e => hab1 (h.trans e.symm))
            · exact one_lt_div_prime hm0 hq' hq'm ha1 ha1m h
          have he : e (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'm h1' :=
            Subtype.ext (hσv q hqP hq hqn h1)
          have e' := quotIso e hq hqn h1 hq' hq'm h1' he
          have hlq := len_div hq hqn hn0
          have hIH := ih (N - 1) (by omega) (n / q) (m / σ q) (by omega) (by omega) (by omega)
            (by omega) e' s hs
          have d1 := expCount_div hq hqn hs
          have d2 := expCount_div hq' hq'm hs
          have hc := hcount s
          change expCount n s + _ = _ + _
          rw [← hc]
          split_ifs at d1 d2 ⊢ <;> omega
      · exfalso
        push Not at h31m
        obtain ⟨a, b, ha, hb, hab, hmab⟩ := h31m
        exact no_iso_cube hn hm htn h31n ha hb hab hmab e
    · push Not at h31n
      obtain ⟨a, b, ha, hb, hab, hnab⟩ := h31n
      by_cases h31m : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r
      · exact (no_iso_cube hm hn htm h31m ha hb hab hnab e.symm).elim
      · push Not at h31m
        obtain ⟨c, d, hc, hd, hcd, hmcd⟩ := h31m
        rw [hnab, hmcd, expCount_cube_mul ha hb hab ht, expCount_cube_mul hc hd hcd ht]

/-- **Theorem 1.2 (shape recovery)**: isomorphic factorization posets with `Ω ≥ 3` have the
same exponents: for every `t`, the same number of primes of exponent `≥ t`. -/
theorem expCount_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h3 : 3 ≤ n.primeFactorsList.length) (e : Factorization n ≃o Factorization m) (t : ℕ) :
    expCount n t = expCount m t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h1 := shape_aux _ n m rfl h3 hn hm e 1 le_rfl
    have z : ∀ x, expCount x 0 = expCount x 1 := by
      intro x
      unfold expCount
      congr 1
      ext p
      simp only [Finset.mem_filter, zero_le, and_true]
      exact ⟨fun h => ⟨h, one_le_fac_of_mem h⟩, fun h => h.1⟩
    rw [z, z, h1]
  · exact shape_aux _ n m rfl h3 hn hm e t ht

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The multiset of exponents of `n` (the "shape" `λ`). -/
def expMultiset (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

theorem count_expMultiset (n v : ℕ) :
    (expMultiset n).count v + expCount n (v + 1) = expCount n v := by
  unfold expMultiset expCount
  rw [Multiset.count_map]
  have h := Finset.card_filter_add_card_filter_not
    (s := n.primeFactors.filter (fun p => v ≤ n.factorization p)) (fun p => v = n.factorization p)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : n.primeFactors.filter (fun p => v ≤ n.factorization p ∧ v = n.factorization p) =
      n.primeFactors.filter (fun p => v = n.factorization p) :=
    Finset.filter_congr (fun p _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩)
  have e2 : n.primeFactors.filter (fun p => v ≤ n.factorization p ∧ ¬ v = n.factorization p) =
      n.primeFactors.filter (fun p => v + 1 ≤ n.factorization p) :=
    Finset.filter_congr (fun p _ => ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩)
  rw [e1, e2] at h
  rw [← h]
  rfl

/-- **Theorem 1.2 (shape recovery)**: if the factorization posets of `n` and `m` are
isomorphic and `Ω(n) ≥ 3`, then `n` and `m` have the same multiset of exponents. -/
theorem expMultiset_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h3 : 3 ≤ n.primeFactorsList.length) (e : Factorization n ≃o Factorization m) :
    expMultiset n = expMultiset m := by
  ext v
  have h1 := count_expMultiset n v
  have h2 := count_expMultiset m v
  have k1 := expCount_eq_of_iso hn hm h3 e v
  have k2 := expCount_eq_of_iso hn hm h3 e (v + 1)
  omega

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## The exceptions are necessary; the classification of `AutFromPrimes` (Theorem 1.1(b))

For a shape whose primes have pairwise different exponents (or one prime), a prime
automorphism must fix the bottom `{p, …, p, r, …, r}`, so its map of primes fixes `p` and `r`,
and the automorphism is the identity (`refl_of_autFromPrimes_pr`, `_pow`). Hence a
non-identity automorphism refutes `AutFromPrimes`. Such automorphisms of `12, 24, 16, 32` are
exchanges of two elements, checked by `decide` on explicit lists (`swap_aut`), and are moved to
`p^2 r`, `p^3 r`, `p^4`, `p^5` by conjugating with a prime-renaming isomorphism. -/

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ### The four exceptional automorphisms -/

/-! ### `AutFromPrimes` fails exactly at the exceptions -/

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ### The classification of `AutFromPrimes` (paper 4, Theorem 1.1(b)) -/

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ### The automorphism groups of the exceptional shapes (Theorem 1.1(b))

`(2,1)`, `(3,1)`, `(4)` have exactly two automorphisms and `(5)` has exactly four, shown on
`12`, `24`, `16`, `32`. -/

section abstract

variable {α : Type*} [PartialOrder α]

end abstract

/-! #### `12 = 2^2 · 3` -/

/-! #### `16 = 2^4` -/

/-! #### `32 = 2^5` -/

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! #### `24 = 2^3 · 3` -/

/-! ### Shape recovery for `Ω ≤ 2`: the only coincidence is `p q` and `r^2` -/

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## The factorization poset is the paper's `V_λ` (paper 4, §2)

`MultisetPartition s` is the set of partitions of a multiset `s` of colours into nonempty
blocks (multisets of nonempty multisets with sum `s`), ordered by refinement exactly as
`Refines` orders factorizations, with `Multiset.sum` (union of blocks) in place of
`Multiset.prod`: `P ≤ Q` iff the blocks of `P` can be grouped so that the groups' unions are the
blocks of `Q`. For `s` the prime factors of `n` it is order isomorphic to `Factorization n`
(`d ↦ d.primeFactorsList`, `B ↦ B.prod`), and for any colour type it is order isomorphic to
`Factorization n` for an `n` of the same shape (`multisetPartition_iso_factorization`). -/

/-- Refinement of multiset partitions: `P` refines `Q` if the blocks of `P` can be grouped so
that the unions of the groups are the blocks of `Q`. -/
def PRefines {α : Type*} (P Q : Multiset (Multiset α)) : Prop :=
  ∃ blocks : Multiset (Multiset (Multiset α)), blocks.sum = P ∧ blocks.map Multiset.sum = Q

/-- The partitions of the multiset `s` into nonempty blocks. -/
@[ext] structure MultisetPartition {α : Type*} (s : Multiset α) where
  /-- The blocks. -/
  blocks : Multiset (Multiset α)
  sum_blocks : blocks.sum = s
  blocks_ne_zero : ∀ B ∈ blocks, B ≠ 0

theorem mem_sum_of_mem {α : Type*} {P : Multiset (Multiset α)} {B : Multiset α} {a : α}
    (hB : B ∈ P) (ha : a ∈ B) : a ∈ P.sum :=
  Multiset.mem_of_le (Multiset.le_sum_of_mem hB) ha

section partitions

variable {α : Type*}

theorem prefines_refl (P : Multiset (Multiset α)) : PRefines P P :=
  ⟨P.map (fun a => ({a} : Multiset (Multiset α))), Multiset.sum_map_singleton P, by simp⟩

theorem map_split_gen {β γ : Type*} (f : β → γ) (s : Multiset β)
    (u v : Multiset γ) (h : s.map f = u + v) :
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

theorem sum_sum_gen (s : Multiset (Multiset (Multiset α))) :
    s.sum.sum = (s.map Multiset.sum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem prefines_group (c b : Multiset (Multiset (Multiset α)))
    (h : b.map Multiset.sum = c.sum) : PRefines b.sum (c.map Multiset.sum) := by
  induction c using Multiset.induction_on generalizing b with
  | empty =>
    have hb : b = 0 := by simpa using h
    subst b
    exact ⟨0, by simp, by simp⟩
  | cons a c ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen Multiset.sum b a c.sum (by simpa using h)
    obtain ⟨d, hd, he⟩ := ih v hv
    refine ⟨u.sum ::ₘ d, ?_, ?_⟩
    · simp [hd]
    · simp [he, sum_sum_gen, hu]

theorem prefines_trans {P Q R : Multiset (Multiset α)} (hPQ : PRefines P Q)
    (hQR : PRefines Q R) : PRefines P R := by
  obtain ⟨b, rfl, hb⟩ := hPQ
  obtain ⟨c, hc, rfl⟩ := hQR
  exact prefines_group c b (hb.trans hc.symm)

theorem blocks_card_gen (b : Multiset (Multiset (Multiset α)))
    (hb : ∀ s ∈ b, s ≠ 0) :
    b.card ≤ b.sum.card ∧ (b.card = b.sum.card → b.map Multiset.sum = b.sum) := by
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

theorem prefines_card {P Q : Multiset (Multiset α)} (hQ : ∀ B ∈ Q, B ≠ 0)
    (h : PRefines P Q) : Q.card ≤ P.card ∧ (Q.card = P.card → P = Q) := by
  obtain ⟨b, rfl, rfl⟩ := h
  have hb : ∀ s ∈ b, s ≠ 0 := by
    intro s hs he
    exact hQ s.sum (Multiset.mem_map_of_mem _ hs) (by simp [he])
  have := blocks_card_gen b hb
  simp only [Multiset.card_map]
  exact ⟨this.1, fun h => (this.2 h).symm⟩

instance multisetPartitionOrder (s : Multiset α) : PartialOrder (MultisetPartition s) where
  le P Q := PRefines P.blocks Q.blocks
  lt P Q := PRefines P.blocks Q.blocks ∧ ¬ PRefines Q.blocks P.blocks
  le_refl P := prefines_refl P.blocks
  le_trans _ _ _ := prefines_trans
  le_antisymm P Q hPQ hQP := by
    apply MultisetPartition.ext
    obtain ⟨h1, h2⟩ := prefines_card Q.blocks_ne_zero hPQ
    exact h2 (Nat.le_antisymm h1 (prefines_card P.blocks_ne_zero hQP).1)

theorem multisetPartition_le_iff {s : Multiset α} (P Q : MultisetPartition s) :
    P ≤ Q ↔ PRefines P.blocks Q.blocks := Iff.rfl

theorem psum_map_map {β : Type*} (f : α → β) (B : Multiset (Multiset α)) :
    (B.map (Multiset.map f)).sum = B.sum.map f := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih => simp [ih]

theorem prefines_map {β : Type*} (f : α → β) {P Q : Multiset (Multiset α)} (h : PRefines P Q) :
    PRefines (P.map (Multiset.map f)) (Q.map (Multiset.map f)) := by
  obtain ⟨b, rfl, rfl⟩ := h
  refine ⟨b.map (Multiset.map (Multiset.map f)), ?_, ?_⟩
  · rw [psum_map_map]
  · rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c _
    exact psum_map_map f c

/-- Renaming the colours by a map injective on the colours of `s`. -/
theorem multisetPartition_map_iso {β : Type*} [Nonempty α] (s : Multiset α) (f : α → β)
    (hf : Set.InjOn f {a | a ∈ s}) :
    Nonempty (MultisetPartition s ≃o MultisetPartition (s.map f)) := by
  classical
  let g : β → α := Function.invFunOn f {a | a ∈ s}
  have hgf : ∀ a ∈ s, g (f a) = a := fun a ha => hf.leftInvOn_invFunOn ha
  have memP : ∀ (P : MultisetPartition s), ∀ B ∈ P.blocks, ∀ a ∈ B, a ∈ s := by
    intro P B hB a ha
    rw [← P.sum_blocks]
    exact mem_sum_of_mem hB ha
  have back : ∀ (P : MultisetPartition s),
      (P.blocks.map (Multiset.map f)).map (Multiset.map g) = P.blocks := by
    intro P
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id P.blocks]
    apply Multiset.map_congr rfl
    intro B hB
    simp only [Function.comp_apply, Multiset.map_map, id]
    conv_rhs => rw [← Multiset.map_id B]
    exact Multiset.map_congr rfl (fun a ha => hgf a (memP P B hB a ha))
  let F : MultisetPartition s → MultisetPartition (s.map f) := fun P =>
    ⟨P.blocks.map (Multiset.map f), by rw [psum_map_map, P.sum_blocks], by
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
      simpa using P.blocks_ne_zero C hC⟩
  have gs : (s.map f).map g = s := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl (fun a ha => hgf a ha)
  let G : MultisetPartition (s.map f) → MultisetPartition s := fun Q =>
    ⟨Q.blocks.map (Multiset.map g), by rw [psum_map_map, Q.sum_blocks, gs], by
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
      simpa using Q.blocks_ne_zero C hC⟩
  have memQ : ∀ (Q : MultisetPartition (s.map f)), ∀ B ∈ Q.blocks, ∀ b ∈ B, b ∈ s.map f := by
    intro Q B hB b hb
    rw [← Q.sum_blocks]
    exact mem_sum_of_mem hB hb
  have fg : ∀ b ∈ s.map f, f (g b) = b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    rw [hgf a ha]
  have FG : ∀ Q, F (G Q) = Q := by
    intro Q
    apply MultisetPartition.ext
    show (Q.blocks.map (Multiset.map g)).map (Multiset.map f) = Q.blocks
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id Q.blocks]
    apply Multiset.map_congr rfl
    intro B hB
    simp only [Function.comp_apply, Multiset.map_map, id]
    conv_rhs => rw [← Multiset.map_id B]
    exact Multiset.map_congr rfl (fun b hb => fg b (memQ Q B hB b hb))
  have GF : ∀ P, G (F P) = P := fun P => MultisetPartition.ext (back P)
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := GF
    right_inv := FG
    map_rel_iff' := ?_ }⟩
  intro P Q
  constructor
  · intro h
    have := prefines_map g h
    show PRefines P.blocks Q.blocks
    have e1 := back P
    have e2 := back Q
    change PRefines ((P.blocks.map (Multiset.map f)).map (Multiset.map g))
      ((Q.blocks.map (Multiset.map f)).map (Multiset.map g)) at this
    rw [e1, e2] at this
    exact this
  · intro h
    exact prefines_map f h

end partitions

/-! ### `Factorization n ≃o MultisetPartition (prime factors of n)` -/

/-- The prime factors of `d`, as a multiset. -/
def pfm (d : ℕ) : Multiset ℕ := (d.primeFactorsList : Multiset ℕ)

theorem pfm_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : pfm (a * b) = pfm a + pfm b := by
  unfold pfm
  rw [Multiset.coe_add, Multiset.coe_eq_coe]
  exact Nat.perm_primeFactorsList_mul ha hb

theorem sum_map_pfm (c : Multiset ℕ) (hc : ∀ a ∈ c, a ≠ 0) :
    (c.map pfm).sum = pfm c.prod := by
  induction c using Multiset.induction_on with
  | empty => simp [pfm]
  | cons a c ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    rw [ih (fun x hx => hc x (Multiset.mem_cons_of_mem hx)),
      pfm_mul (hc a (Multiset.mem_cons_self a c))]
    exact Multiset.prod_ne_zero (fun h => hc 0 (Multiset.mem_cons_of_mem h) rfl)

theorem pfm_prod_of_primes (B : Multiset ℕ) (hB : ∀ p ∈ B, p.Prime) : pfm B.prod = B := by
  obtain ⟨l, hl⟩ := Quot.exists_rep B
  have hl' : (l : Multiset ℕ) = B := hl
  subst hl'
  unfold pfm
  rw [Multiset.prod_coe, Multiset.coe_eq_coe]
  exact (Nat.primeFactorsList_unique rfl (fun p hp => hB p (Multiset.mem_coe.mpr hp))).symm

theorem prod_pfm {d : ℕ} (hd : d ≠ 0) : (pfm d).prod = d := by
  unfold pfm
  rw [Multiset.prod_coe]
  exact Nat.prod_primeFactorsList hd

theorem prod_sum_gen (s : Multiset (Multiset ℕ)) :
    s.sum.prod = (s.map Multiset.prod).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- **The factorization poset is `V_λ`.** `Factorization n` is order isomorphic to the poset of
partitions of the multiset of prime factors of `n`, by `d ↦ d.primeFactorsList` and
`B ↦ B.prod`. -/
def factorizationPartitionIso {n : ℕ} (hn : 0 < n) :
    Factorization n ≃o MultisetPartition (n.primeFactorsList : Multiset ℕ) where
  toFun x := ⟨x.val.map pfm, by
      rw [sum_map_pfm x.val (fun a ha => by have := factorization_factors x.property a ha; omega),
        factorization_prod x.property]; rfl, by
      intro B hB
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hB
      have h2 := factorization_factors x.property d hd
      intro h0
      have := prod_pfm (d := d) (by omega)
      rw [h0, Multiset.prod_zero] at this
      omega⟩
  invFun P := ⟨P.blocks.map Multiset.prod, by
      have hprime : ∀ B ∈ P.blocks, ∀ p ∈ B, p.Prime := by
        intro B hB p hp
        have : p ∈ (n.primeFactorsList : Multiset ℕ) := by
          rw [← P.sum_blocks]; exact mem_sum_of_mem hB hp
        exact Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp this)
      apply mem_factorizations_iff.mpr
      refine ⟨?_, ?_⟩
      · rw [← prod_sum_gen, P.sum_blocks, Multiset.prod_coe]
        exact Nat.prod_primeFactorsList hn.ne'
      · intro t ht
        obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp ht
        obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (P.blocks_ne_zero B hB)
        obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hp
        rw [Multiset.prod_cons]
        have h1 := (hprime _ hB p hp).two_le
        have h2 : 0 < C.prod := Nat.pos_of_ne_zero (Multiset.prod_ne_zero (fun h0 =>
          Nat.not_prime_zero (hprime _ hB 0 (Multiset.mem_cons_of_mem h0))))
        nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    show (x.val.map pfm).map Multiset.prod = x.val
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id x.val]
    apply Multiset.map_congr rfl
    intro d hd
    have := factorization_factors x.property d hd
    exact prod_pfm (by omega)
  right_inv P := by
    apply MultisetPartition.ext
    show (P.blocks.map Multiset.prod).map pfm = P.blocks
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id P.blocks]
    apply Multiset.map_congr rfl
    intro B hB
    apply pfm_prod_of_primes
    intro p hp
    have : p ∈ (n.primeFactorsList : Multiset ℕ) := by
      rw [← P.sum_blocks]; exact mem_sum_of_mem hB hp
    exact Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp this)
  map_rel_iff' := by
    intro x y
    show PRefines (x.val.map pfm) (y.val.map pfm) ↔ Refines x.val y.val
    constructor
    · rintro ⟨bb, hbb, hbm⟩
      refine ⟨bb.map (Multiset.map Multiset.prod), ?_, ?_⟩
      · rw [psum_map_map, hbb, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id x.val]
        apply Multiset.map_congr rfl
        intro d hd
        have := factorization_factors x.property d hd
        exact prod_pfm (by omega)
      · have e : (bb.map Multiset.sum).map Multiset.prod = y.val := by
          rw [hbm, Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id y.val]
          apply Multiset.map_congr rfl
          intro d hd
          have := factorization_factors y.property d hd
          exact prod_pfm (by omega)
        rw [← e, Multiset.map_map, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro c _
        simp only [Function.comp_apply]
        exact (prod_sum_gen c).symm
    · rintro ⟨b, hb, hbm⟩
      refine ⟨b.map (Multiset.map pfm), ?_, ?_⟩
      · rw [psum_map_map, hb]
      · rw [← hbm, Multiset.map_map, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro c hc
        simp only [Function.comp_apply]
        apply sum_map_pfm
        intro a ha h0
        have hax : a ∈ x.val := by
          rw [← hb]; exact mem_sum_of_mem hc ha
        have := factorization_factors x.property a hax
        omega

/-- **`V_λ` for any colours.** For a multiset `s` of colours of any type there is an `n` (with
the same multiplicities, one prime per colour) such that the partitions of `s` are order
isomorphic to the factorizations of `n`. -/
theorem multisetPartition_iso_factorization {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∃ ι : α → ℕ, Set.InjOn ι {a | a ∈ s} ∧ (∀ a, (ι a).Prime) ∧
      ∃ n, 0 < n ∧ (n.primeFactorsList : Multiset ℕ) = s.map ι ∧
        Nonempty (MultisetPartition s ≃o Factorization n) := by
  classical
  rcases Multiset.empty_or_exists_mem s with rfl | ⟨a0, ha0⟩
  · refine ⟨fun _ => 2, fun a ha => absurd ha (Multiset.notMem_zero a), fun _ => Nat.prime_two,
      1, one_pos, by simp, ?_⟩
    have hP : ∀ P : MultisetPartition (0 : Multiset α), P.blocks = 0 := by
      intro P
      apply Multiset.eq_zero_of_forall_notMem
      intro B hB
      apply P.blocks_ne_zero B hB
      have := Multiset.le_sum_of_mem hB
      rw [P.sum_blocks] at this
      exact Multiset.le_zero.mp this
    let P0 : MultisetPartition (0 : Multiset α) := ⟨0, by simp, by simp⟩
    let x0 : Factorization 1 := ⟨0, mem_factorizations_iff.mpr ⟨by simp, by simp⟩⟩
    have uP : ∀ P : MultisetPartition (0 : Multiset α), P = P0 := fun P => MultisetPartition.ext (hP P)
    have ux : ∀ x : Factorization 1, x = x0 := fun x => Subtype.ext (factorization_one x.property)
    exact ⟨{
      toFun := fun _ => x0
      invFun := fun _ => P0
      left_inv := fun P => (uP P).symm
      right_inv := fun x => (ux x).symm
      map_rel_iff' := by
        intro P Q
        show x0 ≤ x0 ↔ P ≤ Q
        rw [uP P, uP Q]
        exact iff_of_true le_rfl le_rfl }⟩
  · haveI : Nonempty α := ⟨a0⟩
    haveI : Infinite {p : ℕ | p.Prime} := Nat.infinite_setOf_prime.to_subtype
    let l := s.toFinset.toList
    let e := Infinite.natEmbedding {p : ℕ | p.Prime}
    let ι : α → ℕ := fun a => (e (l.idxOf a)).val
    have hι : Set.InjOn ι {a | a ∈ s} := by
      intro a ha b hb h
      have h' := e.injective (Subtype.ext h)
      exact (List.idxOf_inj (by simpa [l] using ha)).mp h'
    have hprime : ∀ a, (ι a).Prime := fun a => (e (l.idxOf a)).property
    obtain ⟨φ⟩ := multisetPartition_map_iso s ι hι
    have hpos : 0 < (s.map ι).prod :=
      Nat.pos_of_ne_zero (Multiset.prod_ne_zero (fun h => by
        obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp h
        exact Nat.not_prime_zero (ha ▸ hprime a)))
    have hpf : (((s.map ι).prod).primeFactorsList : Multiset ℕ) = s.map ι := by
      have := pfm_prod_of_primes (s.map ι) (fun p hp => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
        exact hprime a)
      exact this
    refine ⟨ι, hι, hprime, (s.map ι).prod, hpos, hpf, ?_⟩
    have ψ := (factorizationPartitionIso hpos).symm
    rw [hpf] at ψ
    exact ⟨φ.trans ψ⟩

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## The readable form of Theorem 1.1: permutations of the primes preserving exponents

`AutFromPrimes n` only asks for maps `f, g : ℕ → ℕ` with `primeMap g ∘ primeMap f = id` on the
divisors of `n` (and back) and `primeMap f n = n`. Here: such an `f` permutes the primes of `n`
and preserves their exponents (`perm_of_autFromPrimes_data`), so `AutFromPrimes n` is
equivalent to `AutFromPrimePerm n` (`autFromPrimes_iff_perm`): every automorphism replaces each
factor `d` of a factorization by `primeMap σ d` (`σ` extended multiplicatively) for a permutation
`σ` of `ℕ` that permutes the primes of `n`, preserves their exponents and fixes everything
else. -/

/-! ## The automorphism group as a group of permutations of the primes

`ExpPerm n` is the subgroup of `Equiv.Perm ℕ` of permutations that permute the primes of `n`
preserving exponents and fix everything else; `expPermAut` sends it to automorphisms,
multiplicatively (`expPermAut_mul`, `expPermAut_one`). It is injective once `Ω(n) ≥ 3`
(faithfulness) and surjective exactly when `n` is not exceptional (Theorem 1.1(b)). -/

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## Intervals (ANS-257)

New material: upper intervals `[x, 1̂]` (theorem 1 of ANS-257), lower intervals of two-block
elements (the two-block case of the corollary of theorem 2), and an interval of `V_(2,2,1)` that is
not isomorphic to any lower interval (proposition 3). -/

section intervals

variable {α : Type*}

theorem sum_ne_zero_of_ne_zero {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0) (hne : P ≠ 0) :
    P.sum ≠ 0 := by
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hne
  intro h
  apply hP B hB
  apply Multiset.le_zero.mp
  rw [← h]
  exact Multiset.le_sum_of_mem hB

theorem eq_zero_of_sum_eq_zero {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0)
    (h : P.sum = 0) : P = 0 := by
  by_contra hne
  exact sum_ne_zero_of_ne_zero hP hne h

theorem le_of_mem_blocks {s : Multiset α} (P : MultisetPartition s) {B : Multiset α}
    (hB : B ∈ P.blocks) : B ≤ s := by
  rw [← P.sum_blocks]
  exact Multiset.le_sum_of_mem hB

theorem card_le_card_sum {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0) :
    P.card ≤ P.sum.card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    have h1 : 0 < B.card := Multiset.card_pos.mpr (hP B (by simp))
    have h2 := ih (fun C hC => hP C (by simp [hC]))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
    omega

/-- `V_s` is finite. -/
instance multisetPartition_finite (s : Multiset α) : Finite (MultisetPartition s) := by
  classical
  let M : Multiset (Multiset α) := s.card • s.powerset
  have hle : ∀ P : MultisetPartition s, P.blocks ∈ M.powerset := by
    intro P
    rw [Multiset.mem_powerset, Multiset.le_iff_count]
    intro B
    by_cases hB : B ∈ P.blocks
    · have h1 : P.blocks.count B ≤ P.blocks.card := Multiset.count_le_card B P.blocks
      have h2 : P.blocks.card ≤ s.card := by
        have := card_le_card_sum P.blocks_ne_zero
        rwa [P.sum_blocks] at this
      have h3 : 0 < s.powerset.count B :=
        Multiset.count_pos.mpr (Multiset.mem_powerset.mpr (le_of_mem_blocks P hB))
      simp only [M, Multiset.count_nsmul]
      nlinarith
    · rw [Multiset.count_eq_zero.mpr hB]
      exact Nat.zero_le _
  have hfin : Finite {b : Multiset (Multiset α) | b ∈ M.powerset} :=
    (Multiset.finite_toSet _).to_subtype
  exact Finite.of_injective
    (fun P : MultisetPartition s =>
      (⟨P.blocks, hle P⟩ : {b : Multiset (Multiset α) | b ∈ M.powerset}))
    (fun P Q h => MultisetPartition.ext (congrArg Subtype.val h))

/-! ### (I1) The standard map onto an upper interval -/

/-- The standard map `V(x.blocks) → [x, 1̂]`: a partition of the blocks of `x` (the blocks are the
colours) is sent to the partition whose blocks are the unions of the groups. -/
def upFun {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    MultisetPartition s where
  blocks := P.blocks.map Multiset.sum
  sum_blocks := by rw [← sum_sum_gen, P.sum_blocks, x.sum_blocks]
  blocks_ne_zero := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
    refine sum_ne_zero_of_ne_zero (fun D hD => x.blocks_ne_zero D ?_) (P.blocks_ne_zero C hC)
    rw [← P.sum_blocks]
    exact mem_sum_of_mem hC hD

theorem le_upFun {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    x ≤ upFun x P :=
  ⟨P.blocks, P.sum_blocks, rfl⟩

/-- (I1) The standard map `V(x.blocks) →o [x, 1̂]`. -/
def upMap {s : Multiset α} (x : MultisetPartition s) : MultisetPartition x.blocks →o Set.Ici x where
  toFun P := ⟨upFun x P, le_upFun x P⟩
  monotone' := by
    intro P Q h
    obtain ⟨b, hb, hb'⟩ := h
    show PRefines (P.blocks.map Multiset.sum) (Q.blocks.map Multiset.sum)
    refine ⟨b.map (Multiset.map Multiset.sum), ?_, ?_⟩
    · rw [psum_map_map, hb]
    · rw [← hb', Multiset.map_map, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro D _
      exact (sum_sum_gen D).symm

theorem upMap_blocks {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    (upMap x P).1.blocks = P.blocks.map Multiset.sum := rfl

/-- (I1) The standard map is surjective. -/
theorem upMap_surjective {s : Multiset α} (x : MultisetPartition s) :
    Function.Surjective (upMap x) := by
  rintro ⟨z, hz⟩
  have hz' : PRefines x.blocks z.blocks := hz
  obtain ⟨b, hb, hb'⟩ := hz'
  refine ⟨⟨b, hb, ?_⟩, ?_⟩
  · intro D hD h0
    apply z.blocks_ne_zero D.sum
    · rw [← hb']
      exact Multiset.mem_map_of_mem _ hD
    · rw [h0]
      simp
  · apply Subtype.ext
    apply MultisetPartition.ext
    exact hb'

theorem lift_grouping {β γ : Type*} (f : β → γ) (c : Multiset (Multiset γ)) :
    ∀ (P : Multiset β), P.map f = c.sum →
      ∃ d : Multiset (Multiset β), d.sum = P ∧ d.map (Multiset.map f) = c := by
  induction c using Multiset.induction_on with
  | empty =>
    intro P h
    simp only [Multiset.sum_zero, Multiset.map_eq_zero] at h
    exact ⟨0, by simp [h], by simp⟩
  | cons a c ih =>
    intro P h
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen f P a c.sum (by simpa using h)
    obtain ⟨d, hd, hd'⟩ := ih v hv
    exact ⟨u ::ₘ d, by simp [hd], by simp [hd', hu]⟩

/-- If the standard map is injective, it reflects the order. -/
theorem upMap_le_of_injective {s : Multiset α} (x : MultisetPartition s)
    (hinj : Function.Injective (upMap x)) {P Q : MultisetPartition x.blocks}
    (h : upMap x P ≤ upMap x Q) : P ≤ Q := by
  have h' : PRefines (P.blocks.map Multiset.sum) (Q.blocks.map Multiset.sum) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨d, hd, hd'⟩ := lift_grouping Multiset.sum c P.blocks hc.symm
  have hne : ∀ D ∈ d.map Multiset.sum, D ≠ 0 := by
    intro D hD h0
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
    apply (upMap x Q).1.blocks_ne_zero (E.map Multiset.sum).sum
    · rw [upMap_blocks, ← hc', ← hd']
      exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hE)
    · rw [← sum_sum_gen, h0]
      simp
  let P' : MultisetPartition x.blocks :=
    ⟨d.map Multiset.sum, by rw [← sum_sum_gen, hd, P.sum_blocks], hne⟩
  have hPP' : P ≤ P' := ⟨d, hd, rfl⟩
  have hP'Q : upMap x P' = upMap x Q := by
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [upMap_blocks, upMap_blocks, ← hc', ← hd', Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro D _
    exact sum_sum_gen D
  rw [← hinj hP'Q]
  exact hPP'

/-- If the standard map is injective, it is an order isomorphism `V(x.blocks) ≃o [x, 1̂]`. -/
noncomputable def upIsoOfInjective {s : Multiset α} (x : MultisetPartition s)
    (hinj : Function.Injective (upMap x)) : MultisetPartition x.blocks ≃o Set.Ici x :=
  { Equiv.ofBijective (upMap x) ⟨hinj, upMap_surjective x⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨upMap_le_of_injective x hinj, fun h => (upMap x).monotone h⟩ }

/-! ### (I2) Theorem 1: free ⇔ injective ⇔ order isomorphic -/

/-- ANS-257 §1: the multiset `W` of blocks is *free* if there are no nonempty sub-multisets
`S, T ≤ W` without a common element, with equal sums, and with `S + T ≠ W`. -/
def Free (W : Multiset (Multiset α)) : Prop :=
  ∀ S T : Multiset (Multiset α), S ≤ W → T ≤ W → (∀ B ∈ S, B ∉ T) → S ≠ 0 → T ≠ 0 →
    S.sum = T.sum → S + T = W

theorem add_le_of_disjoint {β : Type*} {S T W : Multiset β} (hS : S ≤ W) (hT : T ≤ W)
    (hd : ∀ B ∈ S, B ∉ T) : S + T ≤ W := by
  classical
  rw [Multiset.le_iff_count] at hS hT ⊢
  intro B
  rw [Multiset.count_add]
  by_cases hB : B ∈ S
  · rw [Multiset.count_eq_zero.mpr (hd B hB), add_zero]
    exact hS B
  · rw [Multiset.count_eq_zero.mpr hB, zero_add]
    exact hT B

/-- `¬ free ⇒` the standard map is not injective. -/
theorem not_injective_of_not_free {s : Multiset α} (x : MultisetPartition s)
    (h : ¬ Free x.blocks) : ¬ Function.Injective (upMap x) := by
  classical
  intro hinj
  apply h
  intro S T hS hT hd hS0 hT0 hsum
  by_contra hne
  have hST := add_le_of_disjoint hS hT hd
  obtain ⟨R, hW⟩ := Multiset.le_iff_exists_add.mp hST
  have hR0 : R ≠ 0 := by
    intro h0
    apply hne
    rw [hW, h0, add_zero]
  let P1 : MultisetPartition x.blocks :=
    ⟨{S, T + R}, by rw [hW]; simp [add_assoc], by
      intro B hB
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact hS0
      · simp [hT0]⟩
  let P2 : MultisetPartition x.blocks :=
    ⟨{S + R, T}, by rw [hW]; simp only [Multiset.insert_eq_cons, Multiset.sum_cons,
        Multiset.sum_singleton]; abel, by
      intro B hB
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · simp [hS0]
      · exact hT0⟩
  have heq : upMap x P1 = upMap x P2 := by
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [upMap_blocks, upMap_blocks]
    show Multiset.map Multiset.sum {S, T + R} = Multiset.map Multiset.sum {S + R, T}
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_add, hsum]
    exact Multiset.cons_swap _ _ _
  have h12 := congrArg MultisetPartition.blocks (hinj heq)
  have hmem : S ∈ P2.blocks := by
    rw [← h12]
    simp [P1]
  simp only [P2, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h1
  · apply hR0
    have := congrArg Multiset.card h1
    simp only [Multiset.card_add] at this
    exact Multiset.card_eq_zero.mp (by omega)
  · obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hS0
    exact hd B hB (h1 ▸ hB)

theorem eq_of_map_eq_of_pairs {β γ : Type*} (f : β → γ) (P : Multiset β) :
    ∀ Q : Multiset β, (∀ a ∈ P, ∀ b ∈ Q, f a = f b → a = b) → P.map f = Q.map f → P = Q := by
  classical
  induction P using Multiset.induction_on with
  | empty =>
    intro Q _ h
    exact (Multiset.map_eq_zero.mp h.symm).symm
  | cons a P ih =>
    intro Q hp h
    have ha : f a ∈ Q.map f := by rw [← h]; simp
    obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp ha
    have hab : a = b := hp a (by simp) b hb hfb.symm
    subst hab
    rw [← Multiset.cons_erase hb] at h ⊢
    simp only [Multiset.map_cons, Multiset.cons_inj_right] at h
    rw [ih (Q.erase a) (fun a' ha' b' hb' => hp a' (by simp [ha']) b'
      (Multiset.mem_of_mem_erase hb')) h]

/-- The key step of theorem 1: in a free `W` of nonzero blocks, two different sub-multisets with
equal sums are complementary and have no common element. -/
theorem free_pair {W A B : Multiset (Multiset α)} (hW : Free W) (hW0 : ∀ D ∈ W, D ≠ 0)
    (hA : A ≤ W) (hB : B ≤ W) (hAB : A ≠ B) (hs : A.sum = B.sum) :
    W = A + B ∧ ∀ D ∈ A, D ∉ B := by
  classical
  set C := A ∩ B with hC
  have hCA : C ≤ A := Multiset.inter_le_left
  have hCB : C ≤ B := Multiset.inter_le_right
  obtain ⟨S, hAS⟩ := Multiset.le_iff_exists_add.mp hCA
  obtain ⟨T, hBT⟩ := Multiset.le_iff_exists_add.mp hCB
  -- `A = C + S`, `B = C + T`
  have hdisj : ∀ D ∈ S, D ∉ T := by
    intro D hDS hDT
    have h1 := Multiset.count_pos.mpr hDS
    have h2 := Multiset.count_pos.mpr hDT
    have e1 := congrArg (Multiset.count D) hAS
    have e2 := congrArg (Multiset.count D) hBT
    have e3 := Multiset.count_inter D A B
    rw [← hC] at e3
    rw [Multiset.count_add] at e1 e2
    omega
  have memW : ∀ {X : Multiset (Multiset α)} {D : Multiset α}, X ≤ W → D ∈ X → D ≠ 0 :=
    fun hX hD => hW0 _ (Multiset.mem_of_le hX hD)
  have hS0 : S ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hAS
    apply hAB
    have hsT : T.sum = 0 := by
      have := congrArg Multiset.sum hBT
      rw [Multiset.sum_add, ← hAS, ← hs] at this
      exact (add_eq_left.mp this.symm)
    have hT0 : T = 0 := eq_zero_of_sum_eq_zero
      (fun D hD => memW hB (by rw [hBT]; exact Multiset.mem_add.mpr (Or.inr hD))) hsT
    rw [hBT, hT0, add_zero, hAS]
  have hT0 : T ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hBT
    apply hAB
    have hsS : S.sum = 0 := by
      have := congrArg Multiset.sum hAS
      rw [Multiset.sum_add, ← hBT, hs] at this
      exact (add_eq_left.mp this.symm)
    have hS0' : S = 0 := eq_zero_of_sum_eq_zero
      (fun D hD => memW hA (by rw [hAS]; exact Multiset.mem_add.mpr (Or.inr hD))) hsS
    rw [hAS, hS0', add_zero, hBT]
  have hsST : S.sum = T.sum := by
    have := hs
    rw [hAS, hBT, Multiset.sum_add, Multiset.sum_add] at this
    exact add_left_cancel this
  have hSW : S ≤ W := le_trans (by rw [hAS]; exact Multiset.le_add_left _ _) hA
  have hTW : T ≤ W := le_trans (by rw [hBT]; exact Multiset.le_add_left _ _) hB
  have hfree := hW S T hSW hTW hdisj hS0 hT0 hsST
  have hCT : C ≤ T := by
    have h1 : C + S ≤ T + S := by rw [← hAS, add_comm T, hfree]; exact hA
    exact (add_le_add_iff_right S).mp h1
  have hCS : C ≤ S := by
    have h1 : C + T ≤ S + T := by rw [← hBT, hfree]; exact hB
    exact (add_le_add_iff_right T).mp h1
  have hC0 : C = 0 := by
    by_contra hne
    obtain ⟨D, hD⟩ := Multiset.exists_mem_of_ne_zero hne
    exact hdisj D (Multiset.mem_of_le hCS hD) (Multiset.mem_of_le hCT hD)
  rw [hC0, zero_add] at hAS hBT
  subst hAS hBT
  exact ⟨hfree.symm, hdisj⟩

/-- Free `⇒` the standard map is injective. -/
theorem upMap_injective_of_free {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks) :
    Function.Injective (upMap x) := by
  classical
  intro P Q hPQ
  have hmap : P.blocks.map Multiset.sum = Q.blocks.map Multiset.sum := by
    have := congrArg (fun z : Set.Ici x => z.1.blocks) hPQ
    simpa only [upMap_blocks] using this
  by_contra hne
  have hne' : P.blocks ≠ Q.blocks := fun h => hne (MultisetPartition.ext h)
  -- two different blocks with the same sum
  obtain ⟨A, hA, B, hB, hsAB, hAB⟩ : ∃ A ∈ P.blocks, ∃ B ∈ Q.blocks, A.sum = B.sum ∧ A ≠ B := by
    by_contra hcon
    push Not at hcon
    exact hne' (eq_of_map_eq_of_pairs Multiset.sum P.blocks Q.blocks hcon hmap)
  have hW0 : ∀ D ∈ x.blocks, D ≠ 0 := x.blocks_ne_zero
  have hAW : A ≤ x.blocks := le_of_mem_blocks P hA
  have hBW : B ≤ x.blocks := le_of_mem_blocks Q hB
  obtain ⟨hWAB, hdAB⟩ := free_pair hx hW0 hAW hBW hAB hsAB
  -- the rests
  set P' := P.blocks.erase A with hP'
  set Q' := Q.blocks.erase B with hQ'
  have ePA : P.blocks = A ::ₘ P' := (Multiset.cons_erase hA).symm
  have eQB : Q.blocks = B ::ₘ Q' := (Multiset.cons_erase hB).symm
  have hP'sum : P'.sum = B := by
    have h1 := P.sum_blocks
    rw [ePA, Multiset.sum_cons, hWAB] at h1
    exact add_left_cancel h1
  have hQ'sum : Q'.sum = A := by
    have h1 := Q.sum_blocks
    rw [eQB, Multiset.sum_cons, hWAB, add_comm A B] at h1
    exact add_left_cancel h1
  have hmap' : P'.map Multiset.sum = Q'.map Multiset.sum := by
    rw [ePA, eQB, Multiset.map_cons, Multiset.map_cons, hsAB] at hmap
    exact (Multiset.cons_inj_right _).mp hmap
  have hP'0 : ∀ D ∈ P', D ≠ 0 := fun D hD => P.blocks_ne_zero D (Multiset.mem_of_mem_erase hD)
  have hQ'0 : ∀ D ∈ Q', D ≠ 0 := fun D hD => Q.blocks_ne_zero D (Multiset.mem_of_mem_erase hD)
  have hB0 : B ≠ 0 := Q.blocks_ne_zero B hB
  have hA0 : A ≠ 0 := P.blocks_ne_zero A hA
  have hP'ne : P' ≠ 0 := by
    intro h0
    rw [h0, Multiset.sum_zero] at hP'sum
    exact hB0 hP'sum.symm
  obtain ⟨A', hA'⟩ := Multiset.exists_mem_of_ne_zero hP'ne
  have hA's : A'.sum ∈ Q'.map Multiset.sum := by
    rw [← hmap']
    exact Multiset.mem_map_of_mem _ hA'
  obtain ⟨B', hB', hsB'⟩ := Multiset.mem_map.mp hA's
  have hA'B : A' ≤ B := by rw [← hP'sum]; exact Multiset.le_sum_of_mem hA'
  have hB'A : B' ≤ A := by rw [← hQ'sum]; exact Multiset.le_sum_of_mem hB'
  have hdisj : ∀ D ∈ A', D ∉ B' := by
    intro D hD hD'
    exact hdAB D (Multiset.mem_of_le hB'A hD') (Multiset.mem_of_le hA'B hD)
  have hA'0 : A' ≠ 0 := hP'0 A' hA'
  have hB'0 : B' ≠ 0 := hQ'0 B' hB'
  have hW' := hx A' B' (le_trans hA'B (by rw [hWAB]; exact Multiset.le_add_left _ _))
    (le_trans hB'A (by rw [hWAB]; exact Multiset.le_add_right _ _)) hdisj hA'0 hB'0 hsB'.symm
  have hcard := congrArg Multiset.card hW'
  rw [hWAB, Multiset.card_add, Multiset.card_add] at hcard
  have c1 := Multiset.card_le_card hA'B
  have c2 := Multiset.card_le_card hB'A
  have eA' : A' = B := Multiset.eq_of_le_of_card_le hA'B (by omega)
  have eB' : B' = A := Multiset.eq_of_le_of_card_le hB'A (by omega)
  -- the rests are single blocks
  have hP'one : P' = {B} := by
    have e := (Multiset.cons_erase hA').symm
    rw [eA'] at e
    have hs := congrArg Multiset.sum e
    rw [Multiset.sum_cons, hP'sum] at hs
    have h0 : (P'.erase B).sum = 0 := (add_eq_left.mp hs.symm)
    have h00 := eq_zero_of_sum_eq_zero
      (fun D hD => hP'0 D (Multiset.mem_of_mem_erase hD)) h0
    rw [e, h00]
    rfl
  have hQ'one : Q' = {A} := by
    have e := (Multiset.cons_erase hB').symm
    rw [eB'] at e
    have hs := congrArg Multiset.sum e
    rw [Multiset.sum_cons, hQ'sum] at hs
    have h0 : (Q'.erase A).sum = 0 := (add_eq_left.mp hs.symm)
    have h00 := eq_zero_of_sum_eq_zero
      (fun D hD => hQ'0 D (Multiset.mem_of_mem_erase hD)) h0
    rw [e, h00]
    rfl
  apply hne'
  rw [ePA, eQB, hP'one, hQ'one]
  exact Multiset.cons_swap _ _ _

/-- (I2) Theorem 1 of ANS-257: for `x ∈ V_s`, the following are equivalent:
the blocks of `x` are free; the standard map `V(x.blocks) → [x, 1̂]` is injective;
`V(x.blocks)` and `[x, 1̂]` are (abstractly) order isomorphic. -/
theorem upper_interval_tfae {s : Multiset α} (x : MultisetPartition s) :
    List.TFAE [Free x.blocks, Function.Injective (upMap x),
      Nonempty (MultisetPartition x.blocks ≃o Set.Ici x)] := by
  tfae_have 1 → 2 := upMap_injective_of_free x
  tfae_have 2 → 1 := fun h => by
    by_contra hf
    exact not_injective_of_not_free x hf h
  tfae_have 2 → 3 := fun h => ⟨upIsoOfInjective x h⟩
  tfae_have 3 → 2 := fun ⟨e⟩ =>
    (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr (upMap_surjective x)
  tfae_finish

/-- (I2) For free blocks, `V(x.blocks) ≃o [x, 1̂]` by the standard map. -/
noncomputable def upIso {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks) :
    MultisetPartition x.blocks ≃o Set.Ici x :=
  upIsoOfInjective x (upMap_injective_of_free x hx)

theorem upIso_apply {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks)
    (P : MultisetPartition x.blocks) : (upIso x hx P).1.blocks = P.blocks.map Multiset.sum := rfl

/-! ### Consequences of theorem 1: sizes and general intervals -/

theorem card_lt_of_surjective_not_injective {β γ : Type*} [Finite β] (f : β → γ)
    (hs : Function.Surjective f) (hi : ¬ Function.Injective f) : Nat.card γ < Nat.card β := by
  have : Finite γ := Finite.of_surjective f hs
  rcases lt_or_eq_of_le (Nat.card_le_card_of_surjective f hs) with h | h
  · exact h
  · exfalso
    obtain ⟨e⟩ := Finite.card_eq.mp h.symm
    exact hi ((Finite.injective_iff_surjective_of_equiv e).mpr hs)

/-- `|[x, 1̂]| ≤ |V(x.blocks)|`, with equality exactly when the blocks of `x` are free. -/
theorem card_Ici_le {s : Multiset α} (x : MultisetPartition s) :
    Nat.card (Set.Ici x) ≤ Nat.card (MultisetPartition x.blocks) ∧
      (Nat.card (Set.Ici x) = Nat.card (MultisetPartition x.blocks) ↔ Free x.blocks) := by
  refine ⟨Nat.card_le_card_of_surjective _ (upMap_surjective x), ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hf
    have := card_lt_of_surjective_not_injective _ (upMap_surjective x)
      (not_injective_of_not_free x hf)
    omega
  · exact (Nat.card_congr (upIso x h).toEquiv).symm

/-- For free blocks every interval `[x, y]` is a lower interval of `V(x.blocks)`:
`[x, y] ≃o [0̂, P]` with `P` the preimage of `y` under the standard map. -/
noncomputable def iccIsoOfFree {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks)
    (y : MultisetPartition s) (hy : y ∈ Set.Ici x) :
    Set.Icc x y ≃o Set.Iic ((upIso x hx).symm ⟨y, hy⟩) where
  toFun r := ⟨(upIso x hx).symm ⟨r.1, r.2.1⟩, (upIso x hx).symm.monotone r.2.2⟩
  invFun q := ⟨(upIso x hx q.1).1, (upIso x hx q.1).2, by
    have h := (upIso x hx).monotone q.2
    rw [OrderIso.apply_symm_apply] at h
    exact h⟩
  left_inv r := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    exact (congrArg (upIso x hx).symm (Subtype.coe_eta _ _)).trans
      ((upIso x hx).symm_apply_apply q.1)
  map_rel_iff' := by
    intro r r'
    change (upIso x hx).symm ⟨r.1, r.2.1⟩ ≤ (upIso x hx).symm ⟨r'.1, r'.2.1⟩ ↔ r ≤ r'
    rw [OrderIso.le_iff_le]
    rfl

/-! ### (I3) Lower intervals of two-block elements -/

/-- The standard map `V_A × V_B → [0̂, x]` for `x = {A, B}`: `(P, Q) ↦ P ⊎ Q`. -/
def downFun {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) : MultisetPartition s where
  blocks := p.1.blocks + p.2.blocks
  sum_blocks := by
    rw [Multiset.sum_add, p.1.sum_blocks, p.2.sum_blocks, ← x.sum_blocks, hx]
    simp
  blocks_ne_zero := by
    intro D hD
    rcases Multiset.mem_add.mp hD with h | h
    · exact p.1.blocks_ne_zero D h
    · exact p.2.blocks_ne_zero D h

theorem downFun_le {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) : downFun x hx p ≤ x := by
  show PRefines (p.1.blocks + p.2.blocks) x.blocks
  refine ⟨{p.1.blocks, p.2.blocks}, by simp, ?_⟩
  rw [hx]
  simp [p.1.sum_blocks, p.2.sum_blocks]

/-- (I3) The standard map `V_A × V_B →o [0̂, x]`. -/
def downMap {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    MultisetPartition A × MultisetPartition B →o Set.Iic x where
  toFun p := ⟨downFun x hx p, downFun_le x hx p⟩
  monotone' := by
    rintro ⟨P, Q⟩ ⟨P', Q'⟩ ⟨h1, h2⟩
    obtain ⟨b1, hb1, hb1'⟩ := h1
    obtain ⟨b2, hb2, hb2'⟩ := h2
    show PRefines (P.blocks + Q.blocks) (P'.blocks + Q'.blocks)
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2], by rw [Multiset.map_add, hb1', hb2']⟩

theorem downMap_blocks {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) :
    (downMap x hx p).1.blocks = p.1.blocks + p.2.blocks := rfl

/-- (I3) The standard map onto a lower interval is surjective (no condition on `A, B`). -/
theorem downMap_surjective {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    Function.Surjective (downMap x hx) := by
  rintro ⟨z, hz⟩
  have hz' : PRefines z.blocks x.blocks := hz
  obtain ⟨b, hb, hb'⟩ := hz'
  rw [hx, Multiset.insert_eq_cons, ← Multiset.singleton_add] at hb'
  obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen Multiset.sum b {A} {B} hb'
  obtain ⟨P0, rfl, hP0⟩ := Multiset.map_eq_singleton.mp hu
  obtain ⟨Q0, rfl, hQ0⟩ := Multiset.map_eq_singleton.mp hv
  have hz0 : ∀ D ∈ P0 + Q0, D ≠ 0 := by
    intro D hD
    apply z.blocks_ne_zero
    rw [← hb]
    simpa using hD
  refine ⟨(⟨P0, hP0, fun D hD => hz0 D (Multiset.mem_add.mpr (Or.inl hD))⟩,
    ⟨Q0, hQ0, fun D hD => hz0 D (Multiset.mem_add.mpr (Or.inr hD))⟩), ?_⟩
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [downMap_blocks, ← hb]
  simp

/-- The counting lemma behind (I3): if `|A ∩ B| ≤ 1`, the blocks inside `A` are determined by the
union `P + Q` together with their total. -/
theorem split_unique [DecidableEq α] {A B : Multiset α} (hAB : (A ∩ B).card ≤ 1)
    {P Q U V : Multiset (Multiset α)} (hP : ∀ E ∈ P, E ≤ A) (hU : ∀ E ∈ U, E ≤ A)
    (hQ : ∀ E ∈ Q, E ≤ B) (hV : ∀ E ∈ V, E ≤ B) (hP0 : ∀ E ∈ P, E ≠ 0)
    (hU0 : ∀ E ∈ U, E ≠ 0) (h : U + V = P + Q) (hs : U.sum = P.sum) : U = P := by
  set E0 := A ∩ B with hE0
  have hcount : ∀ E, E ≠ E0 → U.count E = P.count E := by
    intro E hE
    have hc := congrArg (Multiset.count E) h
    simp only [Multiset.count_add] at hc
    by_cases hEA : E ≤ A
    · by_cases hEB : E ≤ B
      · have hle : E ≤ E0 := Multiset.le_inter hEA hEB
        by_cases hE00 : E = 0
        · rw [Multiset.count_eq_zero.mpr (fun hm => hU0 E hm hE00),
            Multiset.count_eq_zero.mpr (fun hm => hP0 E hm hE00)]
        · exfalso
          apply hE
          apply Multiset.eq_of_le_of_card_le hle
          have := Multiset.card_pos.mpr hE00
          omega
      · rw [Multiset.count_eq_zero.mpr (fun hm => hEB (hV E hm)),
          Multiset.count_eq_zero.mpr (fun hm => hEB (hQ E hm))] at hc
        omega
    · rw [Multiset.count_eq_zero.mpr (fun hm => hEA (hU E hm)),
        Multiset.count_eq_zero.mpr (fun hm => hEA (hP E hm))]
  have hF : U.filter (fun E => ¬ E = E0) = P.filter (fun E => ¬ E = E0) := by
    ext E
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hE : E = E0
    · simp [hE]
    · simp [hE, hcount E hE]
  have dU := Multiset.filter_add_not (fun E => E = E0) U
  have dP := Multiset.filter_add_not (fun E => E = E0) P
  rw [Multiset.filter_eq'] at dU dP
  have hk : U.count E0 = P.count E0 := by
    have hs' := hs
    rw [← dU, ← dP, Multiset.sum_add, Multiset.sum_add, hF] at hs'
    have hc := congrArg Multiset.card hs'
    simp only [Multiset.card_add, Multiset.sum_replicate, Multiset.card_nsmul] at hc
    by_cases hE00 : E0 = 0
    · rw [Multiset.count_eq_zero.mpr (fun hm => hU0 E0 hm hE00),
        Multiset.count_eq_zero.mpr (fun hm => hP0 E0 hm hE00)]
    · have hpos := Multiset.card_pos.mpr hE00
      have : U.count E0 * E0.card = P.count E0 * E0.card := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [← dU, ← dP, hk, hF]

/-- (I3) If `|A ∩ B| ≤ 1`, the standard map is injective. -/
theorem downMap_injective [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1) : Function.Injective (downMap x hx) := by
  rintro ⟨P, Q⟩ ⟨P', Q'⟩ h
  have h' : P.blocks + Q.blocks = P'.blocks + Q'.blocks := by
    have := congrArg (fun z : Set.Iic x => z.1.blocks) h
    simpa only [downMap_blocks] using this
  have e1 : P'.blocks = P.blocks :=
    split_unique hAB (fun E hE => le_of_mem_blocks P hE) (fun E hE => le_of_mem_blocks P' hE)
      (fun E hE => le_of_mem_blocks Q hE) (fun E hE => le_of_mem_blocks Q' hE)
      P.blocks_ne_zero P'.blocks_ne_zero h'.symm (by rw [P.sum_blocks, P'.sum_blocks])
  have e2 : Q'.blocks = Q.blocks := by
    rw [e1] at h'
    exact (add_left_cancel h').symm
  rw [Prod.mk.injEq]
  exact ⟨(MultisetPartition.ext e1).symm, (MultisetPartition.ext e2).symm⟩

/-- (I3) If `|A ∩ B| ≤ 1`, the standard map reflects the order. -/
theorem downMap_le_of_inter [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1)
    {p p' : MultisetPartition A × MultisetPartition B} (h : downMap x hx p ≤ downMap x hx p') :
    p ≤ p' := by
  obtain ⟨P, Q⟩ := p
  obtain ⟨P', Q'⟩ := p'
  have h' : PRefines (P.blocks + Q.blocks) (P'.blocks + Q'.blocks) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨c1, c2, rfl, h1, h2⟩ := map_split_gen Multiset.sum c P'.blocks Q'.blocks hc'
  have hUV : c1.sum + c2.sum = P.blocks + Q.blocks := by rw [← Multiset.sum_add, hc]
  have hU : ∀ E ∈ c1.sum, E ≤ A := by
    intro E hE
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
    have hG' : G.sum ∈ P'.blocks := by rw [← h1]; exact Multiset.mem_map_of_mem _ hG
    exact le_trans (Multiset.le_sum_of_mem hEG) (le_of_mem_blocks P' hG')
  have hV : ∀ E ∈ c2.sum, E ≤ B := by
    intro E hE
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
    have hG' : G.sum ∈ Q'.blocks := by rw [← h2]; exact Multiset.mem_map_of_mem _ hG
    exact le_trans (Multiset.le_sum_of_mem hEG) (le_of_mem_blocks Q' hG')
  have hU0 : ∀ E ∈ c1.sum, E ≠ 0 := by
    intro E hE
    have : E ∈ P.blocks + Q.blocks := by rw [← hUV]; exact Multiset.mem_add.mpr (Or.inl hE)
    rcases Multiset.mem_add.mp this with h | h
    · exact P.blocks_ne_zero E h
    · exact Q.blocks_ne_zero E h
  have hs : c1.sum.sum = P.blocks.sum := by
    rw [sum_sum_gen, h1, P'.sum_blocks, P.sum_blocks]
  have e1 : c1.sum = P.blocks :=
    split_unique hAB (fun E hE => le_of_mem_blocks P hE) hU
      (fun E hE => le_of_mem_blocks Q hE) hV P.blocks_ne_zero hU0 hUV hs
  have e2 : c2.sum = Q.blocks := by
    rw [e1] at hUV
    exact add_left_cancel hUV
  exact ⟨⟨c1, e1, h1⟩, ⟨c2, e2, h2⟩⟩

/-- (I3) If `|A ∩ B| ≤ 1`, then `V_A × V_B ≃o [0̂, x]` by the standard map. -/
noncomputable def downIso [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1) :
    MultisetPartition A × MultisetPartition B ≃o Set.Iic x :=
  { Equiv.ofBijective (downMap x hx) ⟨downMap_injective x hx hAB, downMap_surjective x hx⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨downMap_le_of_inter x hx hAB, fun h => (downMap x hx).monotone h⟩ }

/-- The partition of a multiset into singletons. -/
def singletons {β : Type*} (M : Multiset β) : Multiset (Multiset β) := M.map (fun a => {a})

theorem sum_singletons {β : Type*} (M : Multiset β) : (singletons M).sum = M :=
  Multiset.sum_map_singleton M

theorem singletons_ne_zero {β : Type*} (M : Multiset β) : ∀ E ∈ singletons M, E ≠ 0 := by
  intro E hE
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hE
  exact Multiset.singleton_ne_zero a

/-- (I3, converse) If `|A ∩ B| ≥ 2`, the standard map is not injective. -/
theorem downMap_not_injective [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : 2 ≤ (A ∩ B).card) : ¬ Function.Injective (downMap x hx) := by
  intro hinj
  have hpos : 0 < (Multiset.powersetCard 2 (A ∩ B)).card := by
    rw [Multiset.card_powersetCard]
    exact Nat.choose_pos hAB
  obtain ⟨C, hC⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨hCle, hC2⟩ := Multiset.mem_powersetCard.mp hC
  have hCA : C ≤ A := le_trans hCle Multiset.inter_le_left
  have hCB : C ≤ B := le_trans hCle Multiset.inter_le_right
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0] at hC2
    simp at hC2
  have hnz : ∀ M : Multiset α, ∀ E ∈ C ::ₘ singletons M, E ≠ 0 := by
    intro M E hE
    rcases Multiset.mem_cons.mp hE with rfl | h
    · exact hC0
    · exact singletons_ne_zero M E h
  let P1 : MultisetPartition A := ⟨C ::ₘ singletons (A - C), by
    rw [Multiset.sum_cons, sum_singletons, add_tsub_cancel_of_le hCA], hnz _⟩
  let Q1 : MultisetPartition B := ⟨singletons B, sum_singletons B, singletons_ne_zero B⟩
  let P2 : MultisetPartition A := ⟨singletons A, sum_singletons A, singletons_ne_zero A⟩
  let Q2 : MultisetPartition B := ⟨C ::ₘ singletons (B - C), by
    rw [Multiset.sum_cons, sum_singletons, add_tsub_cancel_of_le hCB], hnz _⟩
  have hsA : singletons A = singletons (A - C) + singletons C := by
    conv_lhs => rw [← tsub_add_cancel_of_le hCA]
    exact Multiset.map_add _ _ _
  have hsB : singletons B = singletons (B - C) + singletons C := by
    conv_lhs => rw [← tsub_add_cancel_of_le hCB]
    exact Multiset.map_add _ _ _
  have heq : downMap x hx (P1, Q1) = downMap x hx (P2, Q2) := by
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [downMap_blocks, downMap_blocks]
    show C ::ₘ singletons (A - C) + singletons B = singletons A + C ::ₘ singletons (B - C)
    rw [hsA, hsB, ← Multiset.singleton_add, ← Multiset.singleton_add]
    abel
  have h1 := congrArg (fun p => p.1.blocks) (hinj heq)
  simp only at h1
  have hmem : C ∈ singletons A := by
    show C ∈ P2.blocks
    rw [← h1]
    exact Multiset.mem_cons_self C _
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hmem
  simp at hC2

/-- (I3) The two-block case of the corollary of theorem 2: for `x = {A, B}`, the following are
equivalent: `|A ∩ B| ≤ 1`; the standard map `V_A × V_B → [0̂, x]` is injective;
`V_A × V_B` and `[0̂, x]` are (abstractly) order isomorphic. -/
theorem two_block_lower_interval_tfae [DecidableEq α] {s A B : Multiset α}
    (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    List.TFAE [(A ∩ B).card ≤ 1, Function.Injective (downMap x hx),
      Nonempty (MultisetPartition A × MultisetPartition B ≃o Set.Iic x)] := by
  tfae_have 1 → 2 := downMap_injective x hx
  tfae_have 2 → 1 := fun h => by
    by_contra hc
    exact downMap_not_injective x hx (by omega) h
  tfae_have 1 → 3 := fun h => ⟨downIso x hx h⟩
  tfae_have 3 → 2 := fun ⟨e⟩ =>
    (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr (downMap_surjective x hx)
  tfae_finish

/-! ### (I4) Proposition 3: an interval of `V_(2,2,1)` that is not a lower interval -/

/-- The bottom element `0̂` of `V_t`: all blocks are singletons. -/
def botP (t : Multiset α) : MultisetPartition t :=
  ⟨singletons t, sum_singletons t, singletons_ne_zero t⟩

theorem botP_le {t : Multiset α} (y : MultisetPartition t) : botP t ≤ y := by
  show PRefines (singletons t) y.blocks
  refine ⟨y.blocks.map (Multiset.map (fun a => ({a} : Multiset α))), ?_, ?_⟩
  · rw [psum_map_map, y.sum_blocks]
    rfl
  · rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id y.blocks]
    apply Multiset.map_congr rfl
    intro B _
    exact sum_singletons B

theorem card_blocks_le {t : Multiset α} (y : MultisetPartition t) : y.blocks.card ≤ t.card := by
  have := card_le_card_sum y.blocks_ne_zero
  rwa [y.sum_blocks] at this

theorem card_le_of_le {t : Multiset α} {y y' : MultisetPartition t} (h : y ≤ y') :
    y'.blocks.card ≤ y.blocks.card := by
  have h' : PRefines y.blocks y'.blocks := h
  exact (prefines_card y'.blocks_ne_zero h').1

theorem card_lt_of_lt {t : Multiset α} {y y' : MultisetPartition t} (h : y < y') :
    y'.blocks.card < y.blocks.card := by
  have h' : PRefines y.blocks y'.blocks := h.le
  obtain ⟨h1, h2⟩ := prefines_card y'.blocks_ne_zero h'
  by_contra hc
  exact h.ne (MultisetPartition.ext (h2 (by omega)))

theorem eq_botP_of_card {t : Multiset α} (y : MultisetPartition t) (h : y.blocks.card = t.card) :
    y = botP t := by
  have h' : PRefines (botP t).blocks y.blocks := botP_le y
  have hb : (botP t).blocks.card = t.card := Multiset.card_map _ _
  exact (MultisetPartition.ext ((prefines_card y.blocks_ne_zero h').2 (by omega))).symm

theorem card_sum_of_card_one {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B.card = 1) :
    P.sum.card = P.card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    have h1 := h B (by simp)
    have h2 := ih (fun C hC => h C (by simp [hC]))
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons, h1, h2]
    omega

theorem eq_singletons_of_card_one {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B.card = 1) :
    P = singletons P.sum := by
  induction P using Multiset.induction_on with
  | empty => rfl
  | cons B P ih =>
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (h B (by simp))
    have h2 := ih (fun C hC => h C (by simp [hC]))
    rw [Multiset.sum_cons, singletons, Multiset.map_add, Multiset.map_singleton,
      Multiset.singleton_add, ← singletons, ← h2]

theorem sum_card_pred {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B ≠ 0) :
    (P.map (fun D => D.card - 1)).sum + P.card = P.sum.card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    have h1 := Multiset.card_pos.mpr (h B (by simp))
    have h2 := ih (fun C hC => h C (by simp [hC]))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.card_add]
    omega

/-- A non-bottom element has a block of size at least two. -/
theorem exists_big_block {t : Multiset α} (y : MultisetPartition t) (hy : y ≠ botP t) :
    ∃ D ∈ y.blocks, 2 ≤ D.card := by
  by_contra hcon
  push Not at hcon
  apply hy
  apply eq_botP_of_card
  have h1 : ∀ B ∈ y.blocks, B.card = 1 := by
    intro B hB
    have := hcon B hB
    have := Multiset.card_pos.mpr (y.blocks_ne_zero B hB)
    omega
  rw [← card_sum_of_card_one h1, y.sum_blocks]

/-- Splitting one element off a block: every non-bottom `y` covers some `y'` with one more block. -/
theorem exists_split {t : Multiset α} (y : MultisetPartition t) (hy : y ≠ botP t) :
    ∃ y' : MultisetPartition t, y' < y ∧ y'.blocks.card = y.blocks.card + 1 := by
  classical
  obtain ⟨D, hD, hD2⟩ := exists_big_block y hy
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < D.card)
  have hDD : D = d ::ₘ D.erase d := (Multiset.cons_erase hd).symm
  have hD'0 : D.erase d ≠ 0 := by
    intro h0
    have := congrArg Multiset.card hDD
    rw [h0] at this
    simp at this
    omega
  have hyR : y.blocks = D ::ₘ y.blocks.erase D := (Multiset.cons_erase hD).symm
  let y' : MultisetPartition t :=
    ⟨{d} ::ₘ D.erase d ::ₘ y.blocks.erase D, by
      have key : ({d} ::ₘ D.erase d ::ₘ y.blocks.erase D).sum = (D ::ₘ y.blocks.erase D).sum := by
        simp only [Multiset.sum_cons]
        rw [← add_assoc, Multiset.singleton_add, ← hDD]
      rw [key, ← hyR]
      exact y.sum_blocks, by
      intro B hB
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact Multiset.singleton_ne_zero d
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact hD'0
      · exact y.blocks_ne_zero B (Multiset.mem_of_mem_erase hB)⟩
  have hcard : y'.blocks.card = y.blocks.card + 1 := by
    show ({d} ::ₘ D.erase d ::ₘ y.blocks.erase D).card = y.blocks.card + 1
    conv_rhs => rw [hyR]
    simp
  have hle : y' ≤ y := by
    show PRefines ({d} ::ₘ D.erase d ::ₘ y.blocks.erase D) y.blocks
    refine ⟨{{d}, D.erase d} ::ₘ (y.blocks.erase D).map (fun B => {B}), ?_, ?_⟩
    · rw [Multiset.sum_cons, Multiset.sum_map_singleton]
      simp
    · rw [Multiset.map_cons, Multiset.map_map]
      have e1 : Multiset.map (Multiset.sum ∘ fun B : Multiset α => ({B} : Multiset (Multiset α)))
          (y.blocks.erase D) = y.blocks.erase D := by
        conv_rhs => rw [← Multiset.map_id (y.blocks.erase D)]
        exact Multiset.map_congr rfl (fun B _ => by simp)
      have e2 : ({{d}, D.erase d} : Multiset (Multiset α)).sum = D := by
        rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
          Multiset.singleton_add, ← hDD]
      rw [e1, e2, ← hyR]
  refine ⟨y', lt_of_le_of_ne hle ?_, hcard⟩
  intro h
  rw [h] at hcard
  omega

/-- An element with one block fewer than `0̂` has one block of size two and singletons. -/
theorem atom_form [DecidableEq α] {t : Multiset α} (w : MultisetPartition t) (hw : w.blocks.card + 1 = t.card) :
    ∃ E, E.card = 2 ∧ w.blocks = E ::ₘ singletons (t - E) := by
  have hne : w ≠ botP t := by
    intro h
    have : (botP t).blocks.card = t.card := Multiset.card_map _ _
    rw [h] at hw
    omega
  obtain ⟨D, hD, hD2⟩ := exists_big_block w hne
  set R := w.blocks.erase D with hR
  have hwR : w.blocks = D ::ₘ R := (Multiset.cons_erase hD).symm
  have hR0 : ∀ B ∈ R, B ≠ 0 := fun B hB => w.blocks_ne_zero B (Multiset.mem_of_mem_erase hB)
  have ht : t = D + R.sum := by rw [← w.sum_blocks, hwR, Multiset.sum_cons]
  have hcR := card_le_card_sum hR0
  have hct := congrArg Multiset.card ht
  rw [Multiset.card_add] at hct
  rw [hwR, Multiset.card_cons] at hw
  have hD2' : D.card = 2 := by omega
  have hone : ∀ B ∈ R, B.card = 1 := by
    intro B hB
    by_contra hc
    have hB1 := Multiset.card_pos.mpr (hR0 B hB)
    have eR : R = B ::ₘ R.erase B := (Multiset.cons_erase hB).symm
    have h3 := card_le_card_sum (fun C hC => hR0 C (Multiset.mem_of_mem_erase hC) :
      ∀ C ∈ R.erase B, C ≠ 0)
    have h4 := congrArg (fun X : Multiset (Multiset α) => X.sum.card) eR
    have h5 := congrArg Multiset.card eR
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons] at h4 h5
    omega
  refine ⟨D, hD2', ?_⟩
  have e : t - D = R.sum := by
    rw [ht]
    exact add_tsub_cancel_left D R.sum
  rw [hwR, e]
  congr 1
  exact eq_singletons_of_card_one hone

/-- The obstruction: a lower interval `[0̂, z]` without chains of length 3 has at most 3 elements
strictly between `0̂` and `z`. -/
theorem lower_interval_obstruction {t : Multiset α} (z : MultisetPartition t)
    (hchain : ∀ a b c d : MultisetPartition t, a < b → b < c → c < d → d ≤ z → False)
    (w : Fin 4 → MultisetPartition t) (hw : Function.Injective w)
    (hlo : ∀ i, botP t < w i) (hhi : ∀ i, w i < z) : False := by
  classical
  have hbot : (botP t).blocks.card = t.card := Multiset.card_map _ _
  have hz : z ≠ botP t := fun h => (lt_irrefl _ (lt_trans (hlo 0) (h ▸ hhi 0)))
  have hr : t.card ≤ z.blocks.card + 2 := by
    by_contra hc
    obtain ⟨z1, hz1, hc1⟩ := exists_split z hz
    have hz1b : z1 ≠ botP t := by
      intro h; rw [h] at hc1; omega
    obtain ⟨z2, hz2, hc2⟩ := exists_split z1 hz1b
    have hz2b : botP t < z2 := by
      refine lt_of_le_of_ne (botP_le z2) ?_
      intro h; rw [← h] at hc2; omega
    exact hchain _ _ _ _ hz2b hz2 hz1 le_rfl
  have hwc : ∀ i, (w i).blocks.card + 1 = t.card := by
    intro i
    have h1 := card_lt_of_lt (hlo i)
    have h2 := card_lt_of_lt (hhi i)
    omega
  have hzc : z.blocks.card + 2 = t.card := by
    have h1 := card_lt_of_lt (hlo 0)
    have h2 := card_lt_of_lt (hhi 0)
    omega
  choose E hE2 hEw using fun i => atom_form (w i) (hwc i)
  have hEinj : Function.Injective E := by
    intro i j h
    apply hw
    apply MultisetPartition.ext
    rw [hEw i, hEw j, h]
  let M : Multiset (Multiset α) := z.blocks.bind (fun D => D.powersetCard 2)
  have hEM : ∀ i, E i ∈ M := by
    intro i
    have h' : PRefines (w i).blocks z.blocks := (hhi i).le
    obtain ⟨c, hc, hc'⟩ := h'
    have hmem : E i ∈ c.sum := by rw [hc, hEw i]; exact Multiset.mem_cons_self _ _
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hmem
    have hGz : G.sum ∈ z.blocks := by rw [← hc']; exact Multiset.mem_map_of_mem _ hG
    exact Multiset.mem_bind.mpr ⟨G.sum, hGz,
      Multiset.mem_powersetCard.mpr ⟨Multiset.le_sum_of_mem hEG, hE2 i⟩⟩
  have hsum := sum_card_pred z.blocks_ne_zero
  rw [z.sum_blocks] at hsum
  have hsum2 : (z.blocks.map (fun D => D.card - 1)).sum = 2 := by omega
  have hM : 2 * M.card ≤ 6 := by
    have hcM : M.card = (z.blocks.map (fun D => D.card.choose 2)).sum := by
      show (z.blocks.bind (fun D => D.powersetCard 2)).card = _
      rw [Multiset.card_bind]
      congr 1
      apply Multiset.map_congr rfl
      intro D _
      simp [Multiset.card_powersetCard]
    rw [hcM, ← Multiset.sum_map_mul_left]
    calc (z.blocks.map (fun D => 2 * D.card.choose 2)).sum
        ≤ (z.blocks.map (fun D => 3 * (D.card - 1))).sum := by
          apply Multiset.sum_map_le_sum_map
          intro D hD
          have hle : D.card - 1 ≤ 2 := by
            rw [← hsum2]
            exact Multiset.le_sum_of_mem
              (Multiset.mem_map_of_mem (fun D : Multiset α => D.card - 1) hD)
          have h3 : D.card ≤ 3 := by omega
          generalize D.card = n at h3 ⊢
          interval_cases n <;> decide
      _ = 6 := by rw [Multiset.sum_map_mul_left, hsum2]; norm_num
  have h4 : (Finset.univ.image E).card = 4 := by
    rw [Finset.card_image_of_injective _ hEinj]
    rfl
  have h5 : (Finset.univ.image E).card ≤ M.toFinset.card := by
    apply Finset.card_le_card
    intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    exact Multiset.mem_toFinset.mpr (hEM i)
  have h6 := Multiset.toFinset_card_le M
  omega

/-! ### (I3, general) Lower intervals of elements with any number of blocks -/

theorem sum_fsum {M : Type*} [AddCommMonoid M] {k : ℕ} (G : Fin k → Multiset M) :
    (∑ i, G i).sum = ∑ i, (G i).sum :=
  map_sum Multiset.sumAddMonoidHom G Finset.univ

theorem map_fsum {β γ : Type*} (f : β → γ) {k : ℕ} (G : Fin k → Multiset β) :
    (∑ i, G i).map f = ∑ i, (G i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) G Finset.univ

/-- Splitting a multiset along a decomposition of its image as a sum of a family. -/
theorem exists_family {β γ : Type*} (f : β → γ) :
    ∀ {k : ℕ} (g : Multiset β) (Q : Fin k → Multiset γ), g.map f = ∑ i, Q i →
      ∃ G : Fin k → Multiset β, g = ∑ i, G i ∧ ∀ i, (G i).map f = Q i := by
  intro k
  induction k with
  | zero =>
    intro g Q h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Multiset.map_eq_zero] at h
    exact ⟨fun i => i.elim0, by simp [h], fun i => i.elim0⟩
  | succ k ih =>
    intro g Q h
    rw [Fin.sum_univ_succ] at h
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen f g (Q 0) _ h
    obtain ⟨G', hG', hG'Q⟩ := ih v (fun i => Q i.succ) hv
    refine ⟨Fin.cons u G', ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero, hG']
      simp only [Fin.cons_succ]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hu
      · simpa using hG'Q j

/-- If two multisets of blocks have the same blocks of size `≠ 1` and the same union, they are
equal (the singleton blocks are determined by the union). -/
theorem eq_of_big_eq_of_sum_eq [DecidableEq α] {U P : Multiset (Multiset α)}
    (h : ∀ E : Multiset α, E.card ≠ 1 → U.count E = P.count E) (hs : U.sum = P.sum) : U = P := by
  have hF : U.filter (fun E => ¬ E.card = 1) = P.filter (fun E => ¬ E.card = 1) := by
    ext E
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hE : E.card = 1
    · simp [hE]
    · simp [hE, h E hE]
  have dU := Multiset.filter_add_not (fun E => E.card = 1) U
  have dP := Multiset.filter_add_not (fun E => E.card = 1) P
  have h1U : ∀ B ∈ U.filter (fun E => E.card = 1), B.card = 1 :=
    fun B hB => (Multiset.mem_filter.mp hB).2
  have h1P : ∀ B ∈ P.filter (fun E => E.card = 1), B.card = 1 :=
    fun B hB => (Multiset.mem_filter.mp hB).2
  have hs1 : (U.filter (fun E => E.card = 1)).sum = (P.filter (fun E => E.card = 1)).sum := by
    have hs' := hs
    rw [← dU, ← dP, Multiset.sum_add, Multiset.sum_add, hF] at hs'
    exact add_right_cancel hs'
  have e1 : U.filter (fun E => E.card = 1) = P.filter (fun E => E.card = 1) := by
    rw [eq_singletons_of_card_one h1U, eq_singletons_of_card_one h1P, hs1]
  rw [← dU, ← dP, e1, hF]

/-- The counting lemma behind (I3, general): if the blocks `B i` pairwise share at most one
colour, a family of partitions `U i` of the `B i` is determined by the union of the family. -/
theorem family_unique [DecidableEq α] {k : ℕ} {B : Fin k → Multiset α}
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) {U P : Fin k → Multiset (Multiset α)}
    (hU : ∀ i, ∀ E ∈ U i, E ≤ B i) (hP : ∀ i, ∀ E ∈ P i, E ≤ B i)
    (hU0 : ∀ i, ∀ E ∈ U i, E ≠ 0) (hP0 : ∀ i, ∀ E ∈ P i, E ≠ 0)
    (h : ∑ i, U i = ∑ i, P i) (hs : ∀ i, (U i).sum = (P i).sum) : ∀ i, U i = P i := by
  intro i
  apply eq_of_big_eq_of_sum_eq _ (hs i)
  intro E hE
  have hc := congrArg (Multiset.count E) h
  rw [Multiset.count_sum', Multiset.count_sum'] at hc
  by_cases hE0 : E = 0
  · rw [Multiset.count_eq_zero.mpr (fun hm => hU0 i E hm hE0),
      Multiset.count_eq_zero.mpr (fun hm => hP0 i E hm hE0)]
  have hE2 : 2 ≤ E.card := by
    have := Multiset.card_pos.mpr hE0
    omega
  by_cases hEi : E ≤ B i
  · have hj : ∀ j, j ≠ i → ¬ E ≤ B j := by
      intro j hji hEj
      have h1 := Multiset.card_le_card (Multiset.le_inter hEi hEj)
      have h2 := hB i j (Ne.symm hji)
      omega
    rw [Finset.sum_eq_single i (fun j _ hji => Multiset.count_eq_zero.mpr
        (fun hm => hj j hji (hU j E hm))) (by simp),
      Finset.sum_eq_single i (fun j _ hji => Multiset.count_eq_zero.mpr
        (fun hm => hj j hji (hP j E hm))) (by simp)] at hc
    exact hc
  · rw [Multiset.count_eq_zero.mpr (fun hm => hEi (hU i E hm)),
      Multiset.count_eq_zero.mpr (fun hm => hEi (hP i E hm))]

/-- The standard map `∏ V_{B i} → [0̂, x]` for `x = {B 0, …, B (k-1)}`: `p ↦ ⊎ p i`. -/
def downFunN {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    MultisetPartition s where
  blocks := ∑ i, (p i).blocks
  sum_blocks := by
    rw [sum_fsum, ← x.sum_blocks, hx, sum_fsum]
    simp [MultisetPartition.sum_blocks]
  blocks_ne_zero := by
    intro D hD
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hD
    exact (p i).blocks_ne_zero D hi

theorem downFunN_le {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    downFunN x B hx p ≤ x := by
  show PRefines (∑ i, (p i).blocks) x.blocks
  refine ⟨∑ i, {(p i).blocks}, ?_, ?_⟩
  · rw [sum_fsum]
    simp
  · rw [map_fsum, hx]
    simp [MultisetPartition.sum_blocks]

/-- (I3, general) The standard map `∏ V_{B i} →o [0̂, x]`. -/
def downMapN {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) :
    ((i : Fin k) → MultisetPartition (B i)) →o Set.Iic x where
  toFun p := ⟨downFunN x B hx p, downFunN_le x B hx p⟩
  monotone' := by
    intro p q hpq
    have h' : ∀ i, PRefines (p i).blocks (q i).blocks := fun i => hpq i
    choose b hb hb' using h'
    show PRefines (∑ i, (p i).blocks) (∑ i, (q i).blocks)
    refine ⟨∑ i, b i, ?_, ?_⟩
    · rw [sum_fsum]
      exact Finset.sum_congr rfl (fun i _ => hb i)
    · rw [map_fsum]
      exact Finset.sum_congr rfl (fun i _ => hb' i)

theorem downMapN_blocks {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    (downMapN x B hx p).1.blocks = ∑ i, (p i).blocks := rfl

/-- (I3, general) The standard map onto a lower interval is surjective. -/
theorem downMapN_surjective {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) :
    Function.Surjective (downMapN x B hx) := by
  rintro ⟨z, hz⟩
  have hz' : PRefines z.blocks x.blocks := hz
  obtain ⟨b, hb, hb'⟩ := hz'
  rw [hx] at hb'
  obtain ⟨G, hG, hGB⟩ := exists_family Multiset.sum b (fun i => {B i}) hb'
  have hG1 : ∀ i, ∃ D, G i = {D} ∧ D.sum = B i := fun i => Multiset.map_eq_singleton.mp (hGB i)
  choose D hD hDB using hG1
  have hzD : z.blocks = ∑ i, D i := by
    rw [← hb, hG, sum_fsum]
    simp [hD]
  have hD0 : ∀ i, ∀ E ∈ D i, E ≠ 0 := by
    intro i E hE
    apply z.blocks_ne_zero
    rw [hzD]
    exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hE⟩
  refine ⟨fun i => ⟨D i, hDB i, hD0 i⟩, ?_⟩
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [downMapN_blocks, hzD]

/-- (I3, general) If the blocks pairwise share at most one colour, the standard map is
injective. -/
theorem downMapN_injective [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) : Function.Injective (downMapN x B hx) := by
  intro p q h
  have h' : ∑ i, (p i).blocks = ∑ i, (q i).blocks := by
    have := congrArg (fun z : Set.Iic x => z.1.blocks) h
    simpa only [downMapN_blocks] using this
  funext i
  apply MultisetPartition.ext
  exact family_unique hB (fun i E hE => le_of_mem_blocks (p i) hE)
    (fun i E hE => le_of_mem_blocks (q i) hE) (fun i => (p i).blocks_ne_zero)
    (fun i => (q i).blocks_ne_zero) h' (fun i => by rw [(p i).sum_blocks, (q i).sum_blocks]) i

/-- (I3, general) If the blocks pairwise share at most one colour, the standard map reflects the
order. -/
theorem downMapN_le_of_inter [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) {p q : (i : Fin k) → MultisetPartition (B i)}
    (h : downMapN x B hx p ≤ downMapN x B hx q) : p ≤ q := by
  have h' : PRefines (∑ i, (p i).blocks) (∑ i, (q i).blocks) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨G, hG, hGq⟩ := exists_family Multiset.sum c (fun i => (q i).blocks) hc'
  have hUsum : ∑ i, (G i).sum = ∑ i, (p i).blocks := by rw [← sum_fsum, ← hG, hc]
  have hU : ∀ i, ∀ E ∈ (G i).sum, E ≤ B i := by
    intro i E hE
    obtain ⟨H, hH, hEH⟩ := Multiset.mem_join.mp hE
    have hH' : H.sum ∈ (q i).blocks := by rw [← hGq i]; exact Multiset.mem_map_of_mem _ hH
    exact le_trans (Multiset.le_sum_of_mem hEH) (le_of_mem_blocks (q i) hH')
  have hU0 : ∀ i, ∀ E ∈ (G i).sum, E ≠ 0 := by
    intro i E hE
    have : E ∈ ∑ j, (p j).blocks := by
      rw [← hUsum]
      exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hE⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp this
    exact (p j).blocks_ne_zero E hj
  have hs : ∀ i, (G i).sum.sum = (p i).blocks.sum := by
    intro i
    rw [sum_sum_gen, hGq i, (q i).sum_blocks, (p i).sum_blocks]
  have e := family_unique hB hU (fun i E hE => le_of_mem_blocks (p i) hE) hU0
    (fun i => (p i).blocks_ne_zero) hUsum hs
  intro i
  exact ⟨G i, e i, hGq i⟩

/-- (I3, general) If the blocks pairwise share at most one colour, `∏ V_{B i} ≃o [0̂, x]`. -/
noncomputable def downIsoN [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ((i : Fin k) → MultisetPartition (B i)) ≃o Set.Iic x :=
  { Equiv.ofBijective (downMapN x B hx)
      ⟨downMapN_injective x B hx hB, downMapN_surjective x B hx⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨downMapN_le_of_inter x B hx hB, fun h => (downMapN x B hx).monotone h⟩ }

theorem fsum_update_add {M : Type*} [AddCommMonoid M] {k : ℕ} (g : Fin k → M) (i : Fin k)
    (X : M) : (∑ l, Function.update g i X l) + g i = (∑ l, g l) + X := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  abel

/-- (I3, general, converse) If two different blocks share at least two colours, the standard map
is not injective. -/
theorem downMapN_not_injective [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) {i j : Fin k} (hij : i ≠ j)
    (hB : 2 ≤ (B i ∩ B j).card) : ¬ Function.Injective (downMapN x B hx) := by
  intro hinj
  have hpos : 0 < (Multiset.powersetCard 2 (B i ∩ B j)).card := by
    rw [Multiset.card_powersetCard]
    exact Nat.choose_pos hB
  obtain ⟨C, hC⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨hCle, hC2⟩ := Multiset.mem_powersetCard.mp hC
  have hCi : C ≤ B i := le_trans hCle Multiset.inter_le_left
  have hCj : C ≤ B j := le_trans hCle Multiset.inter_le_right
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0] at hC2
    simp at hC2
  have hnz : ∀ M : Multiset α, ∀ E ∈ C ::ₘ singletons M, E ≠ 0 := by
    intro M E hE
    rcases Multiset.mem_cons.mp hE with rfl | h
    · exact hC0
    · exact singletons_ne_zero M E h
  let Xi : MultisetPartition (B i) := ⟨C ::ₘ singletons (B i - C), by
    rw [Multiset.sum_cons, sum_singletons, add_tsub_cancel_of_le hCi], hnz _⟩
  let Xj : MultisetPartition (B j) := ⟨C ::ₘ singletons (B j - C), by
    rw [Multiset.sum_cons, sum_singletons, add_tsub_cancel_of_le hCj], hnz _⟩
  let p1 := Function.update (fun l => botP (B l)) i Xi
  let p2 := Function.update (fun l => botP (B l)) j Xj
  have hsing : ∀ l (h : C ≤ B l), singletons (B l) = singletons (B l - C) + singletons C := by
    intro l h
    conv_lhs => rw [← tsub_add_cancel_of_le h]
    exact Multiset.map_add _ _ _
  have key : ∀ l (h : C ≤ B l) (X : MultisetPartition (B l)),
      X.blocks = C ::ₘ singletons (B l - C) →
      ∑ m, (Function.update (fun l => botP (B l)) l X m).blocks + singletons C =
        ∑ m, (botP (B m)).blocks + {C} := by
    intro l h X hX
    have e1 : ∀ m, (Function.update (fun l => botP (B l)) l X m).blocks =
        Function.update (fun m => (botP (B m)).blocks) l X.blocks m := by
      intro m
      by_cases hm : m = l
      · subst hm
        simp
      · simp [Function.update_of_ne hm]
    simp only [e1]
    have e2 := fsum_update_add (fun m => (botP (B m)).blocks) l X.blocks
    have e3 : (botP (B l)).blocks = singletons (B l - C) + singletons C := hsing l h
    simp only [e3] at e2
    apply add_right_cancel (b := singletons (B l - C))
    calc ∑ m, Function.update (fun m => (botP (B m)).blocks) l X.blocks m + singletons C +
          singletons (B l - C)
        = ∑ m, Function.update (fun m => (botP (B m)).blocks) l X.blocks m +
          (singletons (B l - C) + singletons C) := by abel
      _ = ∑ m, (botP (B m)).blocks + X.blocks := e2
      _ = ∑ m, (botP (B m)).blocks + {C} + singletons (B l - C) := by
          rw [hX, ← Multiset.singleton_add]
          abel
  have h12 : downMapN x B hx p1 = downMapN x B hx p2 := by
    apply Subtype.ext
    apply MultisetPartition.ext
    rw [downMapN_blocks, downMapN_blocks]
    apply add_right_cancel (b := singletons C)
    rw [key i hCi Xi rfl, key j hCj Xj rfl]
  have h := congrFun (hinj h12) i
  have hmem : C ∈ (p2 i).blocks := by
    rw [← h]
    show C ∈ (Function.update (fun l => botP (B l)) i Xi i).blocks
    rw [Function.update_self]
    exact Multiset.mem_cons_self C _
  have hp2 : p2 i = botP (B i) := Function.update_of_ne hij _ _
  rw [hp2] at hmem
  have hmem' : C ∈ singletons (B i) := hmem
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hmem'
  simp at hC2

/-- (I3, general) The corollary of theorem 2: for `x = {B 0, …, B (k-1)}`, the following are
equivalent: any two different blocks share at most one colour (`|B i ∩ B j| ≤ 1`); the standard
map `∏ V_{B i} → [0̂, x]` is injective; `∏ V_{B i}` and `[0̂, x]` are order isomorphic. -/
theorem lower_interval_tfae [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) :
    List.TFAE [∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1, Function.Injective (downMapN x B hx),
      Nonempty (((i : Fin k) → MultisetPartition (B i)) ≃o Set.Iic x)] := by
  tfae_have 1 → 2 := downMapN_injective x B hx
  tfae_have 2 → 1 := fun h i j hij => by
    by_contra hc
    exact downMapN_not_injective x B hx hij (by omega) h
  tfae_have 1 → 3 := fun h => ⟨downIsoN x B hx h⟩
  tfae_have 3 → 2 := fun ⟨e⟩ =>
    (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr (downMapN_surjective x B hx)
  tfae_finish

/-! ### (I3, splitting) Theorem 2 of ANS-257 in the form of one splitting step

If the blocks of `x` are split into two groups `xX, xY` such that a block of the first group and a
block of the second share at most one colour, then `[0̂, x] ≃o [0̂, xX] × [0̂, xY]`. Applied
repeatedly along the connected components of the graph "share ≥ 2 colours" this is the component
decomposition of theorem 2 (the iteration over components is not formalized). -/

theorem split_unique_pred [DecidableEq α] (PX PY : Multiset α → Prop)
    (hXY : ∀ E : Multiset α, 2 ≤ E.card → PX E → PY E → False)
    {U V P Q : Multiset (Multiset α)} (hU : ∀ E ∈ U, PX E) (hP : ∀ E ∈ P, PX E)
    (hV : ∀ E ∈ V, PY E) (hQ : ∀ E ∈ Q, PY E) (hU0 : ∀ E ∈ U, E ≠ 0) (hP0 : ∀ E ∈ P, E ≠ 0)
    (h : U + V = P + Q) (hs : U.sum = P.sum) : U = P := by
  apply eq_of_big_eq_of_sum_eq _ hs
  intro E hE
  by_cases hE0 : E = 0
  · rw [Multiset.count_eq_zero.mpr (fun hm => hU0 E hm hE0),
      Multiset.count_eq_zero.mpr (fun hm => hP0 E hm hE0)]
  have hE2 : 2 ≤ E.card := by
    have := Multiset.card_pos.mpr hE0
    omega
  have hc := congrArg (Multiset.count E) h
  simp only [Multiset.count_add] at hc
  by_cases hX : PX E
  · rw [Multiset.count_eq_zero.mpr (fun hm => hXY E hE2 hX (hV E hm)),
      Multiset.count_eq_zero.mpr (fun hm => hXY E hE2 hX (hQ E hm))] at hc
    omega
  · rw [Multiset.count_eq_zero.mpr (fun hm => hX (hU E hm)),
      Multiset.count_eq_zero.mpr (fun hm => hX (hP E hm))]

theorem under_of_le {t : Multiset α} {u y : MultisetPartition t} (h : u ≤ y) :
    ∀ E ∈ u.blocks, ∃ A ∈ y.blocks, E ≤ A := by
  intro E hE
  have h' : PRefines u.blocks y.blocks := h
  obtain ⟨c, hc, hc'⟩ := h'
  rw [← hc] at hE
  obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
  exact ⟨G.sum, by rw [← hc']; exact Multiset.mem_map_of_mem _ hG, Multiset.le_sum_of_mem hEG⟩

/-- The map `[0̂, xX] × [0̂, xY] → [0̂, x]`, `(u, v) ↦ u ⊎ v`. -/
def splitFun {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks)
    (p : Set.Iic xX × Set.Iic xY) : MultisetPartition s where
  blocks := p.1.1.blocks + p.2.1.blocks
  sum_blocks := by
    rw [Multiset.sum_add, p.1.1.sum_blocks, p.2.1.sum_blocks, ← xX.sum_blocks, ← xY.sum_blocks,
      ← Multiset.sum_add, ← hxy, x.sum_blocks]
  blocks_ne_zero := by
    intro D hD
    rcases Multiset.mem_add.mp hD with h | h
    · exact p.1.1.blocks_ne_zero D h
    · exact p.2.1.blocks_ne_zero D h

/-- (I3, splitting) The map `[0̂, xX] × [0̂, xY] →o [0̂, x]`. -/
def splitMap {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks) :
    Set.Iic xX × Set.Iic xY →o Set.Iic x where
  toFun p := ⟨splitFun x xX xY hxy p, by
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
    have hu' : PRefines u.blocks xX.blocks := hu
    have hv' : PRefines v.blocks xY.blocks := hv
    obtain ⟨b1, hb1, hb1'⟩ := hu'
    obtain ⟨b2, hb2, hb2'⟩ := hv'
    show PRefines (u.blocks + v.blocks) x.blocks
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2],
      by rw [Multiset.map_add, hb1', hb2', hxy]⟩⟩
  monotone' := by
    rintro ⟨⟨u, _⟩, ⟨v, _⟩⟩ ⟨⟨u', _⟩, ⟨v', _⟩⟩ ⟨h1, h2⟩
    have h1' : PRefines u.blocks u'.blocks := h1
    have h2' : PRefines v.blocks v'.blocks := h2
    obtain ⟨b1, hb1, hb1'⟩ := h1'
    obtain ⟨b2, hb2, hb2'⟩ := h2'
    show PRefines (u.blocks + v.blocks) (u'.blocks + v'.blocks)
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2], by rw [Multiset.map_add, hb1', hb2']⟩

theorem splitMap_blocks {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks)
    (p : Set.Iic xX × Set.Iic xY) :
    (splitMap x xX xY hxy p).1.blocks = p.1.1.blocks + p.2.1.blocks := rfl

theorem splitMap_surjective {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks) : Function.Surjective (splitMap x xX xY hxy) := by
  rintro ⟨z, hz⟩
  have hz' : PRefines z.blocks x.blocks := hz
  obtain ⟨b, hb, hb'⟩ := hz'
  rw [hxy] at hb'
  obtain ⟨b1, b2, rfl, h1, h2⟩ := map_split_gen Multiset.sum b xX.blocks xY.blocks hb'
  have hz0 : ∀ D ∈ b1.sum + b2.sum, D ≠ 0 := by
    intro D hD
    apply z.blocks_ne_zero
    rw [← hb, Multiset.sum_add]
    exact hD
  let u : MultisetPartition sX := ⟨b1.sum, by rw [sum_sum_gen, h1, xX.sum_blocks],
    fun D hD => hz0 D (Multiset.mem_add.mpr (Or.inl hD))⟩
  let v : MultisetPartition sY := ⟨b2.sum, by rw [sum_sum_gen, h2, xY.sum_blocks],
    fun D hD => hz0 D (Multiset.mem_add.mpr (Or.inr hD))⟩
  refine ⟨(⟨u, ⟨b1, rfl, h1⟩⟩, ⟨v, ⟨b2, rfl, h2⟩⟩), ?_⟩
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [splitMap_blocks, ← hb, Multiset.sum_add]

theorem splitMap_le_of_inter [DecidableEq α] {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks)
    (hXY : ∀ A ∈ xX.blocks, ∀ B ∈ xY.blocks, (A ∩ B).card ≤ 1)
    {p q : Set.Iic xX × Set.Iic xY} (h : splitMap x xX xY hxy p ≤ splitMap x xX xY hxy q) :
    p ≤ q := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
  obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := q
  let PX : Multiset α → Prop := fun E => ∃ A ∈ xX.blocks, E ≤ A
  let PY : Multiset α → Prop := fun E => ∃ B ∈ xY.blocks, E ≤ B
  have hP : ∀ E : Multiset α, 2 ≤ E.card → PX E → PY E → False := by
    rintro E hE ⟨A, hA, hEA⟩ ⟨B, hB, hEB⟩
    have := Multiset.card_le_card (Multiset.le_inter hEA hEB)
    have := hXY A hA B hB
    omega
  have h' : PRefines (u.blocks + v.blocks) (u'.blocks + v'.blocks) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨c1, c2, rfl, h1, h2⟩ := map_split_gen Multiset.sum c u'.blocks v'.blocks hc'
  have hUV : c1.sum + c2.sum = u.blocks + v.blocks := by rw [← Multiset.sum_add, hc]
  have hU : ∀ E ∈ c1.sum, PX E := by
    intro E hE
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
    have hG' : G.sum ∈ u'.blocks := by rw [← h1]; exact Multiset.mem_map_of_mem _ hG
    obtain ⟨A, hA, hGA⟩ := under_of_le hu' G.sum hG'
    exact ⟨A, hA, le_trans (Multiset.le_sum_of_mem hEG) hGA⟩
  have hV : ∀ E ∈ c2.sum, PY E := by
    intro E hE
    obtain ⟨G, hG, hEG⟩ := Multiset.mem_join.mp hE
    have hG' : G.sum ∈ v'.blocks := by rw [← h2]; exact Multiset.mem_map_of_mem _ hG
    obtain ⟨B, hB, hGB⟩ := under_of_le hv' G.sum hG'
    exact ⟨B, hB, le_trans (Multiset.le_sum_of_mem hEG) hGB⟩
  have hU0 : ∀ E ∈ c1.sum, E ≠ 0 := by
    intro E hE
    have : E ∈ u.blocks + v.blocks := by rw [← hUV]; exact Multiset.mem_add.mpr (Or.inl hE)
    rcases Multiset.mem_add.mp this with h | h
    · exact u.blocks_ne_zero E h
    · exact v.blocks_ne_zero E h
  have hs : c1.sum.sum = u.blocks.sum := by rw [sum_sum_gen, h1, u'.sum_blocks, u.sum_blocks]
  have e1 : c1.sum = u.blocks :=
    split_unique_pred PX PY hP hU (under_of_le hu) hV (under_of_le hv) hU0 u.blocks_ne_zero hUV hs
  have e2 : c2.sum = v.blocks := by
    rw [e1] at hUV
    exact add_left_cancel hUV
  exact ⟨(⟨c1, e1, h1⟩ : PRefines u.blocks u'.blocks), (⟨c2, e2, h2⟩ : PRefines v.blocks v'.blocks)⟩

/-- (I3, splitting) One step of theorem 2: if every block of `xX` shares at most one colour with
every block of `xY` and `x = xX ⊎ xY`, then `[0̂, xX] × [0̂, xY] ≃o [0̂, x]`. -/
noncomputable def splitIso [DecidableEq α] {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks)
    (hXY : ∀ A ∈ xX.blocks, ∀ B ∈ xY.blocks, (A ∩ B).card ≤ 1) :
    Set.Iic xX × Set.Iic xY ≃o Set.Iic x :=
  { Equiv.ofBijective (splitMap x xX xY hxy)
      ⟨fun _ _ h => le_antisymm (splitMap_le_of_inter x xX xY hxy hXY h.le)
        (splitMap_le_of_inter x xX xY hxy hXY h.ge), splitMap_surjective x xX xY hxy⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨splitMap_le_of_inter x xX xY hxy hXY, fun h => (splitMap x xX xY hxy).monotone h⟩ }

/-! ### Consequences of theorem 1 for renamed blocks -/

/-- The bottom element has free blocks. -/
theorem free_botP (t : Multiset α) : Free (botP t).blocks := by
  intro S T hS _ hd hS0 _ hsum
  exfalso
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hS0
  have hB' : B ∈ singletons t := Multiset.mem_of_le hS hB
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB'
  have ha : a ∈ T.sum := by
    rw [← hsum]
    exact mem_sum_of_mem hB (Multiset.mem_singleton_self a)
  obtain ⟨C, hC, haC⟩ := Multiset.mem_join.mp ha
  have hC' : C ∈ singletons t := Multiset.mem_of_le (by assumption) hC
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hC'
  rw [Multiset.mem_singleton] at haC
  subst haC
  exact hd _ hB hC

/-- Corollary of theorem 1 (the easy direction): if `x` and `y` have free blocks and the blocks of
`y` are those of `x` renamed by a map injective on them (same multiplicity type), then
`[x, 1̂] ≃o [y, 1̂]`. -/
theorem upper_interval_iso_of_free_of_rename {β : Type*} {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (hx : Free x.blocks) (hy : Free y.blocks)
    (f : Multiset α → Multiset β) (hf : Set.InjOn f {B | B ∈ x.blocks})
    (hxy : x.blocks.map f = y.blocks) : Nonempty (Set.Ici x ≃o Set.Ici y) := by
  obtain ⟨g⟩ := multisetPartition_map_iso x.blocks f hf
  rw [hxy] at g
  exact ⟨((upIso x hx).symm.trans g).trans (upIso y hy)⟩

/-- Upper intervals are not determined by the multiplicity type: if the blocks of `y` are those of
`x` renamed by a map injective on them, `x` has free blocks and `y` does not, then
`[x, 1̂]` and `[y, 1̂]` are not order isomorphic. -/
theorem upper_interval_not_iso_of_rename {β : Type*} {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (hx : Free x.blocks)
    (hy : ¬ Free y.blocks) (f : Multiset α → Multiset β) (hf : Set.InjOn f {B | B ∈ x.blocks})
    (hxy : x.blocks.map f = y.blocks) : IsEmpty (Set.Ici x ≃o Set.Ici y) := by
  constructor
  intro e
  obtain ⟨g⟩ := multisetPartition_map_iso x.blocks f hf
  rw [hxy] at g
  have h3 : Nonempty (MultisetPartition y.blocks ≃o Set.Ici y) :=
    ⟨(g.symm.trans (upIso x hx)).trans e⟩
  exact hy (((upper_interval_tfae y).out 0 2).mpr h3)

end intervals

/-! #### The interval `[a|b|c|ab, ab|abc]` of `V_(2,2,1)` (colours `a, b, c = 0, 1, 2`) -/

/-- `a²b²c`. -/
def s221 : Multiset (Fin 3) := {0, 0, 1, 1, 2}

/-- `a|b|c|ab`. -/
def lo221 : MultisetPartition s221 := ⟨{{0}, {1}, {2}, {0, 1}}, by decide, by decide⟩

/-- `ab|abc`. -/
def hi221 : MultisetPartition s221 := ⟨{{0, 1}, {0, 1, 2}}, by decide, by decide⟩

/-- The blocks of the four middle elements `ab|ab|c`, `ac|b|ab`, `a|bc|ab`, `a|b|abc`. -/
def midBlocks221 : Fin 4 → Multiset (Multiset (Fin 3)) :=
  ![{{0, 1}, {0, 1}, {2}}, {{0, 2}, {1}, {0, 1}}, {{0}, {1, 2}, {0, 1}}, {{0}, {1}, {0, 1, 2}}]

theorem midBlocks221_sum : ∀ i, (midBlocks221 i).sum = s221 := by decide

theorem midBlocks221_ne_zero : ∀ i, ∀ B ∈ midBlocks221 i, B ≠ 0 := by decide

/-- The four middle elements. -/
def mid221 (i : Fin 4) : MultisetPartition s221 :=
  ⟨midBlocks221 i, midBlocks221_sum i, midBlocks221_ne_zero i⟩

theorem midBlocks221_injective : Function.Injective midBlocks221 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem mid221_injective : Function.Injective mid221 :=
  fun _ _ h => midBlocks221_injective (congrArg MultisetPartition.blocks h)

theorem lo221_le_mid221 : ∀ i, lo221 ≤ mid221 i := by
  intro i
  fin_cases i
  · exact ⟨{{{0}, {1}}, {{0, 1}}, {{2}}}, by decide, by decide⟩
  · exact ⟨{{{0}, {2}}, {{1}}, {{0, 1}}}, by decide, by decide⟩
  · exact ⟨{{{0}}, {{1}, {2}}, {{0, 1}}}, by decide, by decide⟩
  · exact ⟨{{{0}}, {{1}}, {{2}, {0, 1}}}, by decide, by decide⟩

theorem mid221_le_hi221 : ∀ i, mid221 i ≤ hi221 := by
  intro i
  fin_cases i
  · exact ⟨{{{0, 1}}, {{0, 1}, {2}}}, by decide, by decide⟩
  · exact ⟨{{{0, 1}}, {{0, 2}, {1}}}, by decide, by decide⟩
  · exact ⟨{{{0, 1}}, {{0}, {1, 2}}}, by decide, by decide⟩
  · exact ⟨{{{0}, {1}}, {{0, 1, 2}}}, by decide, by decide⟩

theorem lo221_lt_mid221 (i : Fin 4) : lo221 < mid221 i := by
  refine lt_of_le_of_ne (lo221_le_mid221 i) ?_
  intro h
  have h' := congrArg (fun y : MultisetPartition s221 => y.blocks.card) h
  revert h'
  show (lo221.blocks.card = (midBlocks221 i).card) → False
  fin_cases i <;> decide

theorem mid221_lt_hi221 (i : Fin 4) : mid221 i < hi221 := by
  refine lt_of_le_of_ne (mid221_le_hi221 i) ?_
  intro h
  have h' := congrArg (fun y : MultisetPartition s221 => y.blocks.card) h
  revert h'
  show ((midBlocks221 i).card = hi221.blocks.card) → False
  fin_cases i <;> decide

/-- `[a|b|c|ab, ab|abc]` has no chain of length 3. -/
theorem icc221_no_chain3 (a b c d : MultisetPartition s221) (ha : lo221 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d ≤ hi221) : False := by
  have h1 := card_le_of_le ha
  have h2 := card_lt_of_lt hab
  have h3 := card_lt_of_lt hbc
  have h4 := card_lt_of_lt hcd
  have h5 := card_le_of_le hd
  have e1 : lo221.blocks.card = 4 := by decide
  have e2 : hi221.blocks.card = 2 := by decide
  omega

/-- (I4) Proposition 3 of ANS-257: the interval `[a|b|c|ab, ab|abc]` of `V_(2,2,1)` has rank 2
(no chain of length 3, and the chains `a|b|c|ab < m < ab|abc`) with the four distinct middle
elements `mid221 i`. -/
theorem icc221_facts :
    (∀ i, lo221 < mid221 i ∧ mid221 i < hi221) ∧ Function.Injective mid221 ∧
      ∀ a b c d : MultisetPartition s221, lo221 ≤ a → a < b → b < c → c < d → d ≤ hi221 → False :=
  ⟨fun i => ⟨lo221_lt_mid221 i, mid221_lt_hi221 i⟩, mid221_injective, icc221_no_chain3⟩

/-- (I4) The interval `[a|b|c|ab, ab|abc]` consists of its ends and the four middle elements. -/
theorem icc221_cases (w : MultisetPartition s221) (h1 : lo221 ≤ w) (h2 : w ≤ hi221) :
    w = lo221 ∨ w = hi221 ∨ ∃ i, w = mid221 i := by
  obtain ⟨P, hP⟩ := upMap_surjective lo221 ⟨w, h1⟩
  have hw : w.blocks = P.blocks.map Multiset.sum := by
    rw [← upMap_blocks, hP]
  have hlo : lo221.blocks.card = 4 := by decide
  have hhi : hi221.blocks.card = 2 := by decide
  have h1' : PRefines lo221.blocks w.blocks := h1
  have h2' : PRefines w.blocks hi221.blocks := h2
  obtain ⟨c1, e1⟩ := prefines_card w.blocks_ne_zero h1'
  obtain ⟨c2, e2⟩ := prefines_card hi221.blocks_ne_zero h2'
  have hPw : P.blocks.card = w.blocks.card := by rw [hw, Multiset.card_map]
  rcases (by omega : w.blocks.card = 4 ∨ w.blocks.card = 2 ∨ w.blocks.card = 3) with h | h | h
  · exact Or.inl (MultisetPartition.ext (e1 (by omega)).symm)
  · exact Or.inr (Or.inl (MultisetPartition.ext (e2 (by omega))))
  · right; right
    obtain ⟨E, hE2, hPE⟩ := atom_form P (by omega)
    have hEle : E ≤ lo221.blocks := le_of_mem_blocks P (by rw [hPE]; exact Multiset.mem_cons_self _ _)
    have hEmem : E ∈ Multiset.powersetCard 2 lo221.blocks :=
      Multiset.mem_powersetCard.mpr ⟨hEle, hE2⟩
    have hunder := under_of_le h2
    rw [hw, hPE] at hunder
    have key : ∀ E ∈ Multiset.powersetCard 2 lo221.blocks,
        (∀ D ∈ (E ::ₘ singletons (lo221.blocks - E)).map Multiset.sum,
          hi221.blocks.filter (fun A => D ≤ A) ≠ 0) →
          ∃ i, (E ::ₘ singletons (lo221.blocks - E)).map Multiset.sum = midBlocks221 i := by
      decide
    have hunder' : ∀ D ∈ (E ::ₘ singletons (lo221.blocks - E)).map Multiset.sum,
        hi221.blocks.filter (fun A => D ≤ A) ≠ 0 := by
      intro D hD h0
      obtain ⟨A, hA, hDA⟩ := hunder D hD
      have : A ∈ hi221.blocks.filter (fun A => D ≤ A) := Multiset.mem_filter.mpr ⟨hA, hDA⟩
      rw [h0] at this
      simp at this
    obtain ⟨i, hi⟩ := key E hEmem hunder'
    exact ⟨i, MultisetPartition.ext (by rw [hw, hPE, hi]; rfl)⟩

/-- (I4) `[a|b|c|ab, ab|abc]` has exactly six elements. -/
theorem icc221_card : Nat.card (Set.Icc lo221 hi221) = 6 := by
  have hlo : lo221 ∈ Set.Icc lo221 hi221 :=
    ⟨le_rfl, le_trans (lo221_le_mid221 0) (mid221_le_hi221 0)⟩
  have hhi : hi221 ∈ Set.Icc lo221 hi221 :=
    ⟨le_trans (lo221_le_mid221 0) (mid221_le_hi221 0), le_rfl⟩
  let f : Option (Option (Fin 4)) → Set.Icc lo221 hi221 := fun o =>
    match o with
    | none => ⟨lo221, hlo⟩
    | some none => ⟨hi221, hhi⟩
    | some (some i) => ⟨mid221 i, lo221_le_mid221 i, mid221_le_hi221 i⟩
  have hf : Function.Bijective f := by
    constructor
    · have hl : ∀ i, lo221 ≠ mid221 i := fun i => (lo221_lt_mid221 i).ne
      have hh : ∀ i, hi221 ≠ mid221 i := fun i => (mid221_lt_hi221 i).ne'
      have hlh : lo221 ≠ hi221 := ((lo221_lt_mid221 0).trans (mid221_lt_hi221 0)).ne
      intro o o' h
      have h' := congrArg Subtype.val h
      rcases o with _ | _ | i <;> rcases o' with _ | _ | j <;> simp only [f] at h'
      · rfl
      · exact absurd h' hlh
      · exact absurd h' (hl j)
      · exact absurd h'.symm hlh
      · rfl
      · exact absurd h' (hh j)
      · exact absurd h'.symm (hl i)
      · exact absurd h'.symm (hh i)
      · rw [mid221_injective h']
    · rintro ⟨w, h1, h2⟩
      rcases icc221_cases w h1 h2 with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some none, rfl⟩
      · exact ⟨some (some i), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

/-- (I4) Proposition 3 of ANS-257: `[a|b|c|ab, ab|abc] ⊆ V_(2,2,1)` is not order isomorphic to any
lower interval `[0̂, z]` of any `V_t` (any colour type, any multiset `t`). -/
theorem icc221_not_iso_lower_interval {β : Type*} (t : Multiset β) (z : MultisetPartition t) :
    IsEmpty (Set.Iic z ≃o Set.Icc lo221 hi221) := by
  constructor
  intro e
  have hm : ∀ i, mid221 i ∈ Set.Icc lo221 hi221 :=
    fun i => ⟨lo221_le_mid221 i, mid221_le_hi221 i⟩
  have hlo : lo221 ∈ Set.Icc lo221 hi221 := ⟨le_rfl, le_trans (lo221_le_mid221 0) (mid221_le_hi221 0)⟩
  have hhi : hi221 ∈ Set.Icc lo221 hi221 := ⟨le_trans (lo221_le_mid221 0) (mid221_le_hi221 0), le_rfl⟩
  let w : Fin 4 → MultisetPartition t := fun i => (e.symm ⟨mid221 i, hm i⟩).1
  have hw : Function.Injective w := by
    intro i j h
    apply mid221_injective
    have := e.symm.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  have hlow : ∀ i, botP t < w i := by
    intro i
    have h1 : e.symm ⟨lo221, hlo⟩ < e.symm ⟨mid221 i, hm i⟩ :=
      e.symm.strictMono (show (⟨lo221, hlo⟩ : Set.Icc lo221 hi221) < ⟨mid221 i, hm i⟩ from
        lo221_lt_mid221 i)
    exact lt_of_le_of_lt (botP_le _) h1
  have hhigh : ∀ i, w i < z := by
    intro i
    have h1 : e.symm ⟨mid221 i, hm i⟩ < e.symm ⟨hi221, hhi⟩ :=
      e.symm.strictMono (show (⟨mid221 i, hm i⟩ : Set.Icc lo221 hi221) < ⟨hi221, hhi⟩ from
        mid221_lt_hi221 i)
    exact lt_of_lt_of_le h1 (e.symm ⟨hi221, hhi⟩).2
  refine lower_interval_obstruction z ?_ w hw hlow hhigh
  intro a b c d hab hbc hcd hdz
  have hcz : c ≤ z := le_trans hcd.le hdz
  have hbz : b ≤ z := le_trans hbc.le hcz
  have haz : a ≤ z := le_trans hab.le hbz
  have k1 : e ⟨a, haz⟩ < e ⟨b, hbz⟩ := e.strictMono (show (⟨a, haz⟩ : Set.Iic z) < ⟨b, hbz⟩ from hab)
  have k2 : e ⟨b, hbz⟩ < e ⟨c, hcz⟩ := e.strictMono (show (⟨b, hbz⟩ : Set.Iic z) < ⟨c, hcz⟩ from hbc)
  have k3 : e ⟨c, hcz⟩ < e ⟨d, hdz⟩ := e.strictMono (show (⟨c, hcz⟩ : Set.Iic z) < ⟨d, hdz⟩ from hcd)
  exact icc221_no_chain3 _ _ _ _ (e ⟨a, haz⟩).2.1 k1 k2 k3 (e ⟨d, hdz⟩).2.2

/-! ### (I5) The example of paper 1: same multiplicity type, different upper intervals

`x = a|b|c|ab ∈ V_(2,2,1)` (this is `lo221`) and `y = 0̂ ∈ V_(1,1,1,1)` both have four distinct
blocks. The blocks of `y` are free, those of `x` are not (`{a, b}` and `{ab}`), so `[x, 1̂]` is not
isomorphic to `[y, 1̂] ≅ Π_4` (by theorem 1; paper 1 counts 14 and 15 elements, the counts are not
formalized here). -/

/-- The colours `0, 1, 2, 3`. -/
def s1111 : Multiset (Fin 4) := {0, 1, 2, 3}

/-- The renaming `{0} ↦ a, {1} ↦ b, {2} ↦ c, {3} ↦ ab` of the blocks. -/
def rename1111 (B : Multiset (Fin 4)) : Multiset (Fin 3) :=
  if B = {0} then {0} else if B = {1} then {1} else if B = {2} then {2} else {0, 1}

theorem lo221_not_free : ¬ Free lo221.blocks := by
  intro h
  have := h {{0}, {1}} {{0, 1}} (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  revert this
  decide

theorem rename1111_injOn : Set.InjOn rename1111 {B | B ∈ (botP s1111).blocks} := by
  have key : ∀ B ∈ (botP s1111).blocks, ∀ C ∈ (botP s1111).blocks,
      rename1111 B = rename1111 C → B = C := by decide
  exact fun B hB C hC h => key B hB C hC h

theorem rename1111_map : (botP s1111).blocks.map rename1111 = lo221.blocks := by decide

/-- (I5) Same multiplicity type (four distinct blocks, `V(x.blocks) ≃o V(y.blocks)`), but
`[x, 1̂]` and `[y, 1̂]` are not order isomorphic. -/
theorem upper_interval_not_determined_by_type :
    lo221.blocks.Nodup ∧ (botP s1111).blocks.Nodup ∧
      Nonempty (MultisetPartition (botP s1111).blocks ≃o MultisetPartition lo221.blocks) ∧
      IsEmpty (Set.Ici (botP s1111) ≃o Set.Ici lo221) ∧
      IsEmpty (Set.Ici lo221 ≃o Set.Ici (botP s1111)) := by
  have hne := upper_interval_not_iso_of_rename (botP s1111) lo221 (free_botP s1111)
    lo221_not_free rename1111 rename1111_injOn rename1111_map
  refine ⟨by decide, by decide, ?_, hne, ⟨fun e => hne.false e.symm⟩⟩
  obtain ⟨g⟩ := multisetPartition_map_iso (botP s1111).blocks rename1111 rename1111_injOn
  rw [rename1111_map] at g
  exact ⟨g⟩

/-- (I5, sizes) `|[x, 1̂]| < |[y, 1̂]|` for the example `x = a|b|c|ab ∈ V_(2,2,1)`,
`y = 0̂ ∈ V_(1,1,1,1)` (the counts 14 and 15 of paper 1 are not computed here). -/
theorem upper_interval_card_lt :
    Nat.card (Set.Ici lo221) < Nat.card (Set.Ici (botP s1111)) := by
  obtain ⟨g⟩ := multisetPartition_map_iso (botP s1111).blocks rename1111 rename1111_injOn
  rw [rename1111_map] at g
  have h1 := (card_Ici_le lo221).1
  have h2 : Nat.card (Set.Ici lo221) ≠ Nat.card (MultisetPartition lo221.blocks) :=
    fun h => lo221_not_free ((card_Ici_le lo221).2.mp h)
  have h3 : Nat.card (MultisetPartition lo221.blocks) =
      Nat.card (MultisetPartition (botP s1111).blocks) := (Nat.card_congr g.toEquiv).symm
  have h4 := ((card_Ici_le (botP s1111)).2.mpr (free_botP s1111))
  omega

end OMA.S_oeis_a369713

/-! ## Interval rigidity (ANS-261): covers, lemma LC and rigidity of lower intervals

New material. A block is *non-unit* if it has at least two elements. An element of `V_s` is
*simple* if it has exactly one non-unit block. Lemma LC of ANS-261: two elements with at least two
non-unit blocks each and the same lower covers are equal. Consequence: an isomorphism of lower
intervals that fixes every simple element is the identity. -/

namespace OMA.S_oeis_a369713

section rigidity

variable {α : Type*}

/-- The non-unit blocks (blocks with at least two elements). -/
def nonunit (B : Multiset (Multiset α)) : Multiset (Multiset α) :=
  B.filter (fun D => 2 ≤ D.card)

/-- `w` is simple: it has exactly one non-unit block. -/
def IsSimple {s : Multiset α} (w : MultisetPartition s) : Prop :=
  (nonunit w.blocks).card = 1

/-- `w` has at least two non-unit blocks ("not simple" in lemma LC of ANS-261). -/
def IsMulti {s : Multiset α} (w : MultisetPartition s) : Prop :=
  2 ≤ (nonunit w.blocks).card

/-! ### Covers -/

/-- Splitting one block `P + Q` into `P` and `Q` refines. -/
theorem prefines_split (P Q : Multiset α) (R : Multiset (Multiset α)) :
    PRefines (P ::ₘ Q ::ₘ R) ((P + Q) ::ₘ R) := by
  refine ⟨{P, Q} ::ₘ R.map (fun B => {B}), ?_, ?_⟩
  · rw [Multiset.sum_cons, Multiset.sum_map_singleton]
    simp
  · rw [Multiset.map_cons, Multiset.map_map]
    congr 1
    · simp
    · conv_rhs => rw [← Multiset.map_id R]
      exact Multiset.map_congr rfl (fun B _ => by simp)

theorem card_sum_le_of_card_le_one (c : Multiset (Multiset (Multiset α)))
    (h : ∀ G ∈ c, G.card ≤ 1) : c.sum.card ≤ c.card := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons G c ih =>
    have h1 := h G (by simp)
    have h2 := ih (fun H hH => h H (by simp [hH]))
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons]
    omega

/-- If `Z` refines `W` with more blocks, two blocks of `Z` can be merged and the result still
refines `W`. -/
theorem prefines_merge {Z W : Multiset (Multiset α)} (h : PRefines Z W)
    (hc : W.card < Z.card) :
    ∃ P Q R, Z = P ::ₘ Q ::ₘ R ∧ PRefines ((P + Q) ::ₘ R) W := by
  obtain ⟨c, rfl, rfl⟩ := h
  have hG : ∃ G ∈ c, 2 ≤ G.card := by
    by_contra hcon
    push Not at hcon
    have := card_sum_le_of_card_le_one c (fun G hG => by have := hcon G hG; omega)
    simp only [Multiset.card_map] at hc
    omega
  obtain ⟨G, hGc, hG2⟩ := hG
  obtain ⟨c0, rfl⟩ := Multiset.exists_cons_of_mem hGc
  obtain ⟨P, hP⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < G.card)
  obtain ⟨G1, rfl⟩ := Multiset.exists_cons_of_mem hP
  obtain ⟨Q, hQ⟩ := Multiset.card_pos_iff_exists_mem.mp
    (by simp only [Multiset.card_cons] at hG2; omega : 0 < G1.card)
  obtain ⟨G0, rfl⟩ := Multiset.exists_cons_of_mem hQ
  refine ⟨P, Q, G0 + c0.sum, by simp, ((P + Q) ::ₘ G0) ::ₘ c0, by simp, ?_⟩
  simp [add_assoc]

/-- Characterisation of covers in `V_s`: `z ⋖ w` iff `w` arises from `z` by merging two blocks. -/
theorem covBy_iff_split {s : Multiset α} (z w : MultisetPartition s) :
    z ⋖ w ↔ ∃ P Q R, P ≠ 0 ∧ Q ≠ 0 ∧ z.blocks = P ::ₘ Q ::ₘ R ∧ w.blocks = (P + Q) ::ₘ R := by
  constructor
  · intro hcov
    have hlt := hcov.lt
    have hcard := card_lt_of_lt hlt
    obtain ⟨P, Q, R, hz, hw⟩ := prefines_merge (hlt.le : PRefines z.blocks w.blocks) hcard
    have hP : P ≠ 0 := z.blocks_ne_zero P (by rw [hz]; simp)
    have hQ : Q ≠ 0 := z.blocks_ne_zero Q (by rw [hz]; simp)
    let y : MultisetPartition s :=
      ⟨(P + Q) ::ₘ R, by
        rw [← z.sum_blocks, hz]
        simp [add_assoc], by
        intro B hB
        rcases Multiset.mem_cons.mp hB with rfl | hB
        · intro h0
          exact hP (by simpa using congrArg (fun X => X) (add_eq_zero.mp h0).1)
        · exact z.blocks_ne_zero B (by rw [hz]; simp [hB])⟩
    have hzy : z ≤ y := by
      show PRefines z.blocks ((P + Q) ::ₘ R)
      rw [hz]
      exact prefines_split P Q R
    have hyw : y ≤ w := hw
    have hzy' : z < y := by
      refine lt_of_le_of_ne hzy ?_
      intro he
      have := congrArg (fun t : MultisetPartition s => t.blocks.card) he
      simp only [y, hz, Multiset.card_cons] at this
      omega
    have hyw' : y = w := by
      by_contra hne
      exact hcov.2 hzy' (lt_of_le_of_ne hyw hne)
    exact ⟨P, Q, R, hP, hQ, hz, by rw [← hyw']⟩
  · rintro ⟨P, Q, R, hP, hQ, hz, hw⟩
    have hle : z ≤ w := by
      show PRefines z.blocks w.blocks
      rw [hz, hw]
      exact prefines_split P Q R
    have hcz : z.blocks.card = w.blocks.card + 1 := by rw [hz, hw]; simp
    refine ⟨lt_of_le_of_ne hle (fun h => by rw [h] at hcz; omega), ?_⟩
    intro y h1 h2
    have := card_lt_of_lt h1
    have := card_lt_of_lt h2
    omega

/-- Covers in `V_s` are exactly the relations `z ≤ w` with one block more. -/
theorem covBy_iff_card {s : Multiset α} (z w : MultisetPartition s) :
    z ⋖ w ↔ z ≤ w ∧ z.blocks.card = w.blocks.card + 1 := by
  constructor
  · intro h
    obtain ⟨P, Q, R, -, -, hz, hw⟩ := (covBy_iff_split z w).mp h
    exact ⟨h.le, by rw [hz, hw]; simp⟩
  · rintro ⟨hle, hc⟩
    refine ⟨lt_of_le_of_ne hle (fun h => by rw [h] at hc; omega), ?_⟩
    intro y h1 h2
    have := card_lt_of_lt h1
    have := card_lt_of_lt h2
    omega

/-- Every splitting of a block of `w` into two nonempty parts gives a lower cover. -/
theorem exists_cover_of_split {s : Multiset α} (w : MultisetPartition s) {P Q : Multiset α}
    {R : Multiset (Multiset α)} (hP : P ≠ 0) (hQ : Q ≠ 0) (hw : w.blocks = (P + Q) ::ₘ R) :
    ∃ z : MultisetPartition s, z.blocks = P ::ₘ Q ::ₘ R ∧ z ⋖ w := by
  let z : MultisetPartition s :=
    ⟨P ::ₘ Q ::ₘ R, by
      rw [← w.sum_blocks, hw]
      simp [add_assoc], by
      intro B hB
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact hP
      rcases Multiset.mem_cons.mp hB with rfl | hB
      · exact hQ
      · exact w.blocks_ne_zero B (by rw [hw]; simp [hB])⟩
  exact ⟨z, rfl, (covBy_iff_split z w).mpr ⟨P, Q, R, hP, hQ, rfl, hw⟩⟩

/-- A block of a finer partition lies inside a block of a coarser one. -/
theorem exists_block_le_of_le {s : Multiset α} {z w : MultisetPartition s} (h : z ≤ w)
    {B : Multiset α} (hB : B ∈ z.blocks) : ∃ B' ∈ w.blocks, B ≤ B' := by
  obtain ⟨c, hc, hc'⟩ := (h : PRefines z.blocks w.blocks)
  rw [← hc] at hB
  obtain ⟨G, hG, hBG⟩ := Multiset.mem_join.mp hB
  exact ⟨G.sum, by rw [← hc']; exact Multiset.mem_map_of_mem _ hG, Multiset.le_sum_of_mem hBG⟩

/-! ### Lemma LC -/

/-- With two non-unit blocks, removing any one block leaves a non-unit block. -/
theorem exists_nonunit_erase [DecidableEq α] {B : Multiset (Multiset α)}
    (hB : 2 ≤ (nonunit B).card) {E : Multiset α} (hE : E ∈ B) :
    ∃ F ∈ B.erase E, 2 ≤ F.card := by
  have e : B = E ::ₘ B.erase E := (Multiset.cons_erase hE).symm
  have h1 : (nonunit B).card ≤ (nonunit (B.erase E)).card + 1 := by
    conv_lhs => rw [e]
    unfold nonunit
    rw [Multiset.filter_cons]
    split_ifs <;> simp
  obtain ⟨F, hF⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (nonunit (B.erase E)).card)
  exact ⟨F, Multiset.mem_of_mem_filter hF, (Multiset.mem_filter.mp hF).2⟩

/-- Step (1) of lemma LC: if every lower cover of `w` lies below `w'`, every block of `w` lies in
a block of `w'`. -/
theorem block_le_of_covers_le {s : Multiset α} {w w' : MultisetPartition s} (hw : IsMulti w)
    (h : ∀ z, z ⋖ w → z ≤ w') {E : Multiset α} (hE : E ∈ w.blocks) :
    ∃ E' ∈ w'.blocks, E ≤ E' := by
  classical
  obtain ⟨F, hF, hF2⟩ := exists_nonunit_erase hw hE
  obtain ⟨R0, hR0⟩ := Multiset.exists_cons_of_mem hF
  obtain ⟨f, hf⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < F.card)
  obtain ⟨F0, rfl⟩ := Multiset.exists_cons_of_mem hf
  have hF0 : F0 ≠ 0 := by
    intro h0
    simp [h0] at hF2
  have hwb : w.blocks = ({f} + F0) ::ₘ E ::ₘ R0 := by
    rw [← Multiset.cons_erase hE, hR0, Multiset.singleton_add, Multiset.cons_swap]
  obtain ⟨l, hl, hlw⟩ := exists_cover_of_split w (Multiset.singleton_ne_zero f) hF0 hwb
  exact exists_block_le_of_le (h l hlw) (by rw [hl]; simp)

/-- In a cover `z ⋖ w` written as a split, each block type loses at most one copy. -/
theorem count_le_of_split {P Q X : Multiset α} {R : Multiset (Multiset α)} [DecidableEq α] :
    Multiset.count X ((P + Q) ::ₘ R) ≤ Multiset.count X (P ::ₘ Q ::ₘ R) + 1 := by
  rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_cons]
  split_ifs <;> omega

theorem count_le_of_split_ne {P Q X : Multiset α} {R : Multiset (Multiset α)} [DecidableEq α]
    (hX : X ≠ P + Q) :
    Multiset.count X ((P + Q) ::ₘ R) ≤ Multiset.count X (P ::ₘ Q ::ₘ R) := by
  rw [Multiset.count_cons_of_ne hX, Multiset.count_cons, Multiset.count_cons]
  split_ifs <;> omega

/-- **Lemma LC** (ANS-261): two elements of `V_s` with at least two non-unit blocks each and the
same lower covers are equal. -/
theorem eq_of_lowerCovers_eq {s : Multiset α} {w w' : MultisetPartition s} (hw : IsMulti w)
    (hw' : IsMulti w') (h : ∀ z, z ⋖ w ↔ z ⋖ w') : w = w' := by
  classical
  have h1 : ∀ E ∈ w.blocks, ∃ E' ∈ w'.blocks, E ≤ E' :=
    fun E hE => block_le_of_covers_le hw (fun z hz => ((h z).mp hz).le) hE
  have h2 : ∀ E ∈ w'.blocks, ∃ E' ∈ w.blocks, E ≤ E' :=
    fun E hE => block_le_of_covers_le hw' (fun z hz => ((h z).mpr hz).le) hE
  have hne : w.blocks ≠ 0 := by
    intro h0
    unfold IsMulti nonunit at hw
    rw [h0] at hw
    simp at hw
  obtain ⟨E, hE, hEmax⟩ := Multiset.exists_max_image Multiset.card hne
  -- every block of `w'` has at most the size of `E`
  have hmax' : ∀ B ∈ w'.blocks, B.card ≤ E.card := by
    intro B hB
    obtain ⟨B', hB', hBB'⟩ := h2 B hB
    exact (Multiset.card_le_card hBB').trans (hEmax B' hB')
  obtain ⟨E', hE', hEE'⟩ := h1 E hE
  have hEE : E = E' := Multiset.eq_of_le_of_card_le hEE' (hmax' E' hE')
  subst hEE
  -- `E` has at least two elements
  have hE2 : 2 ≤ E.card := by
    obtain ⟨D, hD⟩ := Multiset.card_pos_iff_exists_mem.mp (by unfold IsMulti at hw; omega :
      0 < (nonunit w.blocks).card)
    exact (Multiset.mem_filter.mp hD).2.trans (hEmax D (Multiset.mem_of_mem_filter hD))
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < E.card)
  obtain ⟨E0, hE0⟩ := Multiset.exists_cons_of_mem he
  have hE0c : E0.card + 1 = E.card := by rw [hE0]; simp
  have hE0ne : E0 ≠ 0 := by
    intro h0
    rw [h0] at hE0c
    simp at hE0c
    omega
  have hEsplit : E = {e} + E0 := by rw [hE0, Multiset.singleton_add]
  set R := w.blocks.erase E with hR
  set R' := w'.blocks.erase E with hR'
  have hwR : w.blocks = E ::ₘ R := (Multiset.cons_erase hE).symm
  have hwR' : w'.blocks = E ::ₘ R' := (Multiset.cons_erase hE').symm
  have hwE : w.blocks = ({e} + E0) ::ₘ R := by rw [← hEsplit]; exact hwR
  have hwE' : w'.blocks = ({e} + E0) ::ₘ R' := by rw [← hEsplit]; exact hwR'
  obtain ⟨z0, hz0, hz0w⟩ := exists_cover_of_split w (Multiset.singleton_ne_zero e) hE0ne hwE
  obtain ⟨z0', hz0', hz0w'⟩ := exists_cover_of_split w' (Multiset.singleton_ne_zero e) hE0ne hwE'
  have hEne1 : E ≠ {e} := by
    intro h0
    rw [h0] at hE2
    simp at hE2
  have hEne0 : E ≠ E0 := by
    intro h0
    rw [← h0] at hE0c
    omega
  have hcz0 : Multiset.count E z0.blocks = Multiset.count E R := by
    rw [hz0, Multiset.count_cons_of_ne hEne1, Multiset.count_cons_of_ne hEne0]
  have hcz0' : Multiset.count E z0'.blocks = Multiset.count E R' := by
    rw [hz0', Multiset.count_cons_of_ne hEne1, Multiset.count_cons_of_ne hEne0]
  -- the other cover relation, written as a split
  obtain ⟨P, Q, T, hP, hQ, hzT, hwT⟩ := (covBy_iff_split z0 w').mp ((h z0).mp hz0w)
  obtain ⟨P', Q', T', hP', hQ', hzT', hwT'⟩ := (covBy_iff_split z0' w).mp ((h z0').mpr hz0w')
  -- the multiplicities of `E` agree
  have hmu1 : Multiset.count E R' ≤ Multiset.count E R := by
    have := @count_le_of_split _ P Q E T _
    rw [← hwT, ← hzT, hcz0, hwR', Multiset.count_cons_self] at this
    omega
  have hmu2 : Multiset.count E R ≤ Multiset.count E R' := by
    have := @count_le_of_split _ P' Q' E T' _
    rw [← hwT', ← hzT', hcz0', hwR, Multiset.count_cons_self] at this
    omega
  -- the split blocks are `E`
  have hPQ : P + Q = E := by
    by_contra hne
    have := @count_le_of_split_ne _ P Q E T _ (Ne.symm hne)
    rw [← hwT, ← hzT, hcz0, hwR', Multiset.count_cons_self] at this
    omega
  have hPQ' : P' + Q' = E := by
    by_contra hne
    have := @count_le_of_split_ne _ P' Q' E T' _ (Ne.symm hne)
    rw [← hwT', ← hzT', hcz0', hwR, Multiset.count_cons_self] at this
    omega
  have hTR : T = R' := by
    rw [hwR', hPQ] at hwT
    exact (Multiset.cons_inj_right E).mp hwT.symm
  have hTR' : T' = R := by
    rw [hwR, hPQ'] at hwT'
    exact (Multiset.cons_inj_right E).mp hwT'.symm
  rw [hz0, hTR] at hzT
  rw [hz0', hTR'] at hzT'
  -- adding the two relations and cancelling `R + R'`
  have key : ({e} ::ₘ E0 ::ₘ {e} ::ₘ {E0} : Multiset (Multiset α)) + (R + R') =
      (P' ::ₘ Q' ::ₘ P ::ₘ {Q}) + (R + R') := by
    have := congrArg₂ (· + ·) hzT hzT'
    simp only [Multiset.cons_add, Multiset.add_cons] at this
    rw [add_comm R' R] at this
    simp only [Multiset.cons_add, Multiset.singleton_add]
    exact this
  have key2 := add_right_cancel key
  have hPmem : P ∈ ({e} ::ₘ E0 ::ₘ {e} ::ₘ {E0} : Multiset (Multiset α)) := by rw [key2]; simp
  have hPcases : P = {e} ∨ P = E0 := by simp at hPmem; tauto
  apply MultisetPartition.ext
  rw [hwR, hwR']
  congr 1
  rcases hPcases with rfl | rfl
  · have hQ0 : Q = E0 := by
      have : {e} + Q = {e} + E0 := by rw [hPQ, hEsplit]
      exact add_left_cancel this
    subst hQ0
    exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hzT)
  · have hQ0 : Q = {e} := by
      have : P + Q = P + {e} := by rw [hPQ, hEsplit, add_comm]
      exact add_left_cancel this
    subst hQ0
    rw [Multiset.cons_swap] at hzT
    exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hzT)

/-- Lemma LC in terms of the sets of lower covers. -/
theorem eq_of_lowerCoverSet_eq {s : Multiset α} {w w' : MultisetPartition s} (hw : IsMulti w)
    (hw' : IsMulti w') (h : {z | z ⋖ w} = {z | z ⋖ w'}) : w = w' :=
  eq_of_lowerCovers_eq hw hw' (fun z => by
    have := congrArg (z ∈ ·) h
    simpa using this)

end rigidity

end OMA.S_oeis_a369713

/-! ### Rigidity of lower intervals (corollary of lemma LC) -/

namespace OMA.S_oeis_a369713

section rigidity2

variable {α : Type*}

/-- `0̂` is the only element without non-unit blocks. -/
theorem nonunit_card_eq_zero_iff {s : Multiset α} (z : MultisetPartition s) :
    (nonunit z.blocks).card = 0 ↔ z = botP s := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨D, hD, hD2⟩ := exists_big_block z hne
    have : D ∈ nonunit z.blocks := Multiset.mem_filter.mpr ⟨hD, hD2⟩
    rw [Multiset.card_eq_zero.mp h] at this
    simp at this
  · rintro rfl
    apply Multiset.card_eq_zero.mpr
    apply Multiset.filter_eq_nil.mpr
    intro D hD
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hD
    simp

/-- Covers in a lower interval are covers in `V_s`. -/
theorem iic_covBy_iff {s : Multiset α} {x : MultisetPartition s} (a b : Set.Iic x) :
    a ⋖ b ↔ (a : MultisetPartition s) ⋖ b := by
  constructor
  · intro h
    exact ⟨Subtype.coe_lt_coe.mpr h.lt, fun c h1 h2 => h.2 (c := ⟨c, h2.le.trans b.2⟩)
      (Subtype.coe_lt_coe.mp h1) (Subtype.coe_lt_coe.mp h2)⟩
  · intro h
    exact ⟨Subtype.coe_lt_coe.mp h.lt, fun c h1 h2 =>
      h.2 (Subtype.coe_lt_coe.mpr h1) (Subtype.coe_lt_coe.mpr h2)⟩

/-- An isomorphism of lower intervals maps `0̂` to `0̂`. -/
theorem iic_iso_botP {s : Multiset α} {x y : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic y)
    (z : Set.Iic x) (hz : z.1 = botP s) : (Θ z).1 = botP s := by
  apply le_antisymm _ (botP_le _)
  have h1 : z ≤ Θ.symm ⟨botP s, botP_le y⟩ := by
    show z.1 ≤ (Θ.symm _).1
    rw [hz]
    exact botP_le _
  have := Θ.monotone h1
  rw [Θ.apply_symm_apply] at this
  exact this

/-- **Rigidity** (from lemma LC): an isomorphism `[0̂,x] ≅ [0̂,y]` of lower intervals of `V_s` that
fixes every simple element, in both directions, fixes every element. -/
theorem iic_iso_val_eq {s : Multiset α} {x y : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → (Θ z).1 = z.1)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → (Θ.symm z).1 = z.1) :
    ∀ z : Set.Iic x, (Θ z).1 = z.1 := by
  intro z
  induction z using WellFoundedLT.induction with
  | _ z ih =>
  by_cases hz0 : (nonunit z.1.blocks).card = 0
  · rw [iic_iso_botP Θ z ((nonunit_card_eq_zero_iff z.1).mp hz0),
      (nonunit_card_eq_zero_iff z.1).mp hz0]
  by_cases hz1 : (nonunit z.1.blocks).card = 1
  · exact h1 z hz1
  have hzm : IsMulti z.1 := by unfold IsMulti; omega
  have hw0 : (nonunit (Θ z).1.blocks).card ≠ 0 := by
    intro h
    have := iic_iso_botP Θ.symm (Θ z) ((nonunit_card_eq_zero_iff _).mp h)
    rw [Θ.symm_apply_apply] at this
    exact hz0 ((nonunit_card_eq_zero_iff _).mpr this)
  have hw1 : (nonunit (Θ z).1.blocks).card ≠ 1 := by
    intro h
    have := h2 (Θ z) h
    rw [Θ.symm_apply_apply] at this
    rw [← this] at h
    exact hz1 h
  have hwm : IsMulti (Θ z).1 := by unfold IsMulti; omega
  apply eq_of_lowerCovers_eq hwm hzm
  intro u
  constructor
  · intro hu
    let V : Set.Iic y := ⟨u, hu.le.trans (Θ z).2⟩
    have hV : V ⋖ Θ z := (iic_covBy_iff V (Θ z)).mpr hu
    have hV' : Θ.symm V ⋖ z := by
      have := (apply_covBy_apply_iff Θ.symm).mpr hV
      rwa [Θ.symm_apply_apply] at this
    have e := ih (Θ.symm V) hV'.lt
    rw [Θ.apply_symm_apply] at e
    have := (iic_covBy_iff _ _).mp hV'
    rw [← e] at this
    exact this
  · intro hu
    let U : Set.Iic x := ⟨u, hu.le.trans z.2⟩
    have hU : U ⋖ z := (iic_covBy_iff U z).mpr hu
    have e := ih U hU.lt
    have := (iic_covBy_iff _ _).mp ((apply_covBy_apply_iff Θ).mpr hU)
    rw [e] at this
    exact this

/-- Under the hypotheses of `iic_iso_val_eq`, the two lower intervals coincide: `x = y`. -/
theorem eq_of_iic_iso_fix_simple {s : Multiset α} {x y : MultisetPartition s}
    (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → (Θ z).1 = z.1)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → (Θ.symm z).1 = z.1) : x = y := by
  have hv := iic_iso_val_eq Θ h1 h2
  have hv' := iic_iso_val_eq Θ.symm h2 (by simpa using h1)
  apply le_antisymm
  · have := (Θ ⟨x, Set.mem_Iic.mpr le_rfl⟩).2
    rwa [hv] at this
  · have := (Θ.symm ⟨y, Set.mem_Iic.mpr le_rfl⟩).2
    rwa [hv'] at this

/-- **Rigidity, automorphism form** (L2): an automorphism of a lower interval `[0̂,x]` of `V_s`
that fixes every simple element is the identity. -/
theorem iic_aut_eq_refl {s : Multiset α} {x : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic x)
    (h : ∀ z : Set.Iic x, IsSimple z.1 → Θ z = z) : Θ = OrderIso.refl _ := by
  have h2 : ∀ z : Set.Iic x, IsSimple z.1 → (Θ.symm z).1 = z.1 := by
    intro z hz
    rw [(Θ.symm_apply_eq).mpr (h z hz).symm]
  refine DFunLike.ext _ _ (fun z => Subtype.ext ?_)
  exact iic_iso_val_eq Θ (fun z hz => by rw [h z hz]) h2 z

/-- Two isomorphisms of lower intervals that agree on all simple elements are equal. -/
theorem iic_iso_ext_of_simple {s : Multiset α} {x y : MultisetPartition s}
    (Φ Ψ : Set.Iic x ≃o Set.Iic y) (h : ∀ z : Set.Iic x, IsSimple z.1 → Φ z = Ψ z) : Φ = Ψ := by
  have := iic_aut_eq_refl (Φ.trans Ψ.symm) (fun z hz => by
    simp [h z hz])
  refine DFunLike.ext _ _ (fun z => ?_)
  have e := congrArg (fun F => F z) this
  simp only [OrderIso.trans_apply, OrderIso.refl_apply] at e
  calc Φ z = Ψ (Ψ.symm (Φ z)) := (Ψ.apply_symm_apply _).symm
    _ = Ψ z := by rw [e]

end rigidity2

end OMA.S_oeis_a369713

/-! ### Simple lower covers of an element with two non-unit blocks (step of theorem C) -/

namespace OMA.S_oeis_a369713

section simplecovers

variable {α : Type*}

theorem nonunit_card_cons (B : Multiset α) (T : Multiset (Multiset α)) :
    (nonunit (B ::ₘ T)).card = (if 2 ≤ B.card then 1 else 0) + (nonunit T).card := by
  unfold nonunit
  rw [Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

/-- (L3) If `x` has at least two non-unit blocks and `z ⋖ x` is simple, then `x` has exactly two
non-unit blocks `D, G` with `|D| = 2`, and `z` is obtained by splitting `D` into singletons. -/
theorem simple_lowerCover_form {s : Multiset α} {x z : MultisetPartition s} (hx : IsMulti x)
    (hz : IsSimple z) (hzx : z ⋖ x) :
    ∃ D G R, D.card = 2 ∧ 2 ≤ G.card ∧ (∀ B ∈ R, B.card = 1) ∧
      x.blocks = D ::ₘ G ::ₘ R ∧ z.blocks = singletons D + G ::ₘ R := by
  obtain ⟨P, Q, T, hP, hQ, hzb, hxb⟩ := (covBy_iff_split z x).mp hzx
  unfold IsSimple at hz
  unfold IsMulti at hx
  rw [hzb, nonunit_card_cons, nonunit_card_cons] at hz
  rw [hxb, nonunit_card_cons] at hx
  have hP1 := Multiset.card_pos.mpr hP
  have hQ1 := Multiset.card_pos.mpr hQ
  have hPQ : 2 ≤ (P + Q).card := by rw [Multiset.card_add]; omega
  rw [if_pos hPQ] at hx
  have hP2 : P.card = 1 := by split_ifs at hz <;> omega
  have hQ2 : Q.card = 1 := by split_ifs at hz <;> omega
  have hT : (nonunit T).card = 1 := by split_ifs at hz <;> omega
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hP2
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hQ2
  obtain ⟨G, hG⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (nonunit T).card)
  have hGT := Multiset.mem_of_mem_filter hG
  have hG2 := (Multiset.mem_filter.mp hG).2
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hGT
  rw [nonunit_card_cons, if_pos hG2] at hT
  have hR : ∀ B ∈ R, B.card = 1 := by
    intro B hB
    have h0 := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp (by omega :
      (nonunit R).card = 0)) B hB
    have hB0 : B ≠ 0 := x.blocks_ne_zero B (by rw [hxb]; simp [hB])
    have := Multiset.card_pos.mpr hB0
    omega
  refine ⟨{a} + {b}, G, R, by simp, hG2, hR, hxb, ?_⟩
  rw [hzb, singletons, Multiset.singleton_add, Multiset.map_cons, Multiset.map_singleton,
    Multiset.cons_add, Multiset.singleton_add]

/-- (L3) Uniqueness: if a simple lower cover `z` of `x` (with at least two non-unit blocks) has a
block with at least three elements, it is the only simple lower cover of `x`. -/
theorem simple_lowerCover_unique {s : Multiset α} {x z z' : MultisetPartition s} (hx : IsMulti x)
    (hz : IsSimple z) (hz' : IsSimple z') (hzx : z ⋖ x) (hz'x : z' ⋖ x)
    (h3 : ∃ G ∈ z.blocks, 3 ≤ G.card) : z = z' := by
  obtain ⟨D, G, R, hD, hG, hR, hxb, hzb⟩ := simple_lowerCover_form hx hz hzx
  obtain ⟨D', G', R', hD', hG', hR', hxb', hzb'⟩ := simple_lowerCover_form hx hz' hz'x
  have hsing : ∀ B ∈ singletons D, B.card = 1 := by
    intro B hB
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB
    simp
  have hG3 : 3 ≤ G.card := by
    obtain ⟨B, hB, hB3⟩ := h3
    rw [hzb] at hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · rw [hsing B hB] at hB3; omega
    rcases Multiset.mem_cons.mp hB with rfl | hB
    · exact hB3
    · rw [hR B hB] at hB3; omega
  have hDD : D' = D := by
    have hmem : D' ∈ D ::ₘ G ::ₘ R := by rw [← hxb, hxb']; simp
    rcases Multiset.mem_cons.mp hmem with h | hmem
    · exact h
    rcases Multiset.mem_cons.mp hmem with h | hmem
    · rw [h] at hD'; omega
    · rw [hR D' hmem] at hD'; omega
  subst hDD
  have hGR : G ::ₘ R = G' ::ₘ R' := (Multiset.cons_inj_right D').mp (hxb.symm.trans hxb')
  apply MultisetPartition.ext
  rw [hzb, hzb', hGR]

end simplecovers

end OMA.S_oeis_a369713

/-! ### The non-unit model (lemma 1 of ANS-259) and theorem I

An element of `V_s` is determined by its non-unit blocks, and `z ≤ z'` holds iff the non-unit
blocks of `z` can be packed into those of `z'` (`Pack`). A map `ψ` on monomials satisfying the sum
condition (a) and the multiset condition (b) of theorem I induces an isomorphism of lower
intervals. -/

namespace OMA.S_oeis_a369713

section model

variable {α β : Type*}

/-- `Pack Z W`: the elements of `Z` can be distributed into the elements of `W`, each `E ∈ W`
receiving a (possibly empty) group with sum `≤ E`. -/
def Pack (Z W : Multiset (Multiset α)) : Prop :=
  ∃ c : Multiset (Multiset (Multiset α)), c.sum = Z ∧ Multiset.Rel (fun G E => G.sum ≤ E) c W

theorem rel_sum_le {c : Multiset (Multiset (Multiset α))} {W : Multiset (Multiset α)}
    (h : Multiset.Rel (fun G E => G.sum ≤ E) c W) : c.sum.sum ≤ W.sum := by
  induction h with
  | zero => simp
  | cons hGE _ ih =>
    simp only [Multiset.sum_cons, Multiset.sum_add]
    exact add_le_add hGE ih

theorem Pack.sum_le {Z W : Multiset (Multiset α)} (h : Pack Z W) : Z.sum ≤ W.sum := by
  obtain ⟨c, rfl, hr⟩ := h
  exact rel_sum_le hr

theorem sum_map_filter (p : Multiset α → Prop) [DecidablePred p]
    (c : Multiset (Multiset (Multiset α))) :
    (c.map (Multiset.filter p)).sum = Multiset.filter p c.sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons G c ih => simp [ih, Multiset.filter_add]

theorem singletons_add (A B : Multiset α) : singletons (A + B) = singletons A + singletons B :=
  Multiset.map_add _ _ _

theorem tsub_add_tsub_add [DecidableEq α] {a b c d : Multiset α} (h1 : b ≤ a) (h2 : d ≤ c) :
    (a - b) + (c - d) = (a + c) - (b + d) := by
  obtain ⟨a', rfl⟩ := Multiset.le_iff_exists_add.mp h1
  obtain ⟨c', rfl⟩ := Multiset.le_iff_exists_add.mp h2
  rw [add_tsub_cancel_left, add_tsub_cancel_left, add_add_add_comm, add_tsub_cancel_left]

/-- Filling each group with units of the colours missing from its target. -/
theorem fill_groups [DecidableEq α] {c : Multiset (Multiset (Multiset α))}
    {W : Multiset (Multiset α)} (h : Multiset.Rel (fun G E => G.sum ≤ E) c W) :
    ∃ d : Multiset (Multiset (Multiset α)),
      d.sum = c.sum + singletons (W.sum - c.sum.sum) ∧ d.map Multiset.sum = W := by
  induction h with
  | zero => exact ⟨0, by simp [singletons], by simp⟩
  | @cons G E c W hGE hr ih =>
    obtain ⟨d, hd1, hd2⟩ := ih
    refine ⟨(G + singletons (E - G.sum)) ::ₘ d, ?_, ?_⟩
    · rw [Multiset.sum_cons, hd1]
      simp only [Multiset.sum_cons, Multiset.sum_add]
      rw [← tsub_add_tsub_add hGE (rel_sum_le hr), singletons_add]
      abel
    · rw [Multiset.map_cons, hd2, Multiset.sum_add, sum_singletons, add_tsub_cancel_of_le hGE]

/-- An element of `V_s` is its non-unit blocks plus singletons. -/
theorem nonunit_add_units [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) :
    z.blocks = nonunit z.blocks + singletons (s - (nonunit z.blocks).sum) := by
  have h1 := (Multiset.filter_add_not (fun D : Multiset α => 2 ≤ D.card) z.blocks).symm
  have hone : ∀ B ∈ z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card), B.card = 1 := by
    intro B hB
    have h2 := (Multiset.mem_filter.mp hB).2
    have h3 := Multiset.card_pos.mpr (z.blocks_ne_zero B (Multiset.mem_of_mem_filter hB))
    omega
  have h2 := eq_singletons_of_card_one hone
  have hs : s = (nonunit z.blocks).sum +
      (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum := by
    have e : z.blocks.sum = (nonunit z.blocks).sum +
        (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum := by
      rw [nonunit, ← Multiset.sum_add, ← h1]
    rw [z.sum_blocks] at e
    exact e
  have hu : s - (nonunit z.blocks).sum =
      (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum := by
    have := add_tsub_cancel_left (nonunit z.blocks).sum
      (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum
    rwa [← hs] at this
  rw [hu, ← h2]
  exact h1

/-- Two elements of `V_s` with the same non-unit blocks are equal. -/
theorem eq_of_nonunit_eq [DecidableEq α] {s : Multiset α} {z z' : MultisetPartition s}
    (h : nonunit z.blocks = nonunit z'.blocks) : z = z' := by
  apply MultisetPartition.ext
  rw [nonunit_add_units z, nonunit_add_units z', h]

theorem nonunit_le (B : Multiset (Multiset α)) : nonunit B ≤ B := Multiset.filter_le _ _

theorem nonunit_sum_le {s : Multiset α} (z : MultisetPartition s) :
    (nonunit z.blocks).sum ≤ s := by
  have h1 := (Multiset.filter_add_not (fun D : Multiset α => 2 ≤ D.card) z.blocks)
  calc (nonunit z.blocks).sum ≤ (nonunit z.blocks).sum +
        (z.blocks.filter (fun D : Multiset α => ¬ 2 ≤ D.card)).sum := le_add_right le_rfl
    _ = z.blocks.sum := by rw [nonunit, ← Multiset.sum_add, h1]
    _ = s := z.sum_blocks

/-- **Lemma 1 of ANS-259** (non-unit model): `z ≤ z'` iff the non-unit blocks of `z` pack into the
non-unit blocks of `z'`. -/
theorem le_iff_pack [DecidableEq α] {s : Multiset α} (z z' : MultisetPartition s) :
    z ≤ z' ↔ Pack (nonunit z.blocks) (nonunit z'.blocks) := by
  constructor
  · intro h
    obtain ⟨c, hc, hc'⟩ := (h : PRefines z.blocks z'.blocks)
    let p : Multiset α → Prop := fun D => 2 ≤ D.card
    let q : Multiset (Multiset α) → Prop := fun G => 2 ≤ G.sum.card
    refine ⟨(c.filter q).map (Multiset.filter p), ?_, ?_⟩
    · have hsplit := Multiset.filter_add_not q c
      have hzero : ((c.filter (fun G => ¬ q G)).map (Multiset.filter p)).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro X hX
        obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hX
        have hGq := (Multiset.mem_filter.mp hG).2
        apply Multiset.filter_eq_nil.mpr
        intro D hD
        have := Multiset.card_le_card (Multiset.le_sum_of_mem hD)
        simp only [q, p] at hGq ⊢
        omega
      have := sum_map_filter p c
      rw [← hsplit, Multiset.map_add, Multiset.sum_add, hzero, add_zero, hsplit, hc] at this
      exact this
    · rw [nonunit, ← hc', Multiset.filter_map, Multiset.rel_map]
      apply Multiset.rel_refl_of_refl_on
      intro G _
      have h2 := Multiset.filter_add_not p G
      conv_rhs => rw [← h2]
      rw [Multiset.sum_add]
      exact le_add_right le_rfl
  · rintro ⟨c, hc, hr⟩
    obtain ⟨d, hd1, hd2⟩ := fill_groups hr
    show PRefines z.blocks z'.blocks
    set N := nonunit z.blocks
    set N' := nonunit z'.blocks
    have hNN : N.sum ≤ N'.sum := Pack.sum_le ⟨c, hc, hr⟩
    have hN's : N'.sum ≤ s := nonunit_sum_le z'
    refine ⟨d + singletons (singletons (s - N'.sum)), ?_, ?_⟩
    · rw [Multiset.sum_add, sum_singletons, hd1, hc, add_assoc, ← singletons_add, add_comm
        (N'.sum - N.sum), tsub_add_tsub_cancel hN's hNN]
      exact (nonunit_add_units z).symm
    · rw [Multiset.map_add, hd2, singletons, Multiset.map_map]
      conv_rhs => rw [nonunit_add_units z']
      congr 1
      simp [singletons, N']

/-- `D ∈ M(x)`: a non-unit multiset contained in a block of `x`. -/
def InM {s : Multiset α} (x : MultisetPartition s) (D : Multiset α) : Prop :=
  2 ≤ D.card ∧ ∃ B ∈ x.blocks, D ≤ B

theorem inM_of_le {s : Multiset α} {x z : MultisetPartition s} (h : z ≤ x) {D : Multiset α}
    (hD : D ∈ nonunit z.blocks) : InM x D := by
  obtain ⟨B, hB, hDB⟩ := exists_block_le_of_le h (Multiset.mem_of_mem_filter hD)
  exact ⟨(Multiset.mem_filter.mp hD).2, B, hB, hDB⟩

/-- A partition of `s'` with prescribed non-unit blocks. -/
def ofNonunit [DecidableEq β] (s' : Multiset β) (N : Multiset (Multiset β))
    (hN : ∀ E ∈ N, 2 ≤ E.card) (hs : N.sum ≤ s') : MultisetPartition s' :=
  ⟨N + singletons (s' - N.sum), by rw [Multiset.sum_add, sum_singletons, add_tsub_cancel_of_le hs],
    by
      intro B hB
      rcases Multiset.mem_add.mp hB with h | h
      · intro h0
        have := hN B h
        rw [h0] at this
        simp at this
      · exact singletons_ne_zero _ B h⟩

theorem nonunit_ofNonunit [DecidableEq β] (s' : Multiset β) (N : Multiset (Multiset β))
    (hN : ∀ E ∈ N, 2 ≤ E.card) (hs : N.sum ≤ s') :
    nonunit (ofNonunit s' N hN hs).blocks = N := by
  show Multiset.filter _ (N + singletons (s' - N.sum)) = N
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hN]
  rw [Multiset.filter_eq_nil.mpr, add_zero]
  intro B hB
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB
  simp

/-- Transport of packings along a map with the sum condition. -/
theorem pack_map (ψ : Multiset α → Multiset β) (P : Multiset α → Prop)
    {Z W : Multiset (Multiset α)} (hZ : ∀ D ∈ Z, P D) (hW : ∀ E ∈ W, P E)
    (ha : ∀ T, P T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, P D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (h : Pack Z W) : Pack (Z.map ψ) (W.map ψ) := by
  obtain ⟨c, rfl, hr⟩ := h
  refine ⟨c.map (Multiset.map ψ), psum_map_map ψ c, ?_⟩
  rw [Multiset.rel_map]
  refine hr.mono ?_
  intro G hG E hE hGE
  exact ha E (hW E hE) G (fun D hD => hZ D (mem_sum_of_mem hG hD)) hGE

theorem monoMap_pack [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (_hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) :
    Pack ((nonunit z.1.blocks).map ψ) (nonunit y.blocks) := by
  rw [← hb]
  exact pack_map ψ (InM x) (fun D hD => inM_of_le z.2 hD)
    (fun D hD => inM_of_le (le_refl x) hD) ha ((le_iff_pack z.1 x).mp z.2)

theorem monoMap_card [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (_ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (_hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) :
    ∀ E ∈ (nonunit z.1.blocks).map ψ, 2 ≤ E.card := by
  intro E hE
  obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
  exact (hψ D (inM_of_le z.2 hD)).1

theorem monoMap_sum [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) :
    ((nonunit z.1.blocks).map ψ).sum ≤ s' :=
  (monoMap_pack x y ψ hψ ha hb z).sum_le.trans (nonunit_sum_le y)

/-- The map on lower intervals induced by a map `ψ` on monomials (one direction of theorem I). -/
noncomputable def monoMap [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) : Set.Iic y :=
  ⟨ofNonunit s' ((nonunit z.1.blocks).map ψ) (monoMap_card x y ψ hψ ha hb z)
      (monoMap_sum x y ψ hψ ha hb z), by
    show ofNonunit s' _ (monoMap_card x y ψ hψ ha hb z) (monoMap_sum x y ψ hψ ha hb z) ≤ y
    rw [le_iff_pack, nonunit_ofNonunit]
    exact monoMap_pack x y ψ hψ ha hb z⟩

theorem nonunit_monoMap [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) :
    nonunit (monoMap x y ψ hψ ha hb z).1.blocks = (nonunit z.1.blocks).map ψ :=
  nonunit_ofNonunit s' ((nonunit z.1.blocks).map ψ) (monoMap_card x y ψ hψ ha hb z)
    (monoMap_sum x y ψ hψ ha hb z)

theorem monoMap_mono [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) {z z' : Set.Iic x} (h : z ≤ z') :
    monoMap x y ψ hψ ha hb z ≤ monoMap x y ψ hψ ha hb z' := by
  show (monoMap x y ψ hψ ha hb z).1 ≤ (monoMap x y ψ hψ ha hb z').1
  rw [le_iff_pack, nonunit_monoMap, nonunit_monoMap]
  exact pack_map ψ (InM x) (fun D hD => inM_of_le z.2 hD) (fun D hD => inM_of_le z'.2 hD) ha
    ((le_iff_pack z.1 z'.1).mp h)

/-- **Theorem I of ANS-259** (sufficiency): a bijection `ψ : M(x) → M(y)` (with inverse `φ`)
satisfying the sum condition (a) and mapping the non-unit blocks of `x` onto those of `y` (b)
induces an isomorphism `[0̂,x] ≅ [0̂,y]`, acting on non-unit blocks by `ψ`. -/
theorem theoremI [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T))
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ := by
  have ha1 : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T := fun T hT G hG => (ha T hT G hG).mp
  have ha2 : ∀ T, InM y T → ∀ G : Multiset (Multiset β), (∀ D ∈ G, InM y D) → G.sum ≤ T →
      (G.map φ).sum ≤ φ T := by
    intro T hT G hG hle
    have hGm : (G.map φ).map ψ = G := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id G]
      exact Multiset.map_congr rfl (fun D hD => hψφ D (hG D hD))
    apply (ha (φ T) (hφ T hT) (G.map φ) (fun D hD => by
      obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
      exact hφ E (hG E hE))).mpr
    rw [hGm, hψφ T hT]
    exact hle
  have hb2 : (nonunit y.blocks).map φ = nonunit x.blocks := by
    rw [← hb, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (nonunit x.blocks)]
    exact Multiset.map_congr rfl (fun D hD => hφψ D (inM_of_le (le_refl x) hD))
  let F := monoMap x y ψ hψ ha1 hb
  let G := monoMap y x φ hφ ha2 hb2
  have GF : ∀ z, G (F z) = z := by
    intro z
    apply Subtype.ext
    apply eq_of_nonunit_eq
    rw [nonunit_monoMap, nonunit_monoMap, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (nonunit z.1.blocks)]
    exact Multiset.map_congr rfl (fun D hD => hφψ D (inM_of_le z.2 hD))
  have FG : ∀ z, F (G z) = z := by
    intro z
    apply Subtype.ext
    apply eq_of_nonunit_eq
    rw [nonunit_monoMap, nonunit_monoMap, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (nonunit z.1.blocks)]
    exact Multiset.map_congr rfl (fun D hD => hψφ D (inM_of_le z.2 hD))
  have hrel : ∀ {a b : Set.Iic x}, F a ≤ F b ↔ a ≤ b := by
    intro a b
    constructor
    · intro h
      have := monoMap_mono y x φ hφ ha2 hb2 h
      change G (F a) ≤ G (F b) at this
      rwa [GF, GF] at this
    · intro h
      exact monoMap_mono x y ψ hψ ha1 hb h
  let Θ : Set.Iic x ≃o Set.Iic y :=
    { toFun := F
      invFun := G
      left_inv := GF
      right_inv := FG
      map_rel_iff' := hrel }
  exact ⟨Θ, fun z => nonunit_monoMap x y ψ hψ ha1 hb z⟩

/-- **Corollary I₃ of ANS-259**: when all blocks of `x` and `y` have at most three elements, the
sum condition (a) reduces to `D ≤ T ↔ ψ D ≤ ψ T`. -/
theorem condA_of_card_le_three {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (hx3 : ∀ T, InM x T → T.card ≤ 3) (hy3 : ∀ T, InM y T → T.card ≤ 3)
    (hle : ∀ D T, InM x D → InM x T → (D ≤ T ↔ ψ D ≤ ψ T)) :
    ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T) := by
  intro T hT G hG
  induction G using Multiset.induction_on with
  | empty => simp
  | cons D G _ =>
    induction G using Multiset.induction_on with
    | empty => simpa using hle D T (hG D (by simp)) hT
    | cons D' G _ =>
      have hD := hG D (by simp)
      have hD' := hG D' (by simp)
      have hT3 := hx3 T hT
      have hψT3 := hy3 (ψ T) (hψ T hT)
      have h1 := (hψ D hD).1
      have h2 := (hψ D' hD').1
      constructor
      · intro h
        have := Multiset.card_le_card h
        simp only [Multiset.sum_cons, Multiset.card_add] at this
        have := hD.1
        have := hD'.1
        omega
      · intro h
        have := Multiset.card_le_card h
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_add] at this
        omega

end model

end OMA.S_oeis_a369713

/-! ### Family 3 of ANS-259 for all exponents (an application of theorem I and I₃)

Colours `a = 0`, `b = 1`. For all `j, k` and `l ≥ 1`,
`{b²}^j + {ab}^k + {ab²}^l ≅ {ab}^j + {b²}^k + {ab²}^l` (lower intervals), induced by the swap
`b² ↔ ab`. In particular `{b²}^k + {ab²} ≅ {ab}^k + {ab²}` for every `k`. -/

namespace OMA.S_oeis_a369713

section family3

/-- The monomial `b²`. -/
def mbb : Multiset (Fin 2) := {1, 1}
/-- The monomial `ab`. -/
def mab : Multiset (Fin 2) := {0, 1}
/-- The monomial `ab²`. -/
def mabb : Multiset (Fin 2) := {0, 1, 1}

/-- The three monomials `b², ab, ab²`. -/
def S3 : Multiset (Multiset (Fin 2)) := {mbb, mab, mabb}

/-- The swap `b² ↔ ab` (identity on other monomials). -/
def swap3 (D : Multiset (Fin 2)) : Multiset (Fin 2) :=
  if D = mbb then mab else if D = mab then mbb else D

/-- The partition of `B.sum` with blocks `B`. -/
def ofBlocks {α : Type*} (B : Multiset (Multiset α)) (h : ∀ D ∈ B, D ≠ 0) :
    MultisetPartition B.sum :=
  ⟨B, rfl, h⟩

/-- Blocks `{b²}^j + {ab}^k + {ab²}^l`. -/
def fam3Blocks (j k l : ℕ) : Multiset (Multiset (Fin 2)) :=
  Multiset.replicate j mbb + Multiset.replicate k mab + Multiset.replicate l mabb

/-- Blocks `{ab}^j + {b²}^k + {ab²}^l`. -/
def fam3Blocks' (j k l : ℕ) : Multiset (Multiset (Fin 2)) :=
  Multiset.replicate j mab + Multiset.replicate k mbb + Multiset.replicate l mabb

theorem mem_fam3Blocks {j k l : ℕ} {D : Multiset (Fin 2)} (h : D ∈ fam3Blocks j k l) : D ∈ S3 := by
  simp only [fam3Blocks, Multiset.mem_add, Multiset.mem_replicate] at h
  rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide

theorem mem_fam3Blocks' {j k l : ℕ} {D : Multiset (Fin 2)} (h : D ∈ fam3Blocks' j k l) :
    D ∈ S3 := by
  simp only [fam3Blocks', Multiset.mem_add, Multiset.mem_replicate] at h
  rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide

theorem S3_ne_zero : ∀ D ∈ S3, D ≠ 0 := by decide

theorem S3_le_mabb : ∀ D ∈ S3, D ≤ mabb := by decide

theorem S3_card : ∀ D ∈ S3, 2 ≤ D.card ∧ D.card ≤ 3 := by decide

theorem sub_mabb : ∀ D ∈ Multiset.powerset mabb, 2 ≤ D.card → D ∈ S3 := by decide

theorem swap3_S3 : ∀ D ∈ S3, swap3 D ∈ S3 ∧ swap3 (swap3 D) = D := by decide

theorem swap3_le : ∀ D ∈ S3, ∀ T ∈ S3, (D ≤ T ↔ swap3 D ≤ swap3 T) := by decide

theorem swap3_mbb : swap3 mbb = mab := by decide
theorem swap3_mab : swap3 mab = mbb := by decide
theorem swap3_mabb : swap3 mabb = mabb := by decide

/-- `{b²}^j + {ab}^k + {ab²}^l` as an element of `V_s`. -/
def fam3x (j k l : ℕ) : MultisetPartition (fam3Blocks j k l).sum :=
  ofBlocks _ (fun D hD => S3_ne_zero D (mem_fam3Blocks hD))

/-- `{ab}^j + {b²}^k + {ab²}^l` as an element of `V_s`. -/
def fam3y (j k l : ℕ) : MultisetPartition (fam3Blocks' j k l).sum :=
  ofBlocks _ (fun D hD => S3_ne_zero D (mem_fam3Blocks' hD))

theorem inM_fam3x_iff {j k l : ℕ} (hl : 1 ≤ l) (D : Multiset (Fin 2)) :
    InM (fam3x j k l) D ↔ D ∈ S3 := by
  constructor
  · rintro ⟨h2, B, hB, hDB⟩
    exact sub_mabb D (Multiset.mem_powerset.mpr (hDB.trans (S3_le_mabb B (mem_fam3Blocks hB)))) h2
  · intro hD
    refine ⟨(S3_card D hD).1, mabb, ?_, S3_le_mabb D hD⟩
    show mabb ∈ fam3Blocks j k l
    simp only [fam3Blocks, Multiset.mem_add, Multiset.mem_replicate]
    right
    exact ⟨by omega, trivial⟩

theorem inM_fam3y_iff {j k l : ℕ} (hl : 1 ≤ l) (D : Multiset (Fin 2)) :
    InM (fam3y j k l) D ↔ D ∈ S3 := by
  constructor
  · rintro ⟨h2, B, hB, hDB⟩
    exact sub_mabb D (Multiset.mem_powerset.mpr (hDB.trans (S3_le_mabb B (mem_fam3Blocks' hB)))) h2
  · intro hD
    refine ⟨(S3_card D hD).1, mabb, ?_, S3_le_mabb D hD⟩
    show mabb ∈ fam3Blocks' j k l
    simp only [fam3Blocks', Multiset.mem_add, Multiset.mem_replicate]
    right
    exact ⟨by omega, trivial⟩

/-- **Family 3** (ANS-259, all exponents): for `l ≥ 1`,
`[0̂, {b²}^j + {ab}^k + {ab²}^l] ≅ [0̂, {ab}^j + {b²}^k + {ab²}^l]`. -/
theorem family3_iso (j k l : ℕ) (hl : 1 ≤ l) :
    Nonempty (Set.Iic (fam3x j k l) ≃o Set.Iic (fam3y j k l)) := by
  have hx := inM_fam3x_iff (j := j) (k := k) hl
  have hy := inM_fam3y_iff (j := j) (k := k) hl
  have hψ : ∀ D, InM (fam3x j k l) D → InM (fam3y j k l) (swap3 D) := fun D hD =>
    (hy _).mpr (swap3_S3 D ((hx D).mp hD)).1
  have ha := condA_of_card_le_three (fam3x j k l) (fam3y j k l) swap3 hψ
    (fun T hT => (S3_card T ((hx T).mp hT)).2) (fun T hT => (S3_card T ((hy T).mp hT)).2)
    (fun D T hD hT => swap3_le D ((hx D).mp hD) T ((hx T).mp hT))
  have hnx : nonunit (fam3x j k l).blocks = fam3Blocks j k l :=
    Multiset.filter_eq_self.mpr (fun D hD => (S3_card D (mem_fam3Blocks hD)).1)
  have hny : nonunit (fam3y j k l).blocks = fam3Blocks' j k l :=
    Multiset.filter_eq_self.mpr (fun D hD => (S3_card D (mem_fam3Blocks' hD)).1)
  have hb : (nonunit (fam3x j k l).blocks).map swap3 = nonunit (fam3y j k l).blocks := by
    rw [hnx, hny, fam3Blocks, fam3Blocks', Multiset.map_add, Multiset.map_add,
      Multiset.map_replicate, Multiset.map_replicate, Multiset.map_replicate, swap3_mbb, swap3_mab,
      swap3_mabb]
  obtain ⟨Θ, -⟩ := theoremI (fam3x j k l) (fam3y j k l) swap3 swap3 hψ
    (fun E hE => (hx _).mpr (swap3_S3 E ((hy E).mp hE)).1)
    (fun D hD => (swap3_S3 D ((hx D).mp hD)).2)
    (fun E hE => (swap3_S3 E ((hy E).mp hE)).2) ha hb
  exact ⟨Θ⟩

/-- **Family 3, the case of the request** (L4): `{b²}^k + {ab²} ≅ {ab}^k + {ab²}` for every `k`. -/
theorem family3_iso_k (k : ℕ) : Nonempty (Set.Iic (fam3x k 0 1) ≃o Set.Iic (fam3y k 0 1)) :=
  family3_iso k 0 1 le_rfl

end family3

end OMA.S_oeis_a369713

/-! ### Corollaries: I₃, independence of the units, and rigidity across different `s`

The rigidity theorem in the form used in step 3 of the proof of theorem W (ANS-261): there the two
lower intervals live in the universal model, so they may come from different multisets `s, s'`
and "fixing a simple element" means keeping its non-unit blocks. -/

namespace OMA.S_oeis_a369713

section crossrigidity

variable {α β : Type*}

/-- **Corollary I₃ of ANS-259**: when all blocks of `x` and `y` have at most three elements, an
isomorphism of the labelled divisibility posets `M(x) → M(y)` (a bijection preserving and
reflecting `≤`, mapping the non-unit blocks of `x` onto those of `y`) induces `[0̂,x] ≅ [0̂,y]`. -/
theorem theoremI3 [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (hx3 : ∀ T, InM x T → T.card ≤ 3) (hy3 : ∀ T, InM y T → T.card ≤ 3)
    (hle : ∀ D T, InM x D → InM x T → (D ≤ T ↔ ψ D ≤ ψ T))
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ :=
  theoremI x y ψ φ hψ hφ hφψ hψφ (condA_of_card_le_three x y ψ hψ hx3 hy3 hle) hb

theorem inM_of_nonunit_eq {s s' : Multiset α} {x : MultisetPartition s}
    {y : MultisetPartition s'} (h : nonunit x.blocks = nonunit y.blocks) (D : Multiset α) :
    InM x D → InM y D := by
  rintro ⟨h2, B, hB, hDB⟩
  have hB2 : 2 ≤ B.card := h2.trans (Multiset.card_le_card hDB)
  have : B ∈ nonunit y.blocks := by rw [← h]; exact Multiset.mem_filter.mpr ⟨hB, hB2⟩
  exact ⟨h2, B, Multiset.mem_of_mem_filter this, hDB⟩

/-- The lower interval depends only on the non-unit blocks (lemma 1 of ANS-259): elements of
`V_s`, `V_{s'}` with the same non-unit blocks have isomorphic lower intervals, by an isomorphism
keeping the non-unit blocks. -/
theorem iic_iso_of_nonunit_eq [DecidableEq α] {s s' : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition s') (h : nonunit x.blocks = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = nonunit z.1.blocks := by
  obtain ⟨Θ, hΘ⟩ := theoremI x y id id (inM_of_nonunit_eq h) (inM_of_nonunit_eq h.symm)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun T _ G _ => by simp) (by simp [h])
  exact ⟨Θ, fun z => by simpa using hΘ z⟩

/-- **Rigidity across different `s`** (step 3 of theorem W, ANS-261): an isomorphism
`[0̂,x] ≅ [0̂,y]` (`x ∈ V_s`, `y ∈ V_{s'}`) that keeps the non-unit blocks of every simple element,
in both directions, keeps the non-unit blocks of every element; and `x̄ = ȳ`. -/
theorem iic_iso_nonunit_eq [DecidableEq α] {s s' : Multiset α} {x : MultisetPartition s}
    {y : MultisetPartition s'} (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → nonunit (Θ z).1.blocks = nonunit z.1.blocks)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → nonunit (Θ.symm z).1.blocks = nonunit z.1.blocks) :
    (∀ z, nonunit (Θ z).1.blocks = nonunit z.1.blocks) ∧ nonunit x.blocks = nonunit y.blocks := by
  have hNx : ∀ E ∈ nonunit x.blocks, 2 ≤ E.card := fun E hE => (Multiset.mem_filter.mp hE).2
  have hNy : ∀ E ∈ nonunit y.blocks, 2 ≤ E.card := fun E hE => (Multiset.mem_filter.mp hE).2
  have hxs : (nonunit x.blocks).sum ≤ s + s' := (nonunit_sum_le x).trans (le_add_right le_rfl)
  have hys : (nonunit y.blocks).sum ≤ s + s' := (nonunit_sum_le y).trans (le_add_left le_rfl)
  let x' := ofNonunit (s + s') _ hNx hxs
  let y' := ofNonunit (s + s') _ hNy hys
  obtain ⟨A, hA⟩ := iic_iso_of_nonunit_eq x x' (nonunit_ofNonunit _ _ hNx hxs).symm
  obtain ⟨B, hB⟩ := iic_iso_of_nonunit_eq y y' (nonunit_ofNonunit _ _ hNy hys).symm
  have hA' : ∀ w, nonunit (A.symm w).1.blocks = nonunit w.1.blocks := by
    intro w
    have := hA (A.symm w)
    rw [A.apply_symm_apply] at this
    exact this.symm
  have hB' : ∀ w, nonunit (B.symm w).1.blocks = nonunit w.1.blocks := by
    intro w
    have := hB (B.symm w)
    rw [B.apply_symm_apply] at this
    exact this.symm
  let Θ' : Set.Iic x' ≃o Set.Iic y' := (A.symm.trans Θ).trans B
  have k1 : ∀ w : Set.Iic x', IsSimple w.1 → (Θ' w).1 = w.1 := by
    intro w hw
    apply eq_of_nonunit_eq
    have hs : IsSimple (A.symm w).1 := by unfold IsSimple at hw ⊢; rw [hA']; exact hw
    show nonunit (B (Θ (A.symm w))).1.blocks = _
    rw [hB, h1 _ hs, hA']
  have k2 : ∀ w : Set.Iic y', IsSimple w.1 → (Θ'.symm w).1 = w.1 := by
    intro w hw
    apply eq_of_nonunit_eq
    have hs : IsSimple (B.symm w).1 := by unfold IsSimple at hw ⊢; rw [hB']; exact hw
    show nonunit (A (Θ.symm (B.symm w))).1.blocks = _
    rw [hA, h2 _ hs, hB']
  have hval := iic_iso_val_eq Θ' k1 k2
  have hxy := eq_of_iic_iso_fix_simple Θ' k1 k2
  refine ⟨fun z => ?_, ?_⟩
  · have e := congrArg (fun w : MultisetPartition (s + s') => nonunit w.blocks) (hval (A z))
    simp only [Θ', OrderIso.trans_apply, OrderIso.symm_apply_apply] at e
    rw [hB, hA] at e
    exact e
  · have e := congrArg (fun w : MultisetPartition (s + s') => nonunit w.blocks) hxy
    simp only [x', y', nonunit_ofNonunit] at e
    exact e

end crossrigidity

end OMA.S_oeis_a369713

/-! ### Sharpness of lemma LC: the hypothesis "not simple" is needed

In `V_{a⁴}`: the simple element `a³|a` and the element `a²|a²` (two non-unit blocks) have the same
unique lower cover `a²|a|a` (the pair `{u³}`, `{u²,u²}` of ANS-261). -/

namespace OMA.S_oeis_a369713

section sharpLC

/-- The multiset `a⁴` (one colour). -/
def s4 : Multiset (Fin 1) := {0, 0, 0, 0}

/-- `a³|a`. -/
def w31 : MultisetPartition s4 := ⟨{{0, 0, 0}, {0}}, by decide, by decide⟩

/-- `a²|a²`. -/
def w22 : MultisetPartition s4 := ⟨{{0, 0}, {0, 0}}, by decide, by decide⟩

theorem s4_three_blocks (z : MultisetPartition s4) (hc : z.blocks.card = 3) :
    z.blocks = {{0, 0}, {0}, {0}} := by
  obtain ⟨B1, B2, B3, h⟩ := Multiset.card_eq_three.mp hc
  have hrep : ∀ B : Multiset (Fin 1), ∃ n, B = Multiset.replicate n 0 :=
    fun B => ⟨_, Multiset.eq_replicate_card.mpr (fun b _ => Subsingleton.elim b 0)⟩
  have hne := z.blocks_ne_zero
  have hsum := z.sum_blocks
  rw [h] at hne hsum
  obtain ⟨n1, rfl⟩ := hrep B1
  obtain ⟨n2, rfl⟩ := hrep B2
  obtain ⟨n3, rfl⟩ := hrep B3
  have h1 : n1 ≠ 0 := fun h0 => hne (Multiset.replicate n1 0) (by simp) (by simp [h0])
  have h2 : n2 ≠ 0 := fun h0 => hne (Multiset.replicate n2 0) (by simp) (by simp [h0])
  have h3 : n3 ≠ 0 := fun h0 => hne (Multiset.replicate n3 0) (by simp) (by simp [h0])
  have hs : n1 + n2 + n3 = 4 := by
    have := congrArg Multiset.card hsum
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.card_add, Multiset.card_replicate] at this
    rw [show s4.card = 4 from rfl] at this
    omega
  rw [h]
  have b1 : n1 ≤ 4 := by omega
  have b2 : n2 ≤ 4 := by omega
  have b3 : n3 ≤ 4 := by omega
  interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;> first | omega | decide

/-- **Lemma LC needs both elements to be non-simple**: in `V_{a⁴}`, the simple element `a³|a` and
the element `a²|a²` are different but have the same lower covers. -/
theorem lowerCovers_eq_simple_counterexample :
    IsSimple w31 ∧ IsMulti w22 ∧ w31 ≠ w22 ∧ ∀ z, z ⋖ w31 ↔ z ⋖ w22 := by
  refine ⟨by unfold IsSimple; decide, by unfold IsMulti; decide, fun h => by
    have := congrArg MultisetPartition.blocks h
    revert this
    decide, fun z => ?_⟩
  rw [covBy_iff_card, covBy_iff_card]
  have c1 : w31.blocks.card = 2 := rfl
  have c2 : w22.blocks.card = 2 := rfl
  rw [c1, c2]
  constructor
  · rintro ⟨-, hc⟩
    refine ⟨?_, hc⟩
    show PRefines z.blocks w22.blocks
    rw [s4_three_blocks z hc]
    exact ⟨{{{0, 0}}, {{0}, {0}}}, by decide, by decide⟩
  · rintro ⟨-, hc⟩
    refine ⟨?_, hc⟩
    show PRefines z.blocks w31.blocks
    rw [s4_three_blocks z hc]
    exact ⟨{{{0, 0}, {0}}, {{0}}}, by decide, by decide⟩

end sharpLC

end OMA.S_oeis_a369713

/-! ### Rule R3 of ANS-259 (swapping two colours inside one block) as a corollary of theorem I -/

namespace OMA.S_oeis_a369713

section ruleR3

variable {α : Type*} [DecidableEq α]

/-- Swapping the colours `u` and `v` in a monomial. -/
def sw (u v : α) (D : Multiset α) : Multiset α := D.map (Equiv.swap u v)

theorem sw_sw (u v : α) (D : Multiset α) : sw u v (sw u v D) = D := by
  unfold sw
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id D]
  exact Multiset.map_congr rfl (fun a _ => Equiv.swap_apply_self u v a)

theorem sw_le_sw (u v : α) {D E : Multiset α} : sw u v D ≤ sw u v E ↔ D ≤ E :=
  Multiset.map_le_map_iff (Equiv.injective _)

theorem card_sw (u v : α) (D : Multiset α) : (sw u v D).card = D.card := Multiset.card_map _ _

theorem sum_map_sw (u v : α) (G : Multiset (Multiset α)) :
    (G.map (sw u v)).sum = sw u v G.sum := psum_map_map _ G

omit [DecidableEq α] in
theorem nonunit_cons (B : Multiset α) (R : Multiset (Multiset α)) :
    nonunit (B ::ₘ R) = if 2 ≤ B.card then B ::ₘ nonunit R else nonunit R := by
  unfold nonunit
  rw [Multiset.filter_cons]
  split_ifs <;> simp

omit [DecidableEq α] in
theorem inM_cons_iff {s : Multiset α} {x : MultisetPartition s} {T : Multiset α}
    {R : Multiset (Multiset α)} (hx : x.blocks = T ::ₘ R) (D : Multiset α) :
    InM x D ↔ 2 ≤ D.card ∧ (D ≤ T ∨ ∃ C ∈ R, D ≤ C) := by
  unfold InM
  rw [hx]
  simp only [Multiset.mem_cons, exists_eq_or_imp]

/-- **Rule R3 of ANS-259**: `x = {T} + R`, `y = {sw T} + R` with `sw` the swap of the colours
`u, v` inside `T`. If the non-unit monomials dividing both `T` and a block of `R` are the same as
for `sw T` (`hS`) and are invariant under the swap (`hinv`), then `[0̂,x] ≅ [0̂,y]`. -/
theorem ruleR3 {s s' : Multiset α} (x : MultisetPartition s) (y : MultisetPartition s') (u v : α)
    (T : Multiset α) (R : Multiset (Multiset α))
    (hx : x.blocks = T ::ₘ R) (hy : y.blocks = sw u v T ::ₘ R)
    (hS : ∀ D, 2 ≤ D.card → (∃ C ∈ R, D ≤ C) → (D ≤ T ↔ D ≤ sw u v T))
    (hinv : ∀ D, 2 ≤ D.card → (∃ C ∈ R, D ≤ C) → D ≤ T → sw u v D = D) :
    Nonempty (Set.Iic x ≃o Set.Iic y) := by
  classical
  let ψ : Multiset α → Multiset α := fun D => if D ≤ T then sw u v D else D
  let φ : Multiset α → Multiset α := fun E => if E ≤ sw u v T then sw u v E else E
  have hX := inM_cons_iff hx
  have hY := inM_cons_iff hy
  have hTT : sw u v (sw u v T) = T := sw_sw u v T
  -- a monomial of `M(x)` outside `M(T)` lies in `M(R)` and outside `M(sw T)`
  have F1 : ∀ D, InM x D → ¬ D ≤ T → (∃ C ∈ R, D ≤ C) ∧ ¬ D ≤ sw u v T := by
    intro D hD hDT
    obtain ⟨h2, h | h⟩ := (hX D).mp hD
    · exact absurd h hDT
    · exact ⟨h, fun h' => hDT ((hS D h2 h).mpr h')⟩
  have F2 : ∀ E, InM y E → ¬ E ≤ sw u v T → (∃ C ∈ R, E ≤ C) ∧ ¬ E ≤ T := by
    intro E hE hET
    obtain ⟨h2, h | h⟩ := (hY E).mp hE
    · exact absurd h hET
    · exact ⟨h, fun h' => hET ((hS E h2 h).mp h')⟩
  have hψ : ∀ D, InM x D → InM y (ψ D) := by
    intro D hD
    by_cases hDT : D ≤ T
    · simp only [ψ, if_pos hDT]
      exact (hY _).mpr ⟨by rw [card_sw]; exact ((hX D).mp hD).1, Or.inl ((sw_le_sw u v).mpr hDT)⟩
    · simp only [ψ, if_neg hDT]
      exact (hY _).mpr ⟨((hX D).mp hD).1, Or.inr (F1 D hD hDT).1⟩
  have hφ : ∀ E, InM y E → InM x (φ E) := by
    intro E hE
    by_cases hET : E ≤ sw u v T
    · simp only [φ, if_pos hET]
      refine (hX _).mpr ⟨by rw [card_sw]; exact ((hY E).mp hE).1, Or.inl ?_⟩
      rw [← hTT]
      exact (sw_le_sw u v).mpr hET
    · simp only [φ, if_neg hET]
      exact (hX _).mpr ⟨((hY E).mp hE).1, Or.inr (F2 E hE hET).1⟩
  have hφψ : ∀ D, InM x D → φ (ψ D) = D := by
    intro D hD
    by_cases hDT : D ≤ T
    · have : sw u v D ≤ sw u v T := (sw_le_sw u v).mpr hDT
      simp only [ψ, φ, if_pos hDT, if_pos this, sw_sw]
    · simp only [ψ, φ, if_neg hDT, if_neg (F1 D hD hDT).2]
  have hψφ : ∀ E, InM y E → ψ (φ E) = E := by
    intro E hE
    by_cases hET : E ≤ sw u v T
    · have : sw u v E ≤ T := by rw [← hTT]; exact (sw_le_sw u v).mpr hET
      simp only [ψ, φ, if_pos hET, if_pos this, sw_sw]
    · simp only [ψ, φ, if_neg hET, if_neg (F2 E hE hET).2]
  -- on monomials of `M(R)`, `ψ` is the identity
  have hR : ∀ D, 2 ≤ D.card → (∃ C ∈ R, D ≤ C) → ψ D = D := by
    intro D h2 hC
    by_cases hDT : D ≤ T
    · simp only [ψ, if_pos hDT]
      exact hinv D h2 hC hDT
    · simp only [ψ, if_neg hDT]
  have ha : ∀ T', InM x T' → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T' ↔ (G.map ψ).sum ≤ ψ T') := by
    intro T' hT' G hG
    by_cases hT'T : T' ≤ T
    · have hψT' : ψ T' = sw u v T' := by simp only [ψ, if_pos hT'T]
      rw [hψT']
      constructor
      · intro h
        have e : G.map ψ = G.map (sw u v) := Multiset.map_congr rfl (fun D hD => by
          have : D ≤ T := ((Multiset.le_sum_of_mem hD).trans h).trans hT'T
          simp only [ψ, if_pos this])
        rw [e, sum_map_sw]
        exact (sw_le_sw u v).mpr h
      · intro h
        have hall : ∀ D ∈ G, D ≤ T := by
          intro D hD
          by_contra hDT
          have h1 : ψ D ≤ sw u v T :=
            ((Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ψ hD)).trans h).trans
              ((sw_le_sw u v).mpr hT'T)
          simp only [ψ, if_neg hDT] at h1
          exact (F1 D (hG D hD) hDT).2 h1
        have e : G.map ψ = G.map (sw u v) := Multiset.map_congr rfl (fun D hD => by
          simp only [ψ, if_pos (hall D hD)])
        rw [e, sum_map_sw] at h
        exact (sw_le_sw u v).mp h
    · obtain ⟨hC, -⟩ := F1 T' hT' hT'T
      obtain ⟨C, hCR, hT'C⟩ := hC
      have hψT' : ψ T' = T' := by simp only [ψ, if_neg hT'T]
      rw [hψT']
      constructor
      · intro h
        have e : G.map ψ = G := by
          conv_rhs => rw [← Multiset.map_id G]
          exact Multiset.map_congr rfl (fun D hD => hR D ((hX D).mp (hG D hD)).1
            ⟨C, hCR, ((Multiset.le_sum_of_mem hD).trans h).trans hT'C⟩)
        rw [e]
        exact h
      · intro h
        have e : G.map ψ = G := by
          conv_rhs => rw [← Multiset.map_id G]
          refine Multiset.map_congr rfl (fun D hD => ?_)
          have hle : ψ D ≤ C :=
            ((Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ψ hD)).trans h).trans hT'C
          have h2 := ((hX D).mp (hG D hD)).1
          by_cases hDT : D ≤ T
          · simp only [ψ, if_pos hDT] at hle ⊢
            have h2' : 2 ≤ (sw u v D).card := by rw [card_sw]; exact h2
            have hsT : sw u v D ≤ T :=
              (hS _ h2' ⟨C, hCR, hle⟩).mpr ((sw_le_sw u v).mpr hDT)
            have := hinv _ h2' ⟨C, hCR, hle⟩ hsT
            rw [sw_sw] at this
            exact this.symm
          · simp only [ψ, if_neg hDT, id]
        rw [e] at h
        exact h
  have hb : (nonunit x.blocks).map ψ = nonunit y.blocks := by
    have hRn : (nonunit R).map ψ = nonunit R := by
      conv_rhs => rw [← Multiset.map_id (nonunit R)]
      exact Multiset.map_congr rfl (fun B hB => hR B (Multiset.mem_filter.mp hB).2
        ⟨B, Multiset.mem_of_mem_filter hB, le_rfl⟩)
    have hψT : ψ T = sw u v T := by simp only [ψ, if_pos le_rfl]
    rw [hx, hy, nonunit_cons, nonunit_cons, card_sw]
    split_ifs
    · rw [Multiset.map_cons, hRn, hψT]
    · exact hRn
  obtain ⟨Θ, -⟩ := theoremI x y ψ φ hψ hφ hφψ hψφ ha hb
  exact ⟨Θ⟩

end ruleR3

end OMA.S_oeis_a369713

/-! ### Theorem I, necessity: an isomorphism acting on non-unit blocks by `ψ` forces (a) and (b) -/

namespace OMA.S_oeis_a369713

section theoremIconverse

variable {α β : Type*}

theorem pack_singleton_iff (G : Multiset (Multiset α)) (T : Multiset α) :
    Pack G {T} ↔ G.sum ≤ T := by
  constructor
  · intro h
    simpa using h.sum_le
  · intro h
    exact ⟨{G}, by simp, by
      rw [← Multiset.cons_zero, ← Multiset.cons_zero]
      exact Multiset.Rel.cons h Multiset.Rel.zero⟩

/-- A monomial of `M(x)` alone is an element of `[0̂,x]`. -/
theorem exists_single_le [DecidableEq α] {s : Multiset α} (x : MultisetPartition s)
    {T : Multiset α} (hT : InM x T) :
    ∃ z : MultisetPartition s, z ≤ x ∧ nonunit z.blocks = {T} := by
  obtain ⟨h2, B, hB, hTB⟩ := hT
  have hB2 : 2 ≤ B.card := h2.trans (Multiset.card_le_card hTB)
  have hBn : B ∈ nonunit x.blocks := Multiset.mem_filter.mpr ⟨hB, hB2⟩
  have hN : ∀ E ∈ ({T} : Multiset (Multiset α)), 2 ≤ E.card := by simpa using h2
  have hs : ({T} : Multiset (Multiset α)).sum ≤ s := by
    simpa using hTB.trans (le_of_mem_blocks x hB)
  refine ⟨ofNonunit s {T} hN hs, ?_, nonunit_ofNonunit _ _ _ _⟩
  rw [le_iff_pack, nonunit_ofNonunit]
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hBn
  refine ⟨{T} ::ₘ rest.map (fun _ => 0), by simp, ?_⟩
  rw [hrest]
  refine Multiset.Rel.cons (by simpa using hTB) ?_
  rw [Multiset.rel_map_left]
  exact Multiset.rel_refl_of_refl_on (fun E _ => by simp)

/-- Under `G.sum ≤ T` with `T ∈ M(x)`, the multiset `G` (of non-unit monomials) is an element of
`[0̂,x]` below the element `{T}`. -/
theorem exists_group_le [DecidableEq α] {s : Multiset α} (x : MultisetPartition s)
    {T : Multiset α} (hT : InM x T) {G : Multiset (Multiset α)} (hG2 : ∀ D ∈ G, 2 ≤ D.card)
    (hGT : G.sum ≤ T) :
    ∃ zG zT : MultisetPartition s, zG ≤ zT ∧ zT ≤ x ∧ nonunit zG.blocks = G ∧
      nonunit zT.blocks = {T} := by
  obtain ⟨zT, hzT, hnT⟩ := exists_single_le x hT
  have hs : G.sum ≤ s := hGT.trans (by
    have := nonunit_sum_le zT
    rwa [hnT, Multiset.sum_singleton] at this)
  refine ⟨ofNonunit s G hG2 hs, zT, ?_, hzT, nonunit_ofNonunit _ _ _ _, hnT⟩
  rw [le_iff_pack, nonunit_ofNonunit, hnT, pack_singleton_iff]
  exact hGT

/-- **Theorem I, necessity** (ANS-259): if an isomorphism `[0̂,x] ≅ [0̂,y]` acts on non-unit blocks
by a map `ψ` that is injective on `M(x)`, then `ψ` satisfies the sum condition (a) and (b). -/
theorem theoremI_converse [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hinj : Set.InjOn ψ {D | InM x D})
    (Θ : Set.Iic x ≃o Set.Iic y)
    (hΘ : ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ) :
    (∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) ∧ (nonunit x.blocks).map ψ = nonunit y.blocks := by
  classical
  have hΘ' : ∀ w, (nonunit (Θ.symm w).1.blocks).map ψ = nonunit w.1.blocks := by
    intro w
    have := hΘ (Θ.symm w)
    rw [Θ.apply_symm_apply] at this
    exact this.symm
  let g := Function.invFunOn ψ {D | InM x D}
  have hg : ∀ D, InM x D → g (ψ D) = D := fun D hD => hinj.leftInvOn_invFunOn hD
  -- multisets of monomials of `M(x)` are determined by their images
  have hmapinj : ∀ G G' : Multiset (Multiset α), (∀ D ∈ G, InM x D) → (∀ D ∈ G', InM x D) →
      G.map ψ = G'.map ψ → G = G' := by
    intro G G' hG hG' h
    have e1 : (G.map ψ).map g = G := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id G]
      exact Multiset.map_congr rfl (fun D hD => hg D (hG D hD))
    have e2 : (G'.map ψ).map g = G' := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id G']
      exact Multiset.map_congr rfl (fun D hD => hg D (hG' D hD))
    rw [← e1, ← e2, h]
  refine ⟨fun T hT G hG => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨zG, zT, hGT, hTx, hnG, hnT⟩ := exists_group_le x hT (fun D hD => (hG D hD).1) h
    have hle : Θ ⟨zG, hGT.trans hTx⟩ ≤ Θ ⟨zT, hTx⟩ := Θ.monotone hGT
    have := (le_iff_pack _ _).mp (show (Θ ⟨zG, hGT.trans hTx⟩).1 ≤ (Θ ⟨zT, hTx⟩).1 from hle)
    rw [hΘ, hΘ] at this
    simp only [hnG, hnT, Multiset.map_singleton] at this
    exact (pack_singleton_iff _ _).mp this
  · have hψT := hψ T hT
    obtain ⟨wG, wT, hGT, hTy, hnG, hnT⟩ := exists_group_le y hψT (fun E hE => by
      obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
      exact (hψ D (hG D hD)).1) h
    have hle : Θ.symm ⟨wG, hGT.trans hTy⟩ ≤ Θ.symm ⟨wT, hTy⟩ := Θ.symm.monotone hGT
    have eT := hΘ' ⟨wT, hTy⟩
    have eG := hΘ' ⟨wG, hGT.trans hTy⟩
    simp only [hnT, hnG] at eT eG
    have hinM : ∀ (z : Set.Iic x), ∀ D ∈ nonunit z.1.blocks, InM x D :=
      fun z D hD => inM_of_le z.2 hD
    have nT : nonunit (Θ.symm ⟨wT, hTy⟩).1.blocks = {T} :=
      hmapinj _ _ (hinM _) (fun D hD => by simp at hD; rw [hD]; exact hT)
        (by rw [eT, Multiset.map_singleton])
    have nG : nonunit (Θ.symm ⟨wG, hGT.trans hTy⟩).1.blocks = G :=
      hmapinj _ _ (hinM _) hG eG
    have := (le_iff_pack _ _).mp
      (show (Θ.symm ⟨wG, hGT.trans hTy⟩).1 ≤ (Θ.symm ⟨wT, hTy⟩).1 from hle)
    rw [nT, nG] at this
    exact (pack_singleton_iff _ _).mp this
  · have htop : Θ ⟨x, Set.mem_Iic.mpr le_rfl⟩ = ⟨y, Set.mem_Iic.mpr le_rfl⟩ := by
      apply le_antisymm (Θ ⟨x, _⟩).2
      have : Θ.symm ⟨y, Set.mem_Iic.mpr le_rfl⟩ ≤ ⟨x, Set.mem_Iic.mpr le_rfl⟩ :=
        (Θ.symm ⟨y, _⟩).2
      have := Θ.monotone this
      rwa [Θ.apply_symm_apply] at this
    have := hΘ ⟨x, Set.mem_Iic.mpr le_rfl⟩
    rw [htop] at this
    exact this.symm

end theoremIconverse

end OMA.S_oeis_a369713

/-! ### The lower interval of a single coatom `{q, B/q}` of `V_B` is `V_{B/q}` (step of theorem C) -/

namespace OMA.S_oeis_a369713

section coatom

variable {α : Type*}

/-- The one-block element `1̂` of `V_t`. -/
def oneBlock (t : Multiset α) (ht : t ≠ 0) : MultisetPartition t :=
  ⟨{t}, by simp, by simpa using ht⟩

theorem le_oneBlock {t : Multiset α} (ht : t ≠ 0) (P : MultisetPartition t) :
    P ≤ oneBlock t ht :=
  ⟨{P.blocks}, by simp, by simp [oneBlock, P.sum_blocks]⟩

/-- `[0̂, 1̂] = V_t`. -/
def iicOneBlockIso (t : Multiset α) (ht : t ≠ 0) :
    Set.Iic (oneBlock t ht) ≃o MultisetPartition t :=
  (OrderIso.setCongr (Set.Iic (oneBlock t ht)) Set.univ
    (Set.eq_univ_of_forall (fun P => le_oneBlock ht P))).trans (OrderIso.Set.univ)

/-- The coatom `{q, B/q}` of `V_B` that splits off one element `q`. -/
def coatomSplit [DecidableEq α] (B : Multiset α) (q : α) (hq : q ∈ B) (h2 : 2 ≤ B.card) :
    MultisetPartition B :=
  ⟨{{q}, B.erase q}, by simp [Multiset.singleton_add, Multiset.cons_erase hq], by
    intro D hD
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact Multiset.singleton_ne_zero q
    · intro h0
      have := Multiset.card_erase_of_mem hq
      rw [h0] at this
      simp at this
      omega⟩

/-- (Step of theorem C, ANS-261) `↓{q, B/q} ≅ V_{B/q}` when `|B| ≥ 3`. -/
theorem coatomSplit_lower_interval [DecidableEq α] (B : Multiset α) (q : α) (hq : q ∈ B)
    (h3 : 3 ≤ B.card) :
    Nonempty (Set.Iic (coatomSplit B q hq (by omega)) ≃o
      MultisetPartition (B.erase q)) := by
  have hc : (B.erase q).card + 1 = B.card := by
    rw [Multiset.card_erase_of_mem hq]
    exact Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.mpr ⟨q, hq⟩)
  have hne : B.erase q ≠ 0 := by
    intro h0
    rw [h0] at hc
    simp at hc
    omega
  have hnu : nonunit (coatomSplit B q hq (by omega)).blocks = nonunit (oneBlock _ hne).blocks := by
    show Multiset.filter _ ({{q}, B.erase q} : Multiset (Multiset α)) =
      Multiset.filter _ ({B.erase q} : Multiset (Multiset α))
    rw [Multiset.insert_eq_cons,
      Multiset.filter_cons_of_neg (p := fun D : Multiset α => 2 ≤ D.card) _
        (show ¬ 2 ≤ ({q} : Multiset α).card by simp)]
  obtain ⟨Θ, -⟩ := iic_iso_of_nonunit_eq _ _ hnu
  exact ⟨Θ.trans (iicOneBlockIso _ hne)⟩

end coatom

end OMA.S_oeis_a369713

/-! ## Shape recovery for `V_B` (from theorem 1.2 of paper 4, `expMultiset_eq_of_iso`) -/

namespace OMA.S_oeis_a369713

section shapeRecovery

variable {α β : Type*}

/-- The shape of `B`: the multiset of the multiplicities of its colours. -/
def shape [DecidableEq α] (B : Multiset α) : Multiset ℕ := B.dedup.map (fun a => B.count a)

theorem dedup_map_of_injOn [DecidableEq α] [DecidableEq β] (f : α → β) (s : Multiset α)
    (hf : Set.InjOn f {x | x ∈ s}) : (s.map f).dedup = s.dedup.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hf' : Set.InjOn f {x | x ∈ s} := fun x hx y hy e =>
      hf (Multiset.mem_cons_of_mem hx) (Multiset.mem_cons_of_mem hy) e
    rw [Multiset.map_cons]
    by_cases ha : a ∈ s
    · rw [Multiset.dedup_cons_of_mem (Multiset.mem_map_of_mem f ha),
        Multiset.dedup_cons_of_mem ha, ih hf']
    · have hfa : f a ∉ s.map f := by
        intro hm
        obtain ⟨b, hb, e⟩ := Multiset.mem_map.mp hm
        exact ha (hf (Multiset.mem_cons_of_mem hb) (Multiset.mem_cons_self a s) e ▸ hb)
      rw [Multiset.dedup_cons_of_notMem hfa, Multiset.dedup_cons_of_notMem ha, ih hf',
        Multiset.map_cons]

theorem expMultiset_eq_shape [DecidableEq α] (B : Multiset α) (ι : α → ℕ)
    (hι : Set.InjOn ι {a | a ∈ B}) (n : ℕ) (hn : (n.primeFactorsList : Multiset ℕ) = B.map ι) :
    expMultiset n = shape B := by
  unfold expMultiset shape Nat.primeFactors
  rw [List.toFinset_val, ← Multiset.coe_dedup, hn, dedup_map_of_injOn ι B hι, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a ha
  have ha' := Multiset.mem_dedup.mp ha
  simp only [Function.comp_apply]
  rw [← Nat.primeFactorsList_count_eq, ← Multiset.coe_count, hn,
    Multiset.count_map_eq_count ι B hι a ha']

theorem card_eq_sum_shape [DecidableEq α] (B : Multiset α) : (shape B).sum = B.card := by
  unfold shape
  rw [← Multiset.toFinset_val, ← Finset.sum_eq_multiset_sum, Multiset.toFinset_sum_count_eq]

/-- **Shape recovery** (theorem 1.2 of paper 4, in the form of `Automorphisms8.lean`): if
`V_B ≅ V_{B'}` and `|B| ≥ 3`, then `B` and `B'` have the same shape. -/
theorem shape_eq_of_iso [DecidableEq α] [DecidableEq β] (B : Multiset α) (B' : Multiset β)
    (h3 : 3 ≤ B.card) (e : MultisetPartition B ≃o MultisetPartition B') : shape B = shape B' := by
  obtain ⟨ι, hι, hp, n, hn0, hn, ⟨f⟩⟩ := multisetPartition_iso_factorization B
  obtain ⟨ι', hι', hp', m, hm0, hm, ⟨f'⟩⟩ := multisetPartition_iso_factorization B'
  have hlen : 3 ≤ n.primeFactorsList.length := by
    have := congrArg Multiset.card hn
    simp only [Multiset.coe_card, Multiset.card_map] at this
    omega
  have h2 : ∀ k : ℕ, 0 < k → 1 ≤ k.primeFactorsList.length → 2 ≤ k := by
    intro k hk hl
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp at hl
    · exact h
  have hn2 : 2 ≤ n := h2 n hn0 (by omega)
  have hB0 : B ≠ 0 := by
    intro h0; rw [h0] at h3; simp at h3
  have hB' : B' ≠ 0 := by
    rintro rfl
    have hsub : ∀ P Q : MultisetPartition (0 : Multiset β), P = Q := by
      intro P Q
      have hP := eq_zero_of_sum_eq_zero P.blocks_ne_zero P.sum_blocks
      have hQ := eq_zero_of_sum_eq_zero Q.blocks_ne_zero Q.sum_blocks
      exact MultisetPartition.ext (by rw [hP, hQ])
    have := e.injective (hsub (e (botP B)) (e (oneBlock B hB0)))
    have hc := congrArg (fun P : MultisetPartition B => P.blocks.card) this
    simp only [botP, oneBlock, singletons, Multiset.card_map, Multiset.card_singleton] at hc
    omega
  have hlen' : 1 ≤ m.primeFactorsList.length := by
    have := congrArg Multiset.card hm
    simp only [Multiset.coe_card, Multiset.card_map] at this
    rw [this]
    exact Multiset.card_pos.mpr hB'
  have hm2 : 2 ≤ m := h2 m hm0 hlen'
  have hE := expMultiset_eq_of_iso hn2 hm2 hlen ((f.symm.trans e).trans f')
  rw [expMultiset_eq_shape B ι hι n hn, expMultiset_eq_shape B' ι' hι' m hm] at hE
  exact hE

end shapeRecovery

end OMA.S_oeis_a369713

/-! ### Theorem G of ANS-263: the conditions of theorem I are local on the maximal blocks -/

namespace OMA.S_oeis_a369713

section theoremG

variable {α β : Type*}

/-- `B` is a maximal block of `x` (under divisibility). -/
def IsMaxBlock {s : Multiset α} (x : MultisetPartition s) (B : Multiset α) : Prop :=
  B ∈ x.blocks ∧ ∀ C ∈ x.blocks, B ≤ C → C = B

/-- A local isomorphism `V_B ≅ V_{ψ B}` acting on non-unit blocks by `ψ`. -/
def LocalIso (ψ : Multiset α → Multiset β) (B : Multiset α) : Prop :=
  ∃ (hB : B ≠ 0) (hψB : ψ B ≠ 0), ∃ Θ : Set.Iic (oneBlock B hB) ≃o Set.Iic (oneBlock (ψ B) hψB),
    ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ

theorem inM_oneBlock_iff {B : Multiset α} (hB : B ≠ 0) (D : Multiset α) :
    InM (oneBlock B hB) D ↔ 2 ≤ D.card ∧ D ≤ B := by
  unfold InM oneBlock
  simp

theorem nonunit_oneBlock {B : Multiset α} (hB : B ≠ 0) (h2 : 2 ≤ B.card) :
    nonunit (oneBlock B hB).blocks = {B} := by
  unfold nonunit oneBlock
  simp [h2]

theorem ne_zero_of_two_le {B : Multiset α} (h : 2 ≤ B.card) : B ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

/-- Every element of `M(x)` lies below a maximal block. -/
theorem exists_maxBlock {s : Multiset α} (x : MultisetPartition s) {T : Multiset α}
    (hT : InM x T) : ∃ B, IsMaxBlock x B ∧ T ≤ B := by
  classical
  obtain ⟨_, B0, hB0, hTB0⟩ := hT
  have hne : x.blocks.filter (T ≤ ·) ≠ 0 := by
    intro h0
    have : B0 ∈ x.blocks.filter (T ≤ ·) := Multiset.mem_filter.mpr ⟨hB0, hTB0⟩
    rw [h0] at this
    simp at this
  obtain ⟨B, hB, hmax⟩ := Multiset.exists_max_image Multiset.card hne
  have hBx := Multiset.mem_of_mem_filter hB
  have hTB := (Multiset.mem_filter.mp hB).2
  refine ⟨B, ⟨hBx, fun C hC hBC => ?_⟩, hTB⟩
  exact (Multiset.eq_of_le_of_card_le hBC
    (hmax C (Multiset.mem_filter.mpr ⟨hC, hTB.trans hBC⟩))).symm

/-- The sum condition for `φ` follows from the one for `ψ`. -/
theorem condA_symm {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hφ : ∀ E, InM y E → InM x (φ E)) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) :
    ∀ T, InM y T → ∀ G : Multiset (Multiset β), (∀ D ∈ G, InM y D) →
      (G.sum ≤ T ↔ (G.map φ).sum ≤ φ T) := by
  intro T hT G hG
  have hGm : (G.map φ).map ψ = G := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id G]
    exact Multiset.map_congr rfl (fun D hD => hψφ D (hG D hD))
  have := ha (φ T) (hφ T hT) (G.map φ) (fun D hD => by
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
    exact hφ E (hG E hE))
  rw [hGm, hψφ T hT] at this
  exact this.symm

/-- (i) ⇒ (ii) at one block: the sum condition gives a local isomorphism. -/
theorem localIso_of_condA [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T))
    {B : Multiset α} (hBx : B ∈ x.blocks) (hB2 : 2 ≤ B.card) : LocalIso ψ B := by
  have hBM : InM x B := ⟨hB2, B, hBx, le_rfl⟩
  have hψBM := hψ B hBM
  have hB0 := ne_zero_of_two_le hB2
  have hψB0 := ne_zero_of_two_le hψBM.1
  have toM : ∀ D, InM (oneBlock B hB0) D → InM x D := fun D hD => by
    rw [inM_oneBlock_iff] at hD
    exact ⟨hD.1, B, hBx, hD.2⟩
  have toM' : ∀ E, InM (oneBlock (ψ B) hψB0) E → InM y E := fun E hE => by
    rw [inM_oneBlock_iff] at hE
    obtain ⟨_, C, hC, hBC⟩ := hψBM
    exact ⟨hE.1, C, hC, hE.2.trans hBC⟩
  refine ⟨hB0, hψB0, ?_⟩
  refine theoremI (oneBlock B hB0) (oneBlock (ψ B) hψB0) ψ φ ?_ ?_
    (fun D hD => hφψ D (toM D hD)) (fun E hE => hψφ E (toM' E hE)) ?_ ?_
  · intro D hD
    rw [inM_oneBlock_iff] at hD ⊢
    refine ⟨(hψ D (toM D (by rw [inM_oneBlock_iff]; exact hD))).1, ?_⟩
    have := (ha B hBM {D} (by simpa using toM D (by rw [inM_oneBlock_iff]; exact hD))).mp
      (by simpa using hD.2)
    simpa using this
  · intro E hE
    have hEy := toM' E hE
    rw [inM_oneBlock_iff] at hE ⊢
    refine ⟨(hφ E hEy).1, ?_⟩
    have := (ha B hBM {φ E} (by simpa using hφ E hEy)).mpr
      (by simpa [hψφ E hEy] using hE.2)
    simpa using this
  · intro T hT G hG
    exact ha T (toM T hT) G (fun D hD => toM D (hG D hD))
  · rw [nonunit_oneBlock hB0 hB2, nonunit_oneBlock hψB0 hψBM.1]
    simp

/-- (ii) ⇒ (i) at one block: a local isomorphism gives the sum condition on `M(B)`. -/
theorem condA_of_localIso [DecidableEq α] [DecidableEq β] (ψ : Multiset α → Multiset β)
    {B : Multiset α} (hinj : Set.InjOn ψ {D | 2 ≤ D.card ∧ D ≤ B}) (h : LocalIso ψ B) :
    ∀ T, 2 ≤ T.card → T ≤ B → ∀ G : Multiset (Multiset α), (∀ D ∈ G, 2 ≤ D.card ∧ D ≤ B) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T) := by
  obtain ⟨hB0, hψB0, Θ, hΘ⟩ := h
  have hψ : ∀ D, InM (oneBlock B hB0) D → InM (oneBlock (ψ B) hψB0) (ψ D) := by
    intro D hD
    obtain ⟨z, hz, hnz⟩ := exists_single_le (oneBlock B hB0) hD
    have hw := hΘ ⟨z, hz⟩
    rw [hnz, Multiset.map_singleton] at hw
    have hmem : ψ D ∈ nonunit (Θ ⟨z, hz⟩).1.blocks := by rw [hw]; simp
    exact inM_of_le (Θ ⟨z, hz⟩).2 hmem
  have hinj' : Set.InjOn ψ {D | InM (oneBlock B hB0) D} := by
    intro D hD D' hD' e
    exact hinj (by simpa [inM_oneBlock_iff] using hD) (by simpa [inM_oneBlock_iff] using hD') e
  have := (theoremI_converse (oneBlock B hB0) (oneBlock (ψ B) hψB0) ψ hψ hinj' Θ hΘ).1
  intro T hT2 hTB G hG
  exact this T ((inM_oneBlock_iff hB0 T).mpr ⟨hT2, hTB⟩) G
    (fun D hD => (inM_oneBlock_iff hB0 D).mpr (hG D hD))

/-- **Theorem G of ANS-263**: for a bijection `ψ : M(x) → M(y)` with inverse `φ`, the sum condition
(a) of theorem I holds iff `ψ` is a local isomorphism `V_B ≅ V_{ψ B}` on every maximal non-unit
block `B` of `x`, and `φ` is one on every maximal non-unit block of `y`. -/
theorem theoremG [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E) :
    (∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) ↔
    ((∀ B, IsMaxBlock x B → 2 ≤ B.card → LocalIso ψ B) ∧
      (∀ B, IsMaxBlock y B → 2 ≤ B.card → LocalIso φ B)) := by
  constructor
  · intro ha
    have ha' := condA_symm x y ψ φ hφ hψφ ha
    exact ⟨fun B hB hB2 => localIso_of_condA x y ψ φ hψ hφ hφψ hψφ ha hB.1 hB2,
      fun B hB hB2 => localIso_of_condA y x φ ψ hφ hψ hψφ hφψ ha' hB.1 hB2⟩
  · rintro ⟨hl, hl'⟩ T hT G hG
    -- the sum condition on one maximal block of `x`
    obtain ⟨B, hBmax, hTB⟩ := exists_maxBlock x hT
    have hB2 : 2 ≤ B.card := hT.1.trans (Multiset.card_le_card hTB)
    have hinjB : Set.InjOn ψ {D | 2 ≤ D.card ∧ D ≤ B} := by
      intro D hD D' hD' e
      rw [← hφψ D ⟨hD.1, B, hBmax.1, hD.2⟩, ← hφψ D' ⟨hD'.1, B, hBmax.1, hD'.2⟩, e]
    have locB := condA_of_localIso ψ hinjB (hl B hBmax hB2)
    -- and on one maximal block of `y` above `ψ T`
    have hψT := hψ T hT
    obtain ⟨B', hB'max, hTB'⟩ := exists_maxBlock y hψT
    have hB'2 : 2 ≤ B'.card := hψT.1.trans (Multiset.card_le_card hTB')
    have hinjB' : Set.InjOn φ {D | 2 ≤ D.card ∧ D ≤ B'} := by
      intro D hD D' hD' e
      rw [← hψφ D ⟨hD.1, B', hB'max.1, hD.2⟩, ← hψφ D' ⟨hD'.1, B', hB'max.1, hD'.2⟩, e]
    have locB' := condA_of_localIso φ hinjB' (hl' B' hB'max hB'2)
    constructor
    · intro h
      exact (locB T hT.1 hTB G (fun D hD =>
        ⟨(hG D hD).1, ((Multiset.le_sum_of_mem hD).trans h).trans hTB⟩)).mp h
    · intro h
      have hG' : ∀ E ∈ G.map ψ, 2 ≤ E.card ∧ E ≤ B' := by
        intro E hE
        obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
        exact ⟨(hψ D (hG D hD)).1, ((Multiset.le_sum_of_mem hE).trans h).trans hTB'⟩
      have := (locB' (ψ T) hψT.1 hTB' (G.map ψ) hG').mp h
      have hGm : (G.map ψ).map φ = G := by
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id G]
        exact Multiset.map_congr rfl (fun D hD => hφψ D (hG D hD))
      rwa [hGm, hφψ T hT] at this

end theoremG

end OMA.S_oeis_a369713

/-! ### The inductive step of theorem C (ANS-261), with shape recovery as a hypothesis

If `V_B ≅ [0̂,x]` with `x` having two non-unit blocks and `B` having two different colours, then the
coatoms `{q, B/q}` (`↓ ≅ V_{B/q}`) of two colours go to two different lower covers of `x`. If no
lower interval of an element with two non-unit blocks is `≅ V_{B/q}` (induction hypothesis) they are
simple; shape recovery (`V_G ≅ V_{B/q} ⇒ |G| = |B/q|`, theorem 1.2 of paper 4, taken as a
hypothesis) makes their non-unit blocks of size `≥ 3`, contradicting the uniqueness of such simple
lower covers (`simple_lowerCover_unique`). -/

namespace OMA.S_oeis_a369713

section theoremCstep

variable {α : Type*}

/-- An order isomorphism restricts to lower sets. -/
def iicRestrict {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) (a : P) :
    Set.Iic a ≃o Set.Iic (e a) where
  toFun w := ⟨e w, e.monotone w.2⟩
  invFun w := ⟨e.symm w, by
    have := e.symm.monotone w.2
    rwa [e.symm_apply_apply] at this⟩
  left_inv w := Subtype.ext (e.symm_apply_apply _)
  right_inv w := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.le_iff_le

/-- A lower set of a lower interval is the lower interval of the ambient poset. -/
def iicIic {P : Type*} [Preorder P] {x : P} (w : Set.Iic x) :
    Set.Iic w ≃o Set.Iic (w : P) where
  toFun v := ⟨v.1.1, v.2⟩
  invFun u := ⟨⟨u.1, u.2.trans w.2⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The lower interval of a simple element is `V_G` for its non-unit block `G`. -/
theorem iic_simple_iso [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) {G : Multiset α}
    (hG : 2 ≤ G.card) (hz : nonunit z.blocks = {G}) :
    Nonempty (Set.Iic z ≃o MultisetPartition G) := by
  have hG0 := ne_zero_of_two_le hG
  obtain ⟨Θ, -⟩ := iic_iso_of_nonunit_eq z (oneBlock G hG0)
    (by rw [hz, nonunit_oneBlock hG0 hG])
  exact ⟨Θ.trans (iicOneBlockIso G hG0)⟩

theorem oneBlock_isTop {B : Multiset α} (hB : B ≠ 0) (P : MultisetPartition B) :
    P ≤ oneBlock B hB := le_oneBlock hB P

/-- **Theorem C, inductive step for two colours** (ANS-261): let `B` have two different colours and
`|B| ≥ 4`. Assume (induction hypothesis) that for each colour `q` of `B` no element of `V_s` with
two non-unit blocks has lower interval `≅ V_{B/q}`, and (shape recovery) that `V_G ≅ V_{B/q}`
implies `|G| = |B/q|`. Then `V_B` is not isomorphic to the lower interval of an element of `V_s`
with two non-unit blocks. -/
theorem theoremC_step [DecidableEq α] {s B : Multiset α} {q1 q2 : α} (hq1 : q1 ∈ B) (hq2 : q2 ∈ B)
    (hq : q1 ≠ q2) (hB4 : 4 ≤ B.card) (x : MultisetPartition s) (hx : IsMulti x)
    (hind : ∀ q ∈ B, ∀ w : MultisetPartition s, IsMulti w →
      (Set.Iic w ≃o MultisetPartition (B.erase q)) → False)
    (hshape : ∀ q ∈ B, ∀ G : Multiset α, 2 ≤ G.card →
      (MultisetPartition G ≃o MultisetPartition (B.erase q)) → G.card = (B.erase q).card)
    (Φ : MultisetPartition B ≃o Set.Iic x) : False := by
  have hB0 : B ≠ 0 := ne_zero_of_two_le (by omega)
  have hB2 : 2 ≤ B.card := by omega
  have hcard : ∀ q ∈ B, (B.erase q).card + 1 = B.card := fun q hq => by
    rw [Multiset.card_erase_of_mem hq]
    exact Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.mpr ⟨q, hq⟩)
  -- `Φ` maps the top `B` to `x`
  have htop : (Φ (oneBlock B hB0)).1 = x := by
    apply le_antisymm (Φ (oneBlock B hB0)).2
    have := Φ.monotone (oneBlock_isTop hB0 (Φ.symm ⟨x, Set.mem_Iic.mpr le_rfl⟩))
    rw [Φ.apply_symm_apply] at this
    exact this
  -- `Φ` maps `0̂` to `0̂`
  have hbot : ∀ P : MultisetPartition B, (Φ P).1 = botP s → P = botP B := by
    intro P hP
    apply le_antisymm _ (botP_le P)
    have h1 : Φ P ≤ Φ (botP B) := by
      show (Φ P).1 ≤ (Φ (botP B)).1
      rw [hP]; exact botP_le _
    exact Φ.le_iff_le.mp h1
  -- the image of the coatom of colour `q`
  have image : ∀ q (hq : q ∈ B), ∃ G, 3 ≤ G.card ∧ G ∈ (Φ (coatomSplit B q hq hB2)).1.blocks ∧
      IsSimple (Φ (coatomSplit B q hq hB2)).1 ∧ (Φ (coatomSplit B q hq hB2)).1 ⋖ x := by
    intro q hq
    set c := coatomSplit B q hq hB2 with hc
    have hcov : c ⋖ oneBlock B hB0 := by
      rw [covBy_iff_split]
      refine ⟨{q}, B.erase q, 0, Multiset.singleton_ne_zero q, ?_, by simp [c, coatomSplit], ?_⟩
      · intro h0
        have := hcard q hq
        rw [h0] at this
        simp at this
        omega
      · simp [oneBlock, Multiset.singleton_add, Multiset.cons_erase hq]
    have hcovx : (Φ c).1 ⋖ x := by
      have := (iic_covBy_iff _ _).mp ((apply_covBy_apply_iff Φ).mpr hcov)
      rwa [htop] at this
    -- `↓Φ(c) ≅ V_{B/q}`
    obtain ⟨Ψ⟩ := coatomSplit_lower_interval B q hq (by omega)
    let E : Set.Iic (Φ c).1 ≃o MultisetPartition (B.erase q) :=
      ((iicIic (Φ c)).symm.trans (iicRestrict Φ c).symm).trans Ψ
    have hnm : ¬ IsMulti (Φ c).1 := fun h => hind q hq _ h E
    have hn0 : (nonunit (Φ c).1.blocks).card ≠ 0 := by
      intro h0
      have hcb := hbot c ((nonunit_card_eq_zero_iff _).mp h0)
      have hmem : B.erase q ∈ nonunit c.blocks := by
        apply Multiset.mem_filter.mpr
        refine ⟨by simp [c, coatomSplit], ?_⟩
        have := hcard q hq
        omega
      rw [hcb] at hmem
      have := (nonunit_card_eq_zero_iff (botP B)).mpr rfl
      rw [Multiset.card_eq_zero.mp this] at hmem
      simp at hmem
    have hsimple : IsSimple (Φ c).1 := by
      unfold IsSimple
      unfold IsMulti at hnm
      omega
    obtain ⟨D, G, R, hD, hG2, hR, hxb, hzb⟩ := simple_lowerCover_form hx hsimple hcovx
    have hnG : nonunit (Φ c).1.blocks = {G} := by
      rw [hzb]
      unfold nonunit
      rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun B hB => by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB; simp),
        Multiset.filter_cons_of_pos (p := fun D : Multiset α => 2 ≤ D.card) _ hG2,
        Multiset.filter_eq_nil.mpr (fun B hB => by rw [hR B hB]; omega)]
      simp
    obtain ⟨Γ⟩ := iic_simple_iso (Φ c).1 hG2 hnG
    have hGc := hshape q hq G hG2 (Γ.symm.trans E)
    refine ⟨G, ?_, by rw [hzb]; simp, hsimple, hcovx⟩
    have := hcard q hq
    omega
  obtain ⟨G1, hG13, hG1, hs1, hc1⟩ := image q1 hq1
  obtain ⟨G2, -, -, hs2, hc2⟩ := image q2 hq2
  have heq := simple_lowerCover_unique hx hs1 hs2 hc1 hc2 ⟨G1, hG1, hG13⟩
  have hcc := Φ.injective (Subtype.ext heq)
  have := congrArg MultisetPartition.blocks hcc
  have hmem : ({q1} : Multiset α) ∈ (coatomSplit B q2 hq2 hB2).blocks := by
    rw [← this]; simp [coatomSplit]
  simp only [coatomSplit, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact hq (Multiset.singleton_inj.mp h)
  · have := congrArg Multiset.card h
    have := hcard q2 hq2
    simp at *
    omega

end theoremCstep

end OMA.S_oeis_a369713

/-! ## Theorem C of ANS-261: the inductive steps without a shape hypothesis

`NoMulti β B`: no element with two non-unit blocks (of any `V_s` over the colours `β`) has lower
interval `≅ V_B`. Shape recovery (`shape_eq_of_iso`) replaces the hypothesis `hshape` of
`theoremC_step`. -/

namespace OMA.S_oeis_a369713

section theoremC

variable {α β : Type*}

/-- No element with two non-unit blocks has lower interval `≅ V_B`. -/
def NoMulti (β : Type*) (B : Multiset α) : Prop :=
  ∀ (s : Multiset β) (x : MultisetPartition s), IsMulti x →
    (Set.Iic x ≃o MultisetPartition B) → False

theorem card_dedup_replicate_le [DecidableEq α] (u : α) (m : ℕ) :
    (Multiset.replicate m u).dedup.card ≤ 1 := by
  obtain ⟨j, -, hj⟩ := Multiset.le_replicate_iff.mp (Multiset.dedup_le (Multiset.replicate m u))
  have hc := Multiset.count_dedup (Multiset.replicate m u) u
  rw [hj, Multiset.count_replicate_self] at hc
  rw [hj, Multiset.card_replicate]
  split_ifs at hc <;> omega

theorem eq_replicate_of_card_dedup [DecidableEq α] {G : Multiset α} (h : G.dedup.card ≤ 1)
    {g : α} (hg : g ∈ G) : G = Multiset.replicate G.card g := by
  apply Multiset.eq_replicate_card.mpr
  intro b hb
  by_contra hne
  have hg' : g ∈ G.dedup := Multiset.mem_dedup.mpr hg
  have hb' : b ∈ G.dedup.erase g := (Multiset.mem_erase_of_ne hne).mpr (Multiset.mem_dedup.mpr hb)
  have := Multiset.card_erase_add_one hg'
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨b, hb'⟩
  omega

/-- A multiset with the shape of `u^m` is a power of one colour. -/
theorem eq_replicate_of_shape [DecidableEq α] [DecidableEq β] (u : α) {m : ℕ} (hm : 1 ≤ m)
    {G : Multiset β} (h : shape (Multiset.replicate m u) = shape G) :
    ∃ g, G = Multiset.replicate m g := by
  have hc : G.card = m := by
    rw [← card_eq_sum_shape, ← h, card_eq_sum_shape, Multiset.card_replicate]
  have hd : G.dedup.card ≤ 1 := by
    have := congrArg Multiset.card h
    unfold shape at this
    rw [Multiset.card_map, Multiset.card_map] at this
    rw [← this]
    exact card_dedup_replicate_le u m
  obtain ⟨g, hg⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
  exact ⟨g, by rw [eq_replicate_of_card_dedup hd hg, hc]⟩

/-- An order isomorphism `[0̂, x] ≅ V_B` sends `0̂` to `0̂`. -/
theorem iso_botP {s : Multiset β} {x : MultisetPartition s} {B : Multiset α}
    (Φ : Set.Iic x ≃o MultisetPartition B) : Φ ⟨botP s, botP_le x⟩ = botP B := by
  apply le_antisymm _ (botP_le _)
  have h1 : (⟨botP s, botP_le x⟩ : Set.Iic x) ≤ Φ.symm (botP B) := by
    show botP s ≤ (Φ.symm (botP B)).1
    exact botP_le _
  have := Φ.monotone h1
  rwa [Φ.apply_symm_apply] at this

/-- `a` is an atom above the given bottom `b`. -/
def IsAtomAbove {P : Type*} [PartialOrder P] (b a : P) : Prop := a ≠ b ∧ ∀ z ≤ a, z = b ∨ z = a

theorem isAtomAbove_map {P Q : Type*} [PartialOrder P] [PartialOrder Q] (Φ : P ≃o Q) {b a : P}
    (h : IsAtomAbove b a) : IsAtomAbove (Φ b) (Φ a) := by
  refine ⟨fun e => h.1 (Φ.injective e), fun z hz => ?_⟩
  have := h.2 (Φ.symm z) (by rw [← Φ.le_iff_le, Φ.apply_symm_apply]; exact hz)
  rcases this with e | e
  · left; rw [← e, Φ.apply_symm_apply]
  · right; rw [← e, Φ.apply_symm_apply]

theorem pack_single_of_le [DecidableEq α] {D E : Multiset α} {W : Multiset (Multiset α)}
    (hE : E ∈ W) (hDE : D ≤ E) : Pack {D} W := by
  refine ⟨{D} ::ₘ (W.erase E).map (fun _ => 0), by simp, ?_⟩
  have key : Multiset.Rel (fun G E => Multiset.sum G ≤ E)
      ({D} ::ₘ (W.erase E).map (fun _ => (0 : Multiset (Multiset α)))) (E ::ₘ W.erase E) := by
    refine Multiset.Rel.cons (by simpa using hDE) ?_
    rw [Multiset.rel_map_left]
    exact Multiset.rel_refl_of_refl_on (fun _ _ => by simp)
  rwa [Multiset.cons_erase hE] at key

theorem nonunit_botP (t : Multiset α) : nonunit (botP t).blocks = 0 := by
  unfold nonunit botP singletons
  apply Multiset.filter_eq_nil.mpr
  intro D hD
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hD
  simp

/-- An element whose only non-unit block has two elements is an atom. -/
theorem isAtomAbove_of_single [DecidableEq α] {s : Multiset α} (z : MultisetPartition s)
    {D : Multiset α} (hD : D.card = 2) (hz : nonunit z.blocks = {D}) :
    IsAtomAbove (botP s) z := by
  refine ⟨fun e => by rw [e, nonunit_botP] at hz; simp at hz, fun w hw => ?_⟩
  have hp := (le_iff_pack w z).mp hw
  rw [hz, pack_singleton_iff] at hp
  by_cases h0 : nonunit w.blocks = 0
  · left
    exact (nonunit_card_eq_zero_iff w).mp (by rw [h0]; rfl)
  · right
    obtain ⟨E, hE⟩ := Multiset.exists_mem_of_ne_zero h0
    have hE2 := (Multiset.mem_filter.mp hE).2
    have hED : E ≤ D := (Multiset.le_sum_of_mem hE).trans hp
    have hEq : E = D := Multiset.eq_of_le_of_card_le hED (by omega)
    rw [hEq] at hE
    apply eq_of_nonunit_eq
    rw [hz, ← Multiset.cons_erase hE]
    have hrest : (nonunit w.blocks).erase D = 0 := by
      have hs := hp
      rw [← Multiset.cons_erase hE, Multiset.sum_cons] at hs
      have hs0 : ((nonunit w.blocks).erase D).sum = 0 := by
        have h' : D + ((nonunit w.blocks).erase D).sum ≤ D + 0 := by simpa using hs
        exact le_antisymm (le_of_add_le_add_left h') (Multiset.zero_le _)
      apply eq_zero_of_sum_eq_zero _ hs0
      intro C hC h0
      have := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hC)).2
      rw [h0] at this; simp at this
    rw [hrest]
    rfl

/-- In `V(u^n)` all atoms are equal (to `{u²}`). -/
theorem atom_replicate [DecidableEq α] (u : α) (n : ℕ) (z : MultisetPartition (Multiset.replicate n u))
    (hz : IsAtomAbove (botP _) z) : nonunit z.blocks = {{u, u}} := by
  have hne : nonunit z.blocks ≠ 0 := fun h0 =>
    hz.1 ((nonunit_card_eq_zero_iff z).mp (by rw [h0]; rfl))
  obtain ⟨E, hE⟩ := Multiset.exists_mem_of_ne_zero hne
  have hE2 := (Multiset.mem_filter.mp hE).2
  have hEn : E ≤ Multiset.replicate n u := by
    have := Multiset.le_sum_of_mem (Multiset.mem_of_mem_filter hE)
    rw [z.sum_blocks] at this
    exact this
  obtain ⟨k, hk, hEk⟩ := Multiset.le_replicate_iff.mp hEn
  have hk2 : 2 ≤ k := by rw [hEk, Multiset.card_replicate] at hE2; exact hE2
  have huu : ({u, u} : Multiset α) = Multiset.replicate 2 u := by simp [Multiset.replicate_succ]
  have hsum : ({{u, u}} : Multiset (Multiset α)).sum ≤ Multiset.replicate n u := by
    rw [Multiset.sum_singleton, huu]
    exact (Multiset.replicate_le_replicate u).mpr (by omega)
  let w := ofNonunit (Multiset.replicate n u) {{u, u}} (by simp) hsum
  have hw : nonunit w.blocks = {{u, u}} := nonunit_ofNonunit _ _ _ _
  have hwz : w ≤ z := by
    rw [le_iff_pack, hw]
    refine pack_single_of_le hE ?_
    rw [hEk, huu]
    exact (Multiset.replicate_le_replicate u).mpr hk2
  rcases hz.2 w hwz with e | e
  · rw [e, nonunit_botP] at hw; simp at hw
  · rw [← e, hw]

end theoremC

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section theoremC2

variable {α β : Type*}

theorem card_erase_add_one' [DecidableEq α] {B : Multiset α} {q : α} (hq : q ∈ B) :
    (B.erase q).card + 1 = B.card := by
  rw [Multiset.card_erase_of_mem hq]
  exact Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.mpr ⟨q, hq⟩)

/-- The image of the singleton coatom `{q, B/q}` under `V_B ≅ [0̂, x]` (`x` with two non-unit
blocks) when `B/q` is not the lower interval of an element with two non-unit blocks: it is a simple
lower cover of `x`, obtained by splitting a block `D` of degree 2, and `V_G ≅ V_{B/q}` for its
non-unit block `G`. -/
theorem coatom_image [DecidableEq α] [DecidableEq β] {B : Multiset α} {q : α} (hq : q ∈ B)
    (hB3 : 3 ≤ B.card) {s : Multiset β} (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : MultisetPartition B ≃o Set.Iic x) (hnm : NoMulti β (B.erase q)) :
    ∃ D G R, D.card = 2 ∧ 2 ≤ G.card ∧ (∀ C ∈ R, C.card = 1) ∧ x.blocks = D ::ₘ G ::ₘ R ∧
      (Φ (coatomSplit B q hq (by omega))).1.blocks = singletons D + G ::ₘ R ∧
      IsSimple (Φ (coatomSplit B q hq (by omega))).1 ∧
      (Φ (coatomSplit B q hq (by omega))).1 ⋖ x ∧
      Nonempty (MultisetPartition (B.erase q) ≃o MultisetPartition G) := by
  have hB0 : B ≠ 0 := ne_zero_of_two_le (by omega)
  have hB2 : 2 ≤ B.card := by omega
  have hc := card_erase_add_one' hq
  have htop : (Φ (oneBlock B hB0)).1 = x := by
    apply le_antisymm (Φ (oneBlock B hB0)).2
    have := Φ.monotone (oneBlock_isTop hB0 (Φ.symm ⟨x, Set.mem_Iic.mpr le_rfl⟩))
    rw [Φ.apply_symm_apply] at this
    exact this
  have hbot : ∀ P : MultisetPartition B, (Φ P).1 = botP s → P = botP B := by
    intro P hP
    apply le_antisymm _ (botP_le P)
    have h1 : Φ P ≤ Φ (botP B) := by
      show (Φ P).1 ≤ (Φ (botP B)).1
      rw [hP]; exact botP_le _
    exact Φ.le_iff_le.mp h1
  set c := coatomSplit B q hq hB2 with hcdef
  have hcov : c ⋖ oneBlock B hB0 := by
    rw [covBy_iff_split]
    refine ⟨{q}, B.erase q, 0, Multiset.singleton_ne_zero q, ?_, by simp [c, coatomSplit], ?_⟩
    · intro h0
      rw [h0] at hc
      simp at hc
      omega
    · simp [oneBlock, Multiset.singleton_add, Multiset.cons_erase hq]
  have hcovx : (Φ c).1 ⋖ x := by
    have := (iic_covBy_iff _ _).mp ((apply_covBy_apply_iff Φ).mpr hcov)
    rwa [htop] at this
  obtain ⟨Ψ⟩ := coatomSplit_lower_interval B q hq (by omega)
  let E : Set.Iic (Φ c).1 ≃o MultisetPartition (B.erase q) :=
    ((iicIic (Φ c)).symm.trans (iicRestrict Φ c).symm).trans Ψ
  have hnm' : ¬ IsMulti (Φ c).1 := fun h => hnm s _ h E
  have hn0 : (nonunit (Φ c).1.blocks).card ≠ 0 := by
    intro h0
    have hcb := hbot c ((nonunit_card_eq_zero_iff _).mp h0)
    have hmem : B.erase q ∈ nonunit c.blocks := by
      apply Multiset.mem_filter.mpr
      refine ⟨by simp [c, coatomSplit], ?_⟩
      omega
    rw [hcb, nonunit_botP] at hmem
    simp at hmem
  have hsimple : IsSimple (Φ c).1 := by
    unfold IsSimple
    unfold IsMulti at hnm'
    omega
  obtain ⟨D, G, R, hD, hG2, hR, hxb, hzb⟩ := simple_lowerCover_form hx hsimple hcovx
  have hnG : nonunit (Φ c).1.blocks = {G} := by
    rw [hzb]
    unfold nonunit
    rw [Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun B hB => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB; simp),
      Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hG2,
      Multiset.filter_eq_nil.mpr (fun B hB => by rw [hR B hB]; omega)]
    simp
  obtain ⟨Γ⟩ := iic_simple_iso (Φ c).1 hG2 hnG
  exact ⟨D, G, R, hD, hG2, hR, hxb, hzb, hsimple, hcovx, ⟨E.symm.trans Γ⟩⟩

/-- **Theorem C, step for two colours** (ANS-261): if `|B| ≥ 4` and two different colours
`q₁, q₂` of `B` have `NoMulti (B/qᵢ)`, then `NoMulti B`. No shape hypothesis is needed. -/
theorem noMulti_two_colours [DecidableEq α] [DecidableEq β] {B : Multiset α} {q1 q2 : α}
    (hq1 : q1 ∈ B) (hq2 : q2 ∈ B) (hq : q1 ≠ q2) (hB4 : 4 ≤ B.card)
    (h1 : NoMulti β (B.erase q1)) (h2 : NoMulti β (B.erase q2)) : NoMulti β B := by
  intro s x hx Φ'
  have hB2 : 2 ≤ B.card := by omega
  let Φ := Φ'.symm
  obtain ⟨D1, G1, R1, -, -, -, -, hzb1, hs1, hc1, ⟨e1⟩⟩ := coatom_image hq1 (by omega) x hx Φ h1
  obtain ⟨D2, G2, R2, -, -, -, -, -, hs2, hc2, -⟩ := coatom_image hq2 (by omega) x hx Φ h2
  have hsh1 := shape_eq_of_iso (B.erase q1) G1 (by have := card_erase_add_one' hq1; omega) e1
  have hG13 : 3 ≤ G1.card := by
    have := card_erase_add_one' hq1
    rw [← card_eq_sum_shape G1, ← hsh1, card_eq_sum_shape]
    omega
  have heq := simple_lowerCover_unique hx hs1 hs2 hc1 hc2 ⟨G1, by rw [hzb1]; simp, hG13⟩
  have hcc := Φ.injective (Subtype.ext heq)
  have := congrArg MultisetPartition.blocks hcc
  have hmem : ({q1} : Multiset α) ∈ (coatomSplit B q2 hq2 hB2).blocks := by
    rw [← this]; simp [coatomSplit]
  simp only [coatomSplit, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact hq (Multiset.singleton_inj.mp h)
  · have := congrArg Multiset.card h
    have := card_erase_add_one' hq2
    simp at *
    omega

/-- The exceptional partner of `V(u^n)`: `x̄ = {w², w^{n-1}}` (ANS-261, the case `D = w²`). -/
def MonoExcluded (β : Type*) (α : Type*) (n : ℕ) : Prop :=
  ∀ (u : α) (s : Multiset β) (x : MultisetPartition s) (g : β),
    nonunit x.blocks = {{g, g}, Multiset.replicate (n - 1) g} →
    (Set.Iic x ≃o MultisetPartition (Multiset.replicate n u)) → False

/-- **Theorem C, step for one colour** (ANS-261): if `NoMulti (u^{n-1})` (`n ≥ 5`), then
`V(u^n)` is not the lower interval of an element with two non-unit blocks, except possibly for
`x̄ = {w², w^{n-1}}`. In the other case `x̄ = {D, w^{n-1}}` with `D ∤ w^{n-1}`, the interval has two
atoms while `V(u^n)` has one. -/
theorem noMulti_one_colour [DecidableEq α] [DecidableEq β] (u : α) {n : ℕ} (hn : 5 ≤ n)
    (hIH : NoMulti β (Multiset.replicate (n - 1) u)) (hmono : MonoExcluded β α n) :
    NoMulti β (Multiset.replicate n u) := by
  intro s x hx Φ'
  set B := Multiset.replicate n u with hBdef
  have hBc : B.card = n := Multiset.card_replicate n u
  have hu : u ∈ B := Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  have herase : B.erase u = Multiset.replicate (n - 1) u := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hBdef, hk, Multiset.replicate_succ, Multiset.erase_cons_head]
    simp
  have hIH' : NoMulti β (B.erase u) := by rw [herase]; exact hIH
  obtain ⟨D, G, R, hD, hG2, hR, hxb, -, -, -, ⟨e⟩⟩ :=
    coatom_image hu (by omega) x hx Φ'.symm hIH'
  have hsh := shape_eq_of_iso (B.erase u) G (by have := card_erase_add_one' hu; omega) e
  rw [herase] at hsh
  obtain ⟨g, rfl⟩ := eq_replicate_of_shape u (by omega) hsh
  have hnx : nonunit x.blocks = {D, Multiset.replicate (n - 1) g} := by
    rw [hxb]
    unfold nonunit
    rw [Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ (by omega),
      Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hG2,
      Multiset.filter_eq_nil.mpr (fun B hB => by rw [hR B hB]; omega)]
    rfl
  have hgg : ({g, g} : Multiset β) = Multiset.replicate 2 g := by simp [Multiset.replicate_succ]
  by_cases hDG : D ≤ Multiset.replicate (n - 1) g
  · obtain ⟨j, -, hj⟩ := Multiset.le_replicate_iff.mp hDG
    have hj2 : j = 2 := by rw [hj, Multiset.card_replicate] at hD; exact hD
    rw [hj, hj2, ← hgg] at hnx
    exact hmono u s x g hnx Φ'
  · -- two different atoms `{D}` and `{g²}` below `x`
    have hns : (nonunit x.blocks).sum ≤ s := nonunit_sum_le x
    have hD' : D ∈ nonunit x.blocks := by rw [hnx]; simp
    have hG' : Multiset.replicate (n - 1) g ∈ nonunit x.blocks := by rw [hnx]; simp
    have hgG : ({g, g} : Multiset β) ≤ Multiset.replicate (n - 1) g := by
      rw [hgg]; exact (Multiset.replicate_le_replicate g).mpr (by omega)
    have hs1 : ({D} : Multiset (Multiset β)).sum ≤ s := by
      rw [Multiset.sum_singleton]
      exact (Multiset.le_sum_of_mem hD').trans hns
    have hs2 : ({{g, g}} : Multiset (Multiset β)).sum ≤ s := by
      rw [Multiset.sum_singleton]
      exact (hgG.trans (Multiset.le_sum_of_mem hG')).trans hns
    let a1 := ofNonunit s {D} (by simp; omega) hs1
    let a2 := ofNonunit s {{g, g}} (by simp) hs2
    have hn1 : nonunit a1.blocks = {D} := nonunit_ofNonunit _ _ _ _
    have hn2 : nonunit a2.blocks = {{g, g}} := nonunit_ofNonunit _ _ _ _
    have hle1 : a1 ≤ x := by rw [le_iff_pack, hn1]; exact pack_single_of_le hD' le_rfl
    have hle2 : a2 ≤ x := by rw [le_iff_pack, hn2]; exact pack_single_of_le hG' hgG
    have hat : ∀ (a : MultisetPartition s) (ha : a ≤ x), IsAtomAbove (botP s) a →
        nonunit (Φ' ⟨a, ha⟩).blocks = {{u, u}} := by
      intro a ha hA
      have hA' : IsAtomAbove (⟨botP s, botP_le x⟩ : Set.Iic x) ⟨a, ha⟩ :=
        ⟨fun e => hA.1 (congrArg Subtype.val e), fun z hz => by
          rcases hA.2 z.1 hz with e | e
          · left; exact Subtype.ext e
          · right; exact Subtype.ext e⟩
      have := isAtomAbove_map Φ' hA'
      rw [iso_botP] at this
      exact atom_replicate u n _ this
    have e1 := hat a1 hle1 (isAtomAbove_of_single a1 hD hn1)
    have e2 := hat a2 hle2 (isAtomAbove_of_single a2 (by simp) hn2)
    have := Φ'.injective (eq_of_nonunit_eq (e1.trans e2.symm))
    have := congrArg (fun z : Set.Iic x => nonunit z.1.blocks) this
    simp only [hn1, hn2, Multiset.singleton_inj] at this
    exact hDG (this ▸ hgG)

/-- **Theorem C for `|B| ≥ 6`** (ANS-261), from the case `|B| = 6` and the exceptional partners
`{w², w^{n-1}}` of `V(u^n)`, `n ≥ 7`: no element with two non-unit blocks has a lower interval
`≅ V_B` with `|B| ≥ 6`. -/
theorem noMulti_of_ge_six [DecidableEq α] [DecidableEq β]
    (h6 : ∀ B : Multiset α, B.card = 6 → NoMulti β B)
    (hmono : ∀ n, 7 ≤ n → MonoExcluded β α n) :
    ∀ B : Multiset α, 6 ≤ B.card → NoMulti β B := by
  suffices key : ∀ n, 6 ≤ n → ∀ B : Multiset α, B.card = n → NoMulti β B from
    fun B hB => key B.card hB B rfl
  intro n hn6
  induction n, hn6 using Nat.le_induction with
  | base => exact h6
  | succ n hn6 ih =>
    intro B hn
    by_cases h : ∃ q1 ∈ B, ∃ q2 ∈ B, q1 ≠ q2
    · obtain ⟨q1, hq1, q2, hq2, hq⟩ := h
      have c1 := card_erase_add_one' hq1
      have c2 := card_erase_add_one' hq2
      exact noMulti_two_colours hq1 hq2 hq (by omega) (ih _ (by omega)) (ih _ (by omega))
    · push Not at h
      obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < B.card by omega)
      have hBu : B = Multiset.replicate (n + 1) u := by
        rw [← hn]; exact Multiset.eq_replicate_card.mpr (fun b hb => h b hb u hu)
      rw [hBu]
      exact noMulti_one_colour u (by omega)
        (ih _ (by rw [Multiset.card_replicate]; omega))
        (hmono (n + 1) (by omega))

end theoremC2

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section theoremC3

variable {α β : Type*}

/-- In `V_B` with `|B| ≤ 2` there is only one element besides `0̂`. -/
theorem eq_of_ne_botP_card_le_two [DecidableEq α] {B : Multiset α} (hB : B.card ≤ 2)
    (P : MultisetPartition B) (hP : P ≠ botP B) : P.blocks = {B} := by
  have hne : nonunit P.blocks ≠ 0 := fun h0 =>
    hP ((nonunit_card_eq_zero_iff P).mp (by rw [h0]; rfl))
  obtain ⟨E, hE⟩ := Multiset.exists_mem_of_ne_zero hne
  have hEP := Multiset.mem_of_mem_filter hE
  have hE2 := (Multiset.mem_filter.mp hE).2
  have hEB : E ≤ B := by
    have := Multiset.le_sum_of_mem hEP
    rwa [P.sum_blocks] at this
  have hEq : E = B := Multiset.eq_of_le_of_card_le hEB (by omega)
  rw [hEq] at hEP
  have hs := P.sum_blocks
  rw [← Multiset.cons_erase hEP, Multiset.sum_cons] at hs
  have h0 : (P.blocks.erase B).sum = 0 := by
    have h' : B + (P.blocks.erase B).sum = B + 0 := by rw [hs, add_zero]
    exact add_left_cancel h'
  have h1 := eq_zero_of_sum_eq_zero (fun C hC => P.blocks_ne_zero C (Multiset.mem_of_mem_erase hC)) h0
  rw [← Multiset.cons_erase hEP, h1]
  rfl

/-- **Theorem C, `|B| ≤ 2`**: `V_B` is a chain of length `≤ 1`. -/
theorem noMulti_card_le_two [DecidableEq α] [DecidableEq β] {B : Multiset α} (hB : B.card ≤ 2) :
    NoMulti β B := by
  intro s x hx Φ
  have hne : nonunit x.blocks ≠ 0 := by
    intro h0; unfold IsMulti at hx; rw [h0] at hx; simp at hx
  obtain ⟨D, hD⟩ := Multiset.exists_mem_of_ne_zero hne
  have hD2 := (Multiset.mem_filter.mp hD).2
  have hs1 : ({D} : Multiset (Multiset β)).sum ≤ s := by
    rw [Multiset.sum_singleton]
    exact (Multiset.le_sum_of_mem hD).trans (nonunit_sum_le x)
  let w := ofNonunit s {D} (by simpa using hD2) hs1
  have hw : nonunit w.blocks = {D} := nonunit_ofNonunit _ _ _ _
  have hwx : w ≤ x := by rw [le_iff_pack, hw]; exact pack_single_of_le hD le_rfl
  have hb := iso_botP Φ
  have hwb : Φ ⟨w, hwx⟩ ≠ botP B := by
    rw [← hb]; intro e
    have := congrArg (fun z : Set.Iic x => nonunit z.1.blocks) (Φ.injective e)
    simp only [hw, nonunit_botP] at this
    simp at this
  have hxb : Φ ⟨x, Set.mem_Iic.mpr le_rfl⟩ ≠ botP B := by
    rw [← hb]; intro e
    have := congrArg (fun z : Set.Iic x => nonunit z.1.blocks) (Φ.injective e)
    simp only [nonunit_botP] at this
    exact hne this
  have := Φ.injective (MultisetPartition.ext ((eq_of_ne_botP_card_le_two hB _ hwb).trans
    (eq_of_ne_botP_card_le_two hB _ hxb).symm))
  have := congrArg (fun z : Set.Iic x => (nonunit z.1.blocks).card) this
  simp only [hw, Multiset.card_singleton] at this
  unfold IsMulti at hx
  omega

theorem coatomSplit_ne [DecidableEq α] {B : Multiset α} {q1 q2 : α} (hq1 : q1 ∈ B) (hq2 : q2 ∈ B)
    (hq : q1 ≠ q2) (hB3 : 3 ≤ B.card) :
    coatomSplit B q1 hq1 (by omega) ≠ coatomSplit B q2 hq2 (by omega) := by
  intro e
  have := congrArg MultisetPartition.blocks e
  have hmem : ({q1} : Multiset α) ∈ (coatomSplit B q2 hq2 (by omega)).blocks := by
    rw [← this]; simp [coatomSplit]
  simp only [coatomSplit, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact hq (Multiset.singleton_inj.mp h)
  · have := congrArg Multiset.card h
    have := card_erase_add_one' hq2
    simp at *
    omega

/-- **Theorem C, shape `(1,1,1)`**: three different colours give three different simple lower
covers of `x`, but `x` (with exactly two non-unit blocks) has at most two. -/
theorem noMulti_three_colours [DecidableEq α] [DecidableEq β] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : NoMulti β ({a, b, c} : Multiset α) := by
  intro s x hx Φ'
  set B : Multiset α := {a, b, c} with hBdef
  have hB3 : B.card = 3 := by simp [hBdef]
  have ha : a ∈ B := by simp [hBdef]
  have hb : b ∈ B := by simp [hBdef]
  have hc : c ∈ B := by simp [hBdef]
  have h2 : ∀ q ∈ B, NoMulti β (B.erase q) := fun q hq =>
    noMulti_card_le_two (by have := card_erase_add_one' hq; omega)
  let Φ := Φ'.symm
  -- each coatom goes to a simple lower cover keeping one non-unit block `G_q` of `x`
  have key : ∀ q (hq : q ∈ B), ∃ G, G ∈ nonunit x.blocks ∧
      (∃ D, nonunit x.blocks = {D, G}) ∧
      nonunit (Φ (coatomSplit B q hq (by omega))).1.blocks = {G} := by
    intro q hq
    obtain ⟨D, G, R, hD, hG2, hR, hxb, hzb, -, -, -⟩ := coatom_image hq (by omega) x hx Φ (h2 q hq)
    have hnx : nonunit x.blocks = {D, G} := by
      rw [hxb]
      unfold nonunit
      rw [Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ (by omega),
        Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hG2,
        Multiset.filter_eq_nil.mpr (fun B hB => by rw [hR B hB]; omega)]
      rfl
    refine ⟨G, by rw [hnx]; simp, ⟨D, hnx⟩, ?_⟩
    rw [hzb]
    unfold nonunit
    rw [Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun B hB => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hB; simp),
      Multiset.filter_cons_of_pos (p := fun D : Multiset β => 2 ≤ D.card) _ hG2,
      Multiset.filter_eq_nil.mpr (fun B hB => by rw [hR B hB]; omega)]
    simp
  obtain ⟨Ga, -, ⟨Da, hDa⟩, hza⟩ := key a ha
  obtain ⟨Gb, hGb, -, hzb⟩ := key b hb
  obtain ⟨Gc, hGc, -, hzc⟩ := key c hc
  have hne : ∀ q1 q2 (h1 : q1 ∈ B) (h2 : q2 ∈ B), q1 ≠ q2 → ∀ G1 G2,
      nonunit (Φ (coatomSplit B q1 h1 (by omega))).1.blocks = {G1} →
      nonunit (Φ (coatomSplit B q2 h2 (by omega))).1.blocks = {G2} → G1 ≠ G2 := by
    intro q1 q2 h1 h2 hq G1 G2 e1 e2 hG
    apply coatomSplit_ne h1 h2 hq (by omega)
    apply Φ.injective
    apply Subtype.ext
    apply eq_of_nonunit_eq
    rw [e1, e2, hG]
  have nab := hne a b ha hb hab _ _ hza hzb
  have nac := hne a c ha hc hac _ _ hza hzc
  have nbc := hne b c hb hc hbc _ _ hzb hzc
  rw [hDa] at hGb hGc
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hGb hGc
  rcases hGb with e | e
  · rcases hGc with e' | e'
    · exact nbc (e.trans e'.symm)
    · exact nac e'.symm
  · exact nab e.symm

end theoremC3

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section theoremC4

variable {α β : Type*}

theorem shape_eq_cons [DecidableEq α] {B : Multiset α} {q : α} (hq : q ∈ B) :
    shape B = B.count q ::ₘ (B.dedup.erase q).map (fun a => B.count a) := by
  unfold shape
  conv_lhs => rw [← Multiset.cons_erase (Multiset.mem_dedup.mpr hq)]
  rw [Multiset.map_cons]

/-- Removing one element of colour `q` lowers the multiplicity of `q` by one. -/
theorem shape_erase [DecidableEq α] {B : Multiset α} {q : α} (hq : q ∈ B) :
    shape (B.erase q) = (shape B).erase (B.count q) +
      (if 2 ≤ B.count q then {B.count q - 1} else 0) := by
  have hqd : q ∈ B.dedup := Multiset.mem_dedup.mpr hq
  have hrest : (B.dedup.erase q).map (fun a => (B.erase q).count a) =
      (B.dedup.erase q).map (fun a => B.count a) := by
    apply Multiset.map_congr rfl
    intro a ha
    have hne : a ≠ q := ((Multiset.nodup_dedup B).mem_erase_iff.mp ha).1
    exact Multiset.count_erase_of_ne hne B
  rw [shape_eq_cons hq, Multiset.erase_cons_head]
  have hcq : (B.erase q).count q = B.count q - 1 := Multiset.count_erase_self q B
  have hpos : 1 ≤ B.count q := Multiset.one_le_count_iff_mem.mpr hq
  by_cases h2 : 2 ≤ B.count q
  · rw [if_pos h2]
    have hq' : q ∈ B.erase q := Multiset.count_pos.mp (by omega)
    rw [shape_eq_cons hq', hcq]
    have hd : (B.erase q).dedup.erase q = B.dedup.erase q := by
      congr 1
      apply (Multiset.nodup_dedup _).ext (Multiset.nodup_dedup _) |>.mpr
      intro a
      rw [Multiset.mem_dedup, Multiset.mem_dedup]
      by_cases haq : a = q
      · subst haq; exact ⟨fun _ => hq, fun _ => hq'⟩
      · exact Multiset.mem_erase_of_ne haq
    rw [hd, hrest, add_comm, Multiset.singleton_add]
  · rw [if_neg h2, add_zero]
    have hq' : q ∉ B.erase q := fun h => by
      have := Multiset.count_pos.mpr h
      omega
    have hd : (B.erase q).dedup = B.dedup.erase q := by
      apply (Multiset.nodup_dedup _).ext ((Multiset.nodup_dedup _).erase q) |>.mpr
      intro a
      rw [Multiset.mem_dedup, (Multiset.nodup_dedup B).mem_erase_iff, Multiset.mem_dedup]
      by_cases haq : a = q
      · subst haq; exact ⟨fun h => absurd h hq', fun h => absurd rfl h.1⟩
      · rw [Multiset.mem_erase_of_ne haq]; exact ⟨fun h => ⟨haq, h⟩, fun h => h.2⟩
    unfold shape
    rw [hd, hrest]

/-- The shapes allowed by theorem C (the set `X'`). -/
def XS : Multiset (Multiset ℕ) := {{2, 1}, {3}, {4}, {3, 1}, {4, 1}}

/-- The shapes left to the finite base of theorem C (ANS-261: base `|B| ≤ 6`; the shape `(6)` is
reduced to `(5)` here). -/
def HardS : Multiset (Multiset ℕ) :=
  {{2, 2}, {2, 1, 1}, {3, 2}, {3, 1, 1}, {5}, {5, 1}, {4, 2}, {4, 1, 1}}

/-- The shape after removing one element of a colour of multiplicity `c`. -/
def decS (l : Multiset ℕ) (c : ℕ) : Multiset ℕ := l.erase c + (if 2 ≤ c then {c - 1} else 0)

/-- Two colours (counted with multiplicity in the shape) whose removal leaves a shape outside
`X'`. -/
def GoodS (l : Multiset ℕ) : Prop := 2 ≤ (l.filter (fun c => decS l c ∉ XS)).card

instance (l : Multiset ℕ) : Decidable (GoodS l) := inferInstanceAs (Decidable (2 ≤ _))

/-- The shapes of total `≤ 6` written by multiplicities. -/
def shapeOf (m1 m2 m3 m4 m5 m6 : ℕ) : Multiset ℕ :=
  Multiset.replicate m1 1 + Multiset.replicate m2 2 + Multiset.replicate m3 3 +
    Multiset.replicate m4 4 + Multiset.replicate m5 5 + Multiset.replicate m6 6

/-- The finite statement checked for each shape of total `≤ 6`. -/
def SmallOK (l : Multiset ℕ) : Prop :=
  (l.sum = 3 → l ∉ XS → l = {1, 1, 1}) ∧
    (4 ≤ l.sum → l.sum ≤ 6 → l ∉ XS → l ∉ HardS → 2 ≤ l.card → GoodS l)

instance (l : Multiset ℕ) : Decidable (SmallOK l) := by unfold SmallOK; infer_instance

/-- The finite part of the reduction (partitions of `3, …, 6`). -/
theorem shapes_small : ∀ m1 < 7, ∀ m2 < 4, ∀ m3 < 3, ∀ m4 < 2, ∀ m5 < 2, ∀ m6 < 2,
    SmallOK (shapeOf m1 m2 m3 m4 m5 m6) := by
  decide

theorem count_mul_le_sum (l : Multiset ℕ) (i : ℕ) : l.count i * i ≤ l.sum := by
  have h := Multiset.le_count_iff_replicate_le.mp (le_refl (l.count i))
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp h
  have hs : l.sum = l.count i * i + t.sum := by
    conv_lhs => rw [ht]
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
  omega

theorem eq_shapeOf (l : Multiset ℕ) (h1 : ∀ a ∈ l, 1 ≤ a ∧ a ≤ 6) :
    l = shapeOf (l.count 1) (l.count 2) (l.count 3) (l.count 4) (l.count 5) (l.count 6) := by
  ext j
  simp only [shapeOf, Multiset.count_add, Multiset.count_replicate]
  by_cases hr : 1 ≤ j ∧ j ≤ 6
  · obtain ⟨a, b⟩ := hr
    interval_cases j <;> simp
  · have hj : j ∉ l := fun hj => hr (h1 j hj)
    rw [Multiset.count_eq_zero.mpr hj]
    split_ifs <;> omega

theorem shapes_small' (l : Multiset ℕ) (hb : ∀ a ∈ l, 1 ≤ a ∧ a ≤ 6) (hs : l.sum ≤ 6) :
    (l.sum = 3 → l ∉ XS → l = {1, 1, 1}) ∧
    (4 ≤ l.sum → l ∉ XS → l ∉ HardS → 2 ≤ l.card → GoodS l) := by
  have m1 := count_mul_le_sum l 1
  have m2 := count_mul_le_sum l 2
  have m3 := count_mul_le_sum l 3
  have m4 := count_mul_le_sum l 4
  have m5 := count_mul_le_sum l 5
  have m6 := count_mul_le_sum l 6
  have h := shapes_small (l.count 1) (by omega) (l.count 2) (by omega) (l.count 3) (by omega)
    (l.count 4) (by omega) (l.count 5) (by omega) (l.count 6) (by omega)
  rw [← eq_shapeOf l hb] at h
  exact ⟨h.1, fun a b c d => h.2 a hs b c d⟩

theorem mem_shape [DecidableEq α] {B : Multiset α} {c : ℕ} (hc : c ∈ shape B) :
    ∃ a ∈ B, B.count a = c := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
  exact ⟨a, Multiset.mem_dedup.mp ha, rfl⟩

theorem shape_bounds [DecidableEq α] (B : Multiset α) : ∀ c ∈ shape B, 1 ≤ c ∧ c ≤ B.card := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := mem_shape hc
  exact ⟨Multiset.one_le_count_iff_mem.mpr ha, Multiset.count_le_card a B⟩

theorem sum_decS {l : Multiset ℕ} {c : ℕ} (hc : c ∈ l) (h1 : 1 ≤ c) : (decS l c).sum + 1 = l.sum := by
  unfold decS
  have := Multiset.sum_cons c (l.erase c)
  rw [Multiset.cons_erase hc] at this
  split_ifs with h2
  · rw [Multiset.sum_add, Multiset.sum_singleton]; omega
  · rw [add_zero]; omega

theorem xs_sum : ∀ X ∈ XS, X.sum ≤ 5 := by
  intro X hX
  simp only [XS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Two colours with removal outside `X'` give two different colours of `B`. -/
theorem colours_of_good [DecidableEq α] {B : Multiset α} (h : GoodS (shape B)) :
    ∃ q1 ∈ B, ∃ q2 ∈ B, q1 ≠ q2 ∧ shape (B.erase q1) ∉ XS ∧ shape (B.erase q2) ∉ XS := by
  obtain ⟨c1, hc1F⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < ((shape B).filter (fun c => decS (shape B) c ∉ XS)).card by unfold GoodS at h; omega)
  obtain ⟨c2, hc2F⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (((shape B).filter (fun c => decS (shape B) c ∉ XS)).erase c1).card by
      rw [Multiset.card_erase_of_mem hc1F, Nat.pred_eq_sub_one]; unfold GoodS at h; omega)
  have hc1 := Multiset.mem_of_mem_filter hc1F
  have h1 := (Multiset.mem_filter.mp hc1F).2
  have h2 := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hc2F)).2
  have hc2 : c2 ∈ (shape B).erase c1 :=
    Multiset.mem_of_le (Multiset.erase_le_erase c1 (Multiset.filter_le _ _)) hc2F
  clear hc1F hc2F
  obtain ⟨q1, hq1, rfl⟩ := mem_shape hc1
  rw [shape_eq_cons hq1, Multiset.erase_cons_head] at hc2
  obtain ⟨q2, hq2, rfl⟩ := Multiset.mem_map.mp hc2
  have hq2' := (Multiset.nodup_dedup B).mem_erase_iff.mp hq2
  refine ⟨q1, hq1, q2, Multiset.mem_dedup.mp hq2'.2, fun e => hq2'.1 e.symm, ?_, ?_⟩
  · rw [shape_erase hq1]; exact h1
  · rw [shape_erase (Multiset.mem_dedup.mp hq2'.2)]; exact h2

theorem two_le_card_shape [DecidableEq α] {B : Multiset α} {q1 q2 : α} (hq1 : q1 ∈ B)
    (hq2 : q2 ∈ B) (hq : q1 ≠ q2) : 2 ≤ (shape B).card := by
  rw [shape_eq_cons hq1, Multiset.card_cons, Multiset.card_map]
  have : q2 ∈ B.dedup.erase q1 :=
    (Multiset.nodup_dedup B).mem_erase_iff.mpr ⟨fun e => hq e.symm, Multiset.mem_dedup.mpr hq2⟩
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨q2, this⟩
  omega

theorem shape_replicate' [DecidableEq α] (u : α) {n : ℕ} (hn : 1 ≤ n) :
    shape (Multiset.replicate n u) = {n} := by
  have hu : u ∈ Multiset.replicate n u := Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  rw [shape_eq_cons hu, Multiset.count_replicate_self]
  have hd : (Multiset.replicate n u).dedup.erase u = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    have h := (Multiset.nodup_dedup _).mem_erase_iff.mp ha
    exact h.1 (Multiset.eq_of_mem_replicate (Multiset.mem_dedup.mp h.2))
  rw [hd]
  rfl

/-- **Theorem C of ANS-261, reduced to its finite base.** Every `V_B` whose shape is not in
`X' = {(2,1), (3), (4), (3,1), (4,1)}` is not the lower interval of an element with two non-unit
blocks, provided this holds for the eight shapes of `HardS` (the base, ANS-261) and the
exceptional partners `{w², w^{n-1}}` of `V(u^n)` are excluded for `n ≥ 6`. The cases `|B| ≤ 3`,
the shapes `(1,1,1,1)`, `(2,2,1)`, `(2,1,1,1)`, `(1⁵)`, all shapes of size 6, and all `|B| ≥ 7`,
are reduced here. -/
theorem theoremC_reduction [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B)
    (hmono : ∀ n, 6 ≤ n → MonoExcluded β α n) :
    ∀ B : Multiset α, shape B ∉ XS → NoMulti β B := by
  suffices key : ∀ n, ∀ B : Multiset α, B.card = n → shape B ∉ XS → NoMulti β B from
    fun B hB => key _ B rfl hB
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hn hX
  by_cases h2 : n ≤ 2
  · exact noMulti_card_le_two (by omega)
  by_cases hH : shape B ∈ HardS
  · exact hHard B hH
  have hsum : (shape B).sum = n := by rw [card_eq_sum_shape, hn]
  by_cases hcol : ∃ q1 ∈ B, ∃ q2 ∈ B, q1 ≠ q2
  · obtain ⟨q1, hq1, q2, hq2, hq⟩ := hcol
    have hc2 := two_le_card_shape hq1 hq2 hq
    by_cases h3 : n = 3
    · -- shape `(1,1,1)`: three different colours
      have hb : ∀ c ∈ shape B, 1 ≤ c ∧ c ≤ 6 := fun c hc => by
        have := shape_bounds B c hc; omega
      have h111 := (shapes_small' _ hb (by omega)).1 (by omega) hX
      have hnd : B.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro a
        by_cases ha : a ∈ B
        · have : B.count a ∈ shape B := Multiset.mem_map.mpr ⟨a, Multiset.mem_dedup.mpr ha, rfl⟩
          rw [h111] at this
          simp at this
          omega
        · rw [Multiset.count_eq_zero.mpr ha]; omega
      obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp (show B.card = 3 by omega)
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
        Multiset.mem_singleton, not_or, Multiset.nodup_singleton] at hnd
      exact noMulti_three_colours hnd.1.1 hnd.1.2 hnd.2.1
    · have hgood : GoodS (shape B) := by
        by_cases h6 : n ≤ 6
        · have hb : ∀ c ∈ shape B, 1 ≤ c ∧ c ≤ 6 := fun c hc => by
            have := shape_bounds B c hc; omega
          exact (shapes_small' _ hb (by omega)).2 (by omega) hX hH hc2
        · have hall : ∀ c ∈ shape B, decS (shape B) c ∉ XS := fun c hc hm => by
            have := sum_decS hc (shape_bounds B c hc).1
            have := xs_sum _ hm
            omega
          unfold GoodS
          rw [Multiset.filter_eq_self.mpr hall]
          exact hc2
      obtain ⟨r1, hr1, r2, hr2, hr, hx1, hx2⟩ := colours_of_good hgood
      have e1 := card_erase_add_one' hr1
      have e2 := card_erase_add_one' hr2
      exact noMulti_two_colours hr1 hr2 hr (by omega)
        (ih _ (by omega) _ rfl hx1) (ih _ (by omega) _ rfl hx2)
  · -- one colour
    push Not at hcol
    obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < B.card by omega)
    have hBu : B = Multiset.replicate n u := by
      rw [← hn]; exact Multiset.eq_replicate_card.mpr (fun b hb => hcol b hb u hu)
    subst hBu
    rw [shape_replicate' u (by omega)] at hX hH
    have h7 : 6 ≤ n := by
      by_contra hlt
      interval_cases n <;> revert hX hH <;> decide
    refine noMulti_one_colour u (by omega) ?_ (hmono n h7)
    refine ih (n - 1) (by omega) _ (by simp) ?_
    rw [shape_replicate' u (by omega)]
    rcases (show n = 6 ∨ 7 ≤ n by omega) with h6 | h6
    · subst h6; decide
    intro hm
    have := xs_sum _ hm
    simp at this
    omega

/-- **Theorem C, `|B| ≥ 6`** (the form asked for), from the same base: for `|B| ≥ 6`, `V_B` is
never the lower interval of an element with two non-unit blocks. -/
theorem theoremC_card_ge_six [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B)
    (hmono : ∀ n, 6 ≤ n → MonoExcluded β α n) (B : Multiset α) (hB : 6 ≤ B.card) :
    NoMulti β B := by
  refine theoremC_reduction hHard hmono B (fun hm => ?_)
  have := xs_sum _ hm
  rw [card_eq_sum_shape] at this
  omega

end theoremC4

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section theoremC5

variable {α β : Type*}

theorem eq_replicate_of_le_replicate {u : α} {n : ℕ} {P : Multiset α}
    (h : P ≤ Multiset.replicate n u) : P = Multiset.replicate P.card u :=
  Multiset.eq_replicate.mpr ⟨rfl, fun b hb => Multiset.eq_of_mem_replicate (Multiset.mem_of_le h hb)⟩

/-- The coatoms of `V(u^n)`: `{u^k, u^{n-k}}` with `1 ≤ k ≤ n/2`. -/
theorem coatom_replicate [DecidableEq α] (u : α) {n : ℕ} (h0 : Multiset.replicate n u ≠ 0)
    (z : MultisetPartition (Multiset.replicate n u)) (hz : z ⋖ oneBlock _ h0) :
    ∃ k, 1 ≤ k ∧ 2 * k ≤ n ∧
      z.blocks = Multiset.replicate k u ::ₘ Multiset.replicate (n - k) u ::ₘ 0 := by
  obtain ⟨P, Q, R, hP, hQ, hzb, hw⟩ := (covBy_iff_split z _).mp hz
  have hw' : (Multiset.replicate n u ::ₘ 0) = (P + Q) ::ₘ R := hw
  have hR : R = 0 := by
    have := congrArg Multiset.card hw'
    rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.mp (by omega)
  rw [hR] at hw' hzb
  have hPQ : P + Q = Multiset.replicate n u := (Multiset.singleton_inj.mp hw').symm
  have hcard : P.card + Q.card = n := by
    rw [← Multiset.card_add, hPQ, Multiset.card_replicate]
  have eP := eq_replicate_of_le_replicate (hPQ ▸ Multiset.le_add_right P Q)
  have eQ := eq_replicate_of_le_replicate (hPQ ▸ Multiset.le_add_left Q P)
  have p1 : 1 ≤ P.card := Multiset.card_pos.mpr hP
  have q1 : 1 ≤ Q.card := Multiset.card_pos.mpr hQ
  by_cases hle : P.card ≤ Q.card
  · refine ⟨P.card, p1, by omega, ?_⟩
    rw [hzb, ← eP, show n - P.card = Q.card by omega, ← eQ]
  · refine ⟨Q.card, q1, by omega, ?_⟩
    rw [hzb, Multiset.cons_swap, ← eQ, show n - Q.card = P.card by omega, ← eP]

theorem iso_top {s : Multiset β} {x : MultisetPartition s} {B : Multiset α} (hB : B ≠ 0)
    (Φ : Set.Iic x ≃o MultisetPartition B) :
    Φ ⟨x, Set.mem_Iic.mpr le_rfl⟩ = oneBlock B hB := by
  apply le_antisymm (oneBlock_isTop hB _)
  have h1 : Φ.symm (oneBlock B hB) ≤ ⟨x, Set.mem_Iic.mpr le_rfl⟩ := (Φ.symm (oneBlock B hB)).2
  have := Φ.monotone h1
  rwa [Φ.apply_symm_apply] at this

/-- **The exceptional partner for odd `n`** (coatom count): `↓{w², w^{n-1}}` has
`1 + (n-1)/2` coatoms, `V(u^n)` has `(n-1)/2`. -/
theorem monoExcluded_odd [DecidableEq α] [DecidableEq β] {n : ℕ} (hn : 7 ≤ n) (hodd : n % 2 = 1) :
    MonoExcluded β α n := by
  intro u s x g hnx Φ
  have hm' : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  obtain ⟨m, rfl⟩ := hm'
  set G := Multiset.replicate (2 * m) g with hG
  have hn1 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hn1] at hnx
  set R := singletons (s - (nonunit x.blocks).sum) with hRdef
  have hxb : x.blocks = {g, g} ::ₘ G ::ₘ R := by
    rw [nonunit_add_units x, ← hRdef, hnx, Multiset.insert_eq_cons, Multiset.cons_add,
      Multiset.singleton_add]
  have hR1 : ∀ E ∈ R, E.card = 1 := by
    intro E hE
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hE
    simp
  have hR0 : ∀ E ∈ R, E ≠ 0 := fun E hE h0 => by
    have := hR1 E hE; rw [h0] at this; simp at this
  have hsum : ({g, g} + (G + R.sum)) = s := by
    have := x.sum_blocks
    rw [hxb, Multiset.sum_cons, Multiset.sum_cons] at this
    exact this
  have hgg : ({g, g} : Multiset β) = {g} + {g} := by simp [Multiset.singleton_add]
  -- the coatom `w₀`: split `w²`
  let w0 : MultisetPartition s :=
    ⟨{g} ::ₘ {g} ::ₘ G ::ₘ R, by
      rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← hsum, hgg, add_assoc], by
      intro E hE
      simp only [Multiset.mem_cons] at hE
      rcases hE with h | h | h | hE
      · rw [h]; exact Multiset.singleton_ne_zero g
      · rw [h]; exact Multiset.singleton_ne_zero g
      · rw [h, hG]; exact Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega)
      · exact hR0 E hE⟩
  -- the coatoms `w_a`: split `w^{n-1}` into `w^{a+1}, w^{2m-1-a}`
  have hsplit : ∀ a, Multiset.replicate (min a (2 * m - 2) + 1) g +
      Multiset.replicate (2 * m - 1 - min a (2 * m - 2)) g = G := by
    intro a
    rw [← Multiset.replicate_add, hG]
    congr 1
    omega
  let wa : ℕ → MultisetPartition s := fun a =>
    ⟨{g, g} ::ₘ Multiset.replicate (min a (2 * m - 2) + 1) g ::ₘ
        Multiset.replicate (2 * m - 1 - min a (2 * m - 2)) g ::ₘ R, by
      rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← hsum, ← hsplit a, add_assoc],
      by
      intro E hE
      simp only [Multiset.mem_cons] at hE
      rcases hE with h | h | h | hE
      · rw [h]; simp
      · rw [h]; exact Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega)
      · rw [h]; exact Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega)
      · exact hR0 E hE⟩
  have hw0 : w0 ⋖ x := by
    rw [covBy_iff_split]
    exact ⟨{g}, {g}, G ::ₘ R, Multiset.singleton_ne_zero g, Multiset.singleton_ne_zero g, rfl,
      by rw [hxb, hgg]⟩
  have hwa : ∀ a, wa a ⋖ x := by
    intro a
    rw [covBy_iff_split]
    refine ⟨Multiset.replicate (min a (2 * m - 2) + 1) g,
      Multiset.replicate (2 * m - 1 - min a (2 * m - 2)) g, {g, g} ::ₘ R,
      Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega),
      Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega), ?_, ?_⟩
    · show {g, g} ::ₘ _ ::ₘ _ ::ₘ R = _
      rw [Multiset.cons_swap ({g, g} : Multiset β), Multiset.cons_swap ({g, g} : Multiset β)]
    · rw [hxb, hsplit a, Multiset.cons_swap]
  let F : ℕ → Set.Iic x := fun a =>
    if a = 0 then ⟨w0, hw0.le⟩ else ⟨wa (a - 1), (hwa (a - 1)).le⟩
  have hF : ∀ a, F a ⋖ ⟨x, Set.mem_Iic.mpr le_rfl⟩ := by
    intro a
    rw [iic_covBy_iff]
    by_cases ha : a = 0
    · simp only [F, if_pos ha]; exact hw0
    · simp only [F, if_neg ha]; exact hwa (a - 1)
  -- the largest block of `F a` has `2m - a` elements
  have hmax : ∀ a ≤ m, (2 * m - a) ∈ (F a).1.blocks.map Multiset.card ∧
      ∀ E ∈ (F a).1.blocks, E.card ≤ 2 * m - a := by
    intro a ham
    by_cases ha : a = 0
    · subst ha
      simp only [F, if_pos, w0]
      refine ⟨Multiset.mem_map.mpr ⟨G, by simp, by rw [hG]; simp⟩, ?_⟩
      intro E hE
      simp only [Multiset.mem_cons] at hE
      rcases hE with rfl | rfl | rfl | hE
      · simp; omega
      · simp; omega
      · rw [hG]; simp
      · rw [hR1 E hE]; omega
    · simp only [F, if_neg ha, wa]
      have hmin : min (a - 1) (2 * m - 2) = a - 1 := by omega
      rw [hmin]
      refine ⟨Multiset.mem_map.mpr ⟨Multiset.replicate (2 * m - 1 - (a - 1)) g, by simp,
        by simp; omega⟩, ?_⟩
      intro E hE
      simp only [Multiset.mem_cons] at hE
      rcases hE with rfl | rfl | rfl | hE
      · simp; omega
      · simp; omega
      · simp; omega
      · rw [hR1 E hE]; omega
  have hFinj : ∀ a ≤ m, ∀ b ≤ m, F a = F b → a = b := by
    intro a ha b hb e
    have h1 := (hmax a ha).1
    have h2 := (hmax b hb).1
    rw [e] at h1
    obtain ⟨E1, hE1, c1⟩ := Multiset.mem_map.mp h1
    obtain ⟨E2, hE2, c2⟩ := Multiset.mem_map.mp h2
    rw [← e] at hE2
    have := (hmax b hb).2 E1 hE1
    have := (hmax a ha).2 E2 hE2
    omega
  have hB0 : Multiset.replicate (2 * m + 1) u ≠ 0 := by simp
  have hex : ∀ a, ∃ k, 1 ≤ k ∧ 2 * k ≤ 2 * m + 1 ∧
      (Φ (F a)).blocks = Multiset.replicate k u ::ₘ Multiset.replicate (2 * m + 1 - k) u ::ₘ 0 := by
    intro a
    apply coatom_replicate u hB0
    have := (apply_covBy_apply_iff Φ).mpr (hF a)
    rwa [iso_top hB0] at this
  choose κ hκ1 hκ2 hκ using hex
  have hinj : Set.InjOn κ (Finset.range (m + 1) : Set ℕ) := by
    intro a ha b hb e
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    apply hFinj a (by omega) b (by omega)
    apply Φ.injective
    apply MultisetPartition.ext
    rw [hκ a, hκ b, e]
  have hcard := Finset.card_le_card_of_injOn κ (t := Finset.Icc 1 m) (by
    intro a _
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have := hκ1 a; have := hκ2 a
    omega) hinj
  simp at hcard

/-- **Theorem C, reduced to its finite base and the even exceptional partners.** -/
theorem theoremC_reduction_even [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B)
    (hmono : ∀ n, 6 ≤ n → n % 2 = 0 → MonoExcluded β α n) :
    ∀ B : Multiset α, shape B ∉ XS → NoMulti β B := by
  refine theoremC_reduction hHard (fun n hn => ?_)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact hmono n (by omega) h
  · exact monoExcluded_odd (by omega) h

end theoremC5

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

section theoremC6

variable {α β : Type*}

theorem pair_cancel {a b a' b' : ℕ} {X : Multiset ℕ} (h : a ::ₘ b ::ₘ X = a' ::ₘ b' ::ₘ X) :
    (a ::ₘ b ::ₘ 0 : Multiset ℕ) = a' ::ₘ b' ::ₘ 0 := by
  have h' : (a ::ₘ b ::ₘ 0) + X = (a' ::ₘ b' ::ₘ 0) + X := by
    rw [Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.cons_add, Multiset.cons_add,
      zero_add]
    exact h
  exact add_right_cancel h'

theorem eq_of_pair_eq {a b a' b' : ℕ} (h : (a ::ₘ b ::ₘ 0 : Multiset ℕ) = a' ::ₘ b' ::ₘ 0)
    (hab : a ≤ b) (hab' : a' ≤ b') : a = a' := by
  have h1 : a ∈ (a' ::ₘ b' ::ₘ 0 : Multiset ℕ) := by rw [← h]; simp
  have h2 : a' ∈ (a ::ₘ b ::ₘ 0 : Multiset ℕ) := by rw [h]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
  omega

/-- Splitting the block `w^q` of `w` into `w^{c+1}, w^{q-c-1}` gives lower covers of `w`. -/
theorem split_family [DecidableEq β] {s : Multiset β} (g : β) (w : MultisetPartition s) (q : ℕ)
    (T : Multiset (Multiset β)) (hw : w.blocks = Multiset.replicate q g ::ₘ T) (hq : 2 ≤ q) :
    ∃ f : ℕ → MultisetPartition s, ∀ c, 2 * (c + 1) ≤ q → f c ⋖ w ∧
      (f c).blocks.map Multiset.card = (c + 1) ::ₘ (q - (c + 1)) ::ₘ T.map Multiset.card := by
  have hsum : (Multiset.replicate q g + T.sum) = s := by
    have := w.sum_blocks; rw [hw, Multiset.sum_cons] at this; exact this
  have hT : ∀ E ∈ T, E ≠ 0 := fun E hE =>
    w.blocks_ne_zero E (by rw [hw]; exact Multiset.mem_cons_of_mem hE)
  have hsplit : ∀ c, Multiset.replicate (min (c + 1) (q - 1)) g +
      Multiset.replicate (q - min (c + 1) (q - 1)) g = Multiset.replicate q g := by
    intro c; rw [← Multiset.replicate_add]; congr 1; omega
  let f : ℕ → MultisetPartition s := fun c =>
    ⟨Multiset.replicate (min (c + 1) (q - 1)) g ::ₘ
      Multiset.replicate (q - min (c + 1) (q - 1)) g ::ₘ T, by
      rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, hsplit c, hsum], by
      intro E hE
      simp only [Multiset.mem_cons] at hE
      rcases hE with h | h | hE
      · rw [h]; exact Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega)
      · rw [h]; exact Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega)
      · exact hT E hE⟩
  refine ⟨f, fun c hc => ⟨?_, ?_⟩⟩
  · rw [covBy_iff_split]
    exact ⟨_, _, T, Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega),
      Multiset.card_pos.mp (by rw [Multiset.card_replicate]; omega), rfl, by rw [hw, hsplit c]⟩
  · show (Multiset.replicate (min (c + 1) (q - 1)) g ::ₘ
      Multiset.replicate (q - min (c + 1) (q - 1)) g ::ₘ T).map Multiset.card = _
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.card_replicate, Multiset.card_replicate,
      show min (c + 1) (q - 1) = c + 1 by omega]

/-- Splitting the block `w²` of `w`. -/
theorem split_two [DecidableEq β] {s : Multiset β} (g : β) (w : MultisetPartition s) (q : ℕ)
    (T : Multiset (Multiset β))
    (hw : w.blocks = Multiset.replicate q g ::ₘ ({g, g} : Multiset β) ::ₘ T) :
    ∃ z : MultisetPartition s, z ⋖ w ∧
      z.blocks.map Multiset.card = q ::ₘ 1 ::ₘ 1 ::ₘ T.map Multiset.card := by
  have hsum : (Multiset.replicate q g + ({g, g} + T.sum)) = s := by
    have := w.sum_blocks; rw [hw, Multiset.sum_cons, Multiset.sum_cons] at this; exact this
  have hne : ∀ E ∈ w.blocks, E ≠ 0 := w.blocks_ne_zero
  rw [hw] at hne
  have hgg : ({g, g} : Multiset β) = {g} + {g} := by simp [Multiset.singleton_add]
  let z : MultisetPartition s :=
    ⟨{g} ::ₘ {g} ::ₘ Multiset.replicate q g ::ₘ T, by
      rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← hsum, hgg]
      abel, by
      intro E hE
      simp only [Multiset.mem_cons] at hE
      rcases hE with h | h | h | hE
      · rw [h]; exact Multiset.singleton_ne_zero g
      · rw [h]; exact Multiset.singleton_ne_zero g
      · rw [h]; exact hne _ (Multiset.mem_cons_self _ _)
      · exact hne E (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hE))⟩
  refine ⟨z, ?_, ?_⟩
  · rw [covBy_iff_split]
    exact ⟨{g}, {g}, Multiset.replicate q g ::ₘ T, Multiset.singleton_ne_zero g,
      Multiset.singleton_ne_zero g, rfl, by rw [hw, hgg, Multiset.cons_swap]⟩
  · show ({g} ::ₘ {g} ::ₘ Multiset.replicate q g ::ₘ T).map Multiset.card = _
    simp only [Multiset.map_cons, Multiset.card_replicate, Multiset.card_singleton]
    rw [Multiset.cons_swap 1 q, Multiset.cons_swap 1 q]

/-- Pigeonhole for lower covers: an order isomorphism cannot send an element with `N` distinct
lower covers to one whose lower covers are indexed by `1, …, M` with `M < N`. -/
theorem pigeon_covers {P Q : Type*} [PartialOrder P] [PartialOrder Q] (Φ : P ≃o Q) (t : P)
    (N M : ℕ) (f : ℕ → P) (hf : ∀ c < N, f c ⋖ t)
    (hinj : ∀ c < N, ∀ d < N, f c = f d → c = d) (Rel : Q → ℕ → Prop)
    (hR : ∀ z, z ⋖ Φ t → ∃ j, 1 ≤ j ∧ j ≤ M ∧ Rel z j)
    (huniq : ∀ z z' j, Rel z j → Rel z' j → z = z') : N ≤ M := by
  have hex : ∀ c, ∃ j, c < N → 1 ≤ j ∧ j ≤ M ∧ Rel (Φ (f c)) j := by
    intro c
    by_cases hc : c < N
    · obtain ⟨j, h1, h2, h3⟩ := hR _ ((apply_covBy_apply_iff Φ).mpr (hf c hc))
      exact ⟨j, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose κ hκ using hex
  have hinj' : Set.InjOn κ (Finset.range N : Set ℕ) := by
    intro a ha b hb e
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    apply hinj a ha b hb
    apply Φ.injective
    exact huniq _ _ (κ a) (hκ a ha).2.2 (e ▸ (hκ b hb).2.2)
  have := Finset.card_le_card_of_injOn κ (t := Finset.Icc 1 M) (by
    intro a ha
    simp only [Finset.coe_range, Set.mem_Iio] at ha
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨(hκ a ha).1, (hκ a ha).2.1⟩) hinj'
  simpa using this

/-- The lower covers of `{u^m, u^m}` in `V(u^{2m})`. -/
theorem covers_sym [DecidableEq α] (u : α) (m : ℕ) (z c : MultisetPartition (Multiset.replicate (2 * m) u))
    (hc : c.blocks = Multiset.replicate m u ::ₘ Multiset.replicate m u ::ₘ 0) (hz : z ⋖ c) :
    ∃ j, 1 ≤ j ∧ j ≤ m / 2 ∧ z.blocks = Multiset.replicate j u ::ₘ
      Multiset.replicate (m - j) u ::ₘ Multiset.replicate m u ::ₘ 0 := by
  obtain ⟨P, Q, R, hP, hQ, hzb, hcb⟩ := (covBy_iff_split z c).mp hz
  rw [hc] at hcb
  have hmem : P + Q ∈ (Multiset.replicate m u ::ₘ Multiset.replicate m u ::ₘ 0) := by
    rw [hcb]; exact Multiset.mem_cons_self _ _
  have hPQ : P + Q = Multiset.replicate m u := by
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self] at hmem
    exact hmem
  rw [hPQ] at hcb
  have hR : R = Multiset.replicate m u ::ₘ 0 := (Multiset.cons_inj_right _).mp hcb.symm
  have hcard : P.card + Q.card = m := by
    rw [← Multiset.card_add, hPQ, Multiset.card_replicate]
  have eP := eq_replicate_of_le_replicate (hPQ ▸ Multiset.le_add_right P Q)
  have eQ := eq_replicate_of_le_replicate (hPQ ▸ Multiset.le_add_left Q P)
  have p1 : 1 ≤ P.card := Multiset.card_pos.mpr hP
  have q1 : 1 ≤ Q.card := Multiset.card_pos.mpr hQ
  rw [hzb, hR]
  by_cases hle : P.card ≤ Q.card
  · refine ⟨P.card, p1, by omega, ?_⟩
    rw [← eP, show m - P.card = Q.card by omega, ← eQ]
  · refine ⟨Q.card, q1, by omega, ?_⟩
    rw [Multiset.cons_swap, ← eQ, show m - Q.card = P.card by omega, ← eP]

/-- **The exceptional partner for even `n`**: in `V(u^{2m})` the coatom `{u^m, u^m}` has `⌊m/2⌋`
lower covers, while every coatom of `↓{w², w^{2m-1}}` has at least `⌊m/2⌋ + 1`. -/
theorem monoExcluded_even [DecidableEq α] [DecidableEq β] {n : ℕ} (hn : 6 ≤ n) (heven : n % 2 = 0) :
    MonoExcluded β α n := by
  classical
  intro u s x g hnx Φ
  have hm' : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  obtain ⟨m, rfl⟩ := hm'
  set G := Multiset.replicate (2 * m - 1) g with hG
  set R := singletons (s - (nonunit x.blocks).sum) with hRdef
  have hxb : x.blocks = {g, g} ::ₘ G ::ₘ R := by
    rw [nonunit_add_units x, ← hRdef, hnx, Multiset.insert_eq_cons, Multiset.cons_add,
      Multiset.singleton_add]
  have hR1 : ∀ E ∈ R, E.card = 1 := by
    intro E hE
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hE
    simp
  -- the coatom `{u^m, u^m}` of `V(u^{2m})`
  set M := Multiset.replicate m u with hM
  have hMM : M + M = Multiset.replicate (2 * m) u := by
    rw [hM, ← Multiset.replicate_add, two_mul]
  have hM0 : M ≠ 0 := Multiset.card_pos.mp (by rw [hM, Multiset.card_replicate]; omega)
  let cm : MultisetPartition (Multiset.replicate (2 * m) u) :=
    ⟨M ::ₘ M ::ₘ 0, by simp [hMM], by
      intro E hE
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self] at hE
      rw [hE]; exact hM0⟩
  have hB0 : Multiset.replicate (2 * m) u ≠ 0 := by rw [← hMM]; simp [hM0]
  have hcm : cm ⋖ oneBlock _ hB0 := by
    rw [covBy_iff_split]
    exact ⟨M, M, 0, hM0, hM0, rfl, by
      show (Multiset.replicate (2 * m) u ::ₘ 0) = (M + M) ::ₘ 0
      rw [hMM]⟩
  -- its preimage `w` is a coatom of `↓x`
  set w := Φ.symm cm with hwdef
  have hwx : w.1 ⋖ x := by
    have h1 := (apply_covBy_apply_iff Φ.symm).mpr hcm
    have htop : Φ.symm (oneBlock _ hB0) = ⟨x, Set.mem_Iic.mpr le_rfl⟩ := by
      rw [← iso_top hB0 Φ, Φ.symm_apply_apply]
    rw [htop] at h1
    exact (iic_covBy_iff _ _).mp h1
  -- `w` has at least `m/2 + 1` lower covers
  have hfam : ∃ f : ℕ → MultisetPartition s, (∀ c < m / 2 + 1, f c ⋖ w.1) ∧
      (∀ c < m / 2 + 1, ∀ d < m / 2 + 1, f c = f d → c = d) := by
    obtain ⟨P, Q, R', hP, hQ, hwb, hxb'⟩ := (covBy_iff_split w.1 x).mp hwx
    have hPQmem : P + Q ∈ x.blocks := by rw [hxb']; exact Multiset.mem_cons_self _ _
    have hPQ2 : 2 ≤ (P + Q).card := by
      rw [Multiset.card_add]
      have := Multiset.card_pos.mpr hP; have := Multiset.card_pos.mpr hQ; omega
    rw [hxb] at hPQmem
    simp only [Multiset.mem_cons] at hPQmem
    rcases hPQmem with h | h | h
    · -- `w` splits `w²`
      rw [h, hxb] at hxb'
      have hR' : R' = G ::ₘ R := ((Multiset.cons_inj_right _).mp hxb').symm
      have hw2 : w.1.blocks = Multiset.replicate (2 * m - 1) g ::ₘ (P ::ₘ Q ::ₘ R) := by
        rw [hwb, hR', Multiset.cons_swap Q, Multiset.cons_swap P]
      obtain ⟨f, hf⟩ := split_family g w.1 (2 * m - 1) _ hw2 (by omega)
      refine ⟨f, fun c hc => (hf c (by omega)).1, fun c hc d hd e => ?_⟩
      have h1 := (hf c (by omega)).2
      have h2 := (hf d (by omega)).2
      rw [e, h2] at h1
      have := eq_of_pair_eq (pair_cancel h1) (by omega) (by omega)
      omega
    · -- `w` splits `w^{2m-1}`
      rw [h, hxb, Multiset.cons_swap] at hxb'
      have hR' : R' = {g, g} ::ₘ R := ((Multiset.cons_inj_right _).mp hxb').symm
      have hGle : ∀ A, A ≤ G → A = Multiset.replicate A.card g := fun A hA =>
        eq_replicate_of_le_replicate (hG ▸ hA)
      have eP := hGle P (h ▸ Multiset.le_add_right P Q)
      have eQ := hGle Q (h ▸ Multiset.le_add_left Q P)
      have hcard : P.card + Q.card = 2 * m - 1 := by
        rw [← Multiset.card_add, h, hG, Multiset.card_replicate]
      obtain ⟨q, T', hw2, hq⟩ : ∃ q T', w.1.blocks = Multiset.replicate q g ::ₘ
          ({g, g} : Multiset β) ::ₘ T' ∧ m ≤ q := by
        by_cases hle : P.card ≤ Q.card
        · refine ⟨Q.card, P ::ₘ R, ?_, by omega⟩
          rw [hwb, hR', ← eQ, Multiset.cons_swap P Q, Multiset.cons_swap P]
        · refine ⟨P.card, Q ::ₘ R, ?_, by omega⟩
          rw [hwb, hR', ← eP, Multiset.cons_swap Q]
      obtain ⟨f, hf⟩ := split_family g w.1 q _ hw2 (by omega)
      obtain ⟨z, hz, hzc⟩ := split_two g w.1 q T' hw2
      have hcnt : ∀ d, 2 * (d + 1) ≤ q → z ≠ f d := by
        intro d hd e
        have h1 := hzc
        rw [e, (hf d hd).2] at h1
        have := congrArg (Multiset.count 2) h1
        simp only [Multiset.map_cons, Multiset.insert_eq_cons, Multiset.card_cons,
          Multiset.card_singleton, Multiset.count_cons] at this
        split_ifs at this <;> omega
      refine ⟨fun c => if c = m / 2 then z else f c, fun c hc => ?_, fun c hc d hd e => ?_⟩
      · by_cases hcm : c = m / 2
        · simp only [if_pos hcm]; exact hz
        · simp only [if_neg hcm]; exact (hf c (by omega)).1
      · by_cases hc' : c = m / 2
        · by_cases hd' : d = m / 2
          · omega
          · simp only [if_pos hc', if_neg hd'] at e
            exact absurd e (hcnt d (by omega))
        · by_cases hd' : d = m / 2
          · simp only [if_neg hc', if_pos hd'] at e
            exact absurd e.symm (hcnt c (by omega))
          · simp only [if_neg hc', if_neg hd'] at e
            have h1 := (hf c (by omega)).2
            have h2 := (hf d (by omega)).2
            rw [e, h2] at h1
            have := eq_of_pair_eq (pair_cancel h1) (by omega) (by omega)
            omega
    · have := hR1 _ h; omega
  obtain ⟨f, hf, hinj⟩ := hfam
  let f' : ℕ → Set.Iic x := fun c =>
    if h : f c ≤ x then ⟨f c, h⟩ else ⟨x, Set.mem_Iic.mpr le_rfl⟩
  have hf' : ∀ c (hc : c < m / 2 + 1), f' c = ⟨f c, (hf c hc).le.trans w.2⟩ := by
    intro c hc
    simp only [f', dif_pos ((hf c hc).le.trans w.2)]
  have := pigeon_covers Φ w (m / 2 + 1) (m / 2) f'
    (fun c hc => by rw [hf' c hc, iic_covBy_iff]; exact hf c hc)
    (fun c hc d hd e => by
      rw [hf' c hc, hf' d hd] at e
      exact hinj c hc d hd (congrArg Subtype.val e))
    (fun z j => z.blocks = Multiset.replicate j u ::ₘ Multiset.replicate (m - j) u ::ₘ M ::ₘ 0)
    (fun z hz => by
      rw [hwdef, Φ.apply_symm_apply] at hz
      exact covers_sym u m z cm rfl hz)
    (fun z z' j h1 h2 => MultisetPartition.ext (h1.trans h2.symm))
  omega

/-- **Theorem C, reduced to its finite base** (no hypothesis on the exceptional partners): every
`V_B` whose shape is not in `X'` is not the lower interval of an element with two non-unit blocks,
provided this holds for the eight shapes of `HardS` (`|B| ≤ 6`). -/
theorem theoremC_of_base [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B) :
    ∀ B : Multiset α, shape B ∉ XS → NoMulti β B :=
  theoremC_reduction_even hHard (fun _ hn he => monoExcluded_even hn he)

/-- **Theorem C for `|B| ≥ 6`**, from the base `HardS` alone. -/
theorem theoremC_card_ge_six_of_base [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B) (B : Multiset α)
    (hB : 6 ≤ B.card) : NoMulti β B :=
  theoremC_card_ge_six hHard (fun n hn => by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact monoExcluded_even hn h
    · exact monoExcluded_odd (by omega) h) B hB

end theoremC6

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

#print axioms shape_eq_of_iso
#print axioms coatom_image
#print axioms noMulti_two_colours
#print axioms noMulti_one_colour
#print axioms noMulti_of_ge_six
#print axioms noMulti_card_le_two
#print axioms noMulti_three_colours
#print axioms shapes_small
#print axioms theoremC_reduction
#print axioms theoremC_card_ge_six
#print axioms monoExcluded_odd
#print axioms monoExcluded_even
#print axioms theoremC_reduction_even
#print axioms theoremC_of_base
#print axioms theoremC_card_ge_six_of_base

end OMA.S_oeis_a369713
