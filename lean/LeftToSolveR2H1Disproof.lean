import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-!
# `oeis-a369713.R2.H1` is false (Lean disproof)

Left to Solve (github.com/lefttosolve2/open-math-agents), problem `oeis-a369713`, reduction `R2`,
hypothesis `H1` (sign alternation of the Möbius values of the factorization poset).

**Counterexample.** `n = 2^24 = 16777216`, `x = {2,2,2,2,2,2,8,8,8,8,8,8}` (12 factors). The Möbius value
from `x` up to the top `{n}` is `μ(x, {n}) = 2`, so `(-1)^(|x|+1) μ = -2 < 0`. The upper interval `[x, {n}]`
has 643 elements. (Smallest known counterexample `n = 93312`, found earlier; this one was chosen because
its upper interval is the smallest found in a search, see `search.py` / `search2.py`.)

**Method.** A certificate lists the 643 elements of `[x, {n}]` (as sorted lists, with base-`(n+1)` codes),
for each element the set of its single pair-merges and its strict upper set (as bitmasks), and its Möbius
value. `decide +kernel` (no `native_decide`, no new axioms) checks, entry by entry: the pair-merges are
exactly the entries selected by the merge mask; the upper-set mask is the union over merges of
`{j} ∪ U_j`; the value satisfies `v_i = -Σ_{j ∈ U_i} v_j` (and `v = 1` at the top); each entry is a
factorization of `n`; codes strictly increase. The soundness proof shows, by strong induction, that the
upper set of each entry is the one encoded (using: a strict refinement passes through a pair-merge) and
that every `mu` with `FollowsMoebius n mu` takes the certified value there.

**Sources and licence.** The definitions `factorizations`, `Refines`, `FollowsMoebius` are copied verbatim
from `statements/oeis-a369713.lean`, and `H1` verbatim from `reductions/oeis-a369713.R2.lean`
(lefttosolve2/open-math-agents, upstream/main 4238c2c90f1, Apache-2.0). The general lemmas on refinement,
`moebius`, `pairMerges`, `pair_merge_properties` and `strict_refines_pair` are copied from
`lean/A369713.lean` of jacksundaynature/a369713-factorization-moebius (Apache-2.0). This file is released
under the Apache License 2.0. Written by Claude (Anthropic), AI-produced; no human has read it.

**Check.** Lean `v4.33.1`, Mathlib `v4.33.1`; `lake env lean` exits 0 in about 26 s with peak RSS about
3.4 GB; `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace OMA.S_oeis_a369713

def factorizations (n : ℕ) : Finset (Multiset ℕ) :=
  (((Finset.range (n + 1)).biUnion fun k =>
    ((Finset.Icc 2 n).sym k).image Sym.toMultiset).filter fun f => f.prod = n)

def Refines (x y : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.sum = x ∧ blocks.map Multiset.prod = y

open Classical in
def FollowsMoebius (n : ℕ) (mu : Multiset ℕ → ℤ) : Prop :=
  let top : Multiset ℕ := if n = 1 then 0 else {n}
  mu top = 1 ∧ ∀ x ∈ factorizations n, x ≠ top →
    mu x = -∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), mu y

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

def top (n : ℕ) : Multiset ℕ := if n = 1 then 0 else {n}

theorem factorization_prod {n : ℕ} {x : Multiset ℕ}
    (hx : x ∈ factorizations n) : x.prod = n := (Finset.mem_filter.mp hx).2

theorem mem_factorizations_of {n : ℕ} {x : Multiset ℕ}
    (hc : x.card ≤ n) (hf : ∀ a ∈ x, 2 ≤ a ∧ a ≤ n) (hp : x.prod = n) :
    x ∈ factorizations n := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨x.card, Finset.mem_range.mpr (by omega), ?_⟩, hp⟩
  apply Finset.mem_image.mpr
  exact ⟨Sym.mk x rfl, Finset.mem_sym_iff.mpr (fun a ha => Finset.mem_Icc.mpr (hf a ha)), rfl⟩

open Classical in
noncomputable def moebius (n : ℕ) (x : Multiset ℕ) : ℤ :=
  if x = top n then 1 else
    -∑ y : {y // y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y)}, moebius n y.val
termination_by x.card
decreasing_by
  exact refines_card_lt (Finset.mem_filter.mp y.property).1
    (Finset.mem_filter.mp y.property).2.1 (Finset.mem_filter.mp y.property).2.2

theorem moebius_follows (n : ℕ) : FollowsMoebius n (moebius n) := by
  classical
  constructor
  · change moebius n (top n) = 1
    rw [moebius]
    simp
  · intro x hx hne
    change x ≠ top n at hne
    rw [moebius]
    rw [if_neg hne]
    congr 1
    exact Finset.sum_coe_sort _ _

private theorem good_prod_pos {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) : 0 < x.prod :=
  Multiset.prod_pos (fun t ht => lt_of_lt_of_le (by omega : 0 < 2) (hx t ht))

private theorem good_prod_one {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t)
    (hp : x.prod = 1) : x = 0 := by
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro t ht
  have hd : t ∣ 1 := by simpa [hp] using Multiset.dvd_prod ht
  have ht1 := Nat.dvd_one.mp hd
  have ht2 := hx t ht
  omega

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

end OMA.S_oeis_a369713

namespace OMA.R_oeis_a369713_R2

open OMA.S_oeis_a369713

/-- Sign alternation: for every n > 1 and every factorization x of n with k factors, the
Möbius value from x up to the top element {n} has sign (-1)^(k-1) (or is 0). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ∀ mu : Multiset ℕ → ℤ, FollowsMoebius n mu →
  ∀ x ∈ factorizations n, 0 ≤ (-1) ^ (x.card + 1) * mu x

end OMA.R_oeis_a369713_R2

namespace R2H1Disproof

/-- Insert into a weakly increasing list. -/
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: t => if a ≤ b then a :: b :: t else b :: ins a t

/-- All lists obtained by replacing two entries `a, b` by their product. -/
def pm (l : List Nat) : List (List Nat) :=
  l.dedup.flatMap fun a => ((l.erase a).dedup).map fun b => ins (a * b) ((l.erase a).erase b)

/-- Base-`B` code of a list (first entry least significant). -/
def code (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => a + B * code B t

/-- Weakly increasing. -/
def sortedB : List Nat → Bool
  | a :: b :: t => a ≤ b && sortedB (b :: t)
  | _ => true

structure Entry where
  l : List Nat
  c : Nat
  mb : Nat
  u : Nat
  v : Int

noncomputable section

/-- Bit `k` of `B`, with kernel-accelerated operations. -/
def bit (B k : Nat) : Bool := Nat.beq ((B >>> k) % 2) 1

/-- Membership of a number in a list. -/
def memN (x : Nat) (l : List Nat) : Bool :=
  List.rec false (fun a _ ih => cond (Nat.beq a x) true ih) l

/-- Every element of `l` lies in `m`. -/
def subN (l m : List Nat) : Bool :=
  List.rec true (fun a _ ih => cond (memN a m) ih false) l

/-- One walk over the reversed prefix (head has index `k`, indices decrease by one): the codes
selected by `mb`, `⋁` over them of `2^j ||| u_j`, and the sum of the values selected by `u`. -/
def walk (mb u : Nat) (rp : List Entry) : Nat → List Nat × Nat × Int :=
  List.rec (fun _ => ([], 0, 0))
    (fun p _ ih k =>
      let r := ih (k - 1)
      (cond (bit mb k) (p.c :: r.1) r.1,
       (cond (bit mb k) (2 ^ k ||| p.u) 0) ||| r.2.1,
       cond (bit u k) p.v 0 + r.2.2)) rp

def checkEntry (n : Nat) (rp : List Entry) (e : Entry) : Bool :=
  let r := walk e.mb e.u rp (rp.length - 1)
  let P := (pm e.l).map (code (n + 1))
  subN P r.1 && subN r.1 P &&
  Nat.blt e.mb (2 ^ rp.length) &&
  Nat.beq e.u r.2.1 &&
  decide (e.v = (if e.l.length = 1 then 1 else -r.2.2)) &&
  Nat.beq e.l.prod n && e.l.all (fun a => Nat.ble 2 a) && sortedB e.l &&
  Nat.beq e.c (code (n + 1) e.l) &&
  (match rp with | p :: _ => Nat.blt p.c e.c | [] => true)

def checkAll (n : Nat) : List Entry → List Entry → Bool
  | _, [] => true
  | rp, e :: rest => checkEntry n rp e && checkAll n (e :: rp) rest

end

end R2H1Disproof

namespace R2H1Disproof

open OMA.S_oeis_a369713

def dflt : Entry := ⟨[], 0, 0, 0, 0⟩

/-! ### Small facts about the computable functions -/

theorem bit_eq (B k : ℕ) : bit B k = B.testBit k := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : B / 2 ^ k % 2 = 1
  · simp [h]
  · simp only [h, decide_false]
    exact Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))

theorem one_add' (s : ℕ) : 1 + s = s + 1 := Nat.add_comm 1 s

theorem memN_iff (x : ℕ) : ∀ l : List ℕ, memN x l = true ↔ x ∈ l
  | [] => by simp [memN]
  | a :: l => by
    have ih := memN_iff x l
    show cond (Nat.beq a x) true (memN x l) = true ↔ x ∈ a :: l
    cases h : Nat.beq a x
    · have : a ≠ x := Nat.ne_of_beq_eq_false h
      simp only [cond_false, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h'); · exact absurd rfl this
        exact h'
    · have : a = x := Nat.eq_of_beq_eq_true h
      simp [this]

theorem subN_iff (m : List ℕ) : ∀ l : List ℕ, subN l m = true ↔ ∀ a ∈ l, a ∈ m
  | [] => by simp [subN]
  | a :: l => by
    have ih := subN_iff m l
    show cond (memN a m) (subN l m) false = true ↔ _
    cases h : memN a m
    · have : a ∉ m := fun h' => by simp [(memN_iff a m).mpr h'] at h
      simp only [cond_false, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨a, by simp, this⟩
    · have : a ∈ m := (memN_iff a m).mp h
      simp only [cond_true, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h' => ⟨this, h'⟩, fun h' => h'.2⟩

theorem ins_perm (a : ℕ) : ∀ t : List ℕ, (ins a t).Perm (a :: t)
  | [] => by simp [ins]
  | b :: t => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((ins_perm a t).cons b).trans (List.Perm.swap a b t)

theorem mem_pm {l w : List ℕ} :
    w ∈ pm l ↔ ∃ a ∈ l, ∃ b ∈ l.erase a, w = ins (a * b) ((l.erase a).erase b) := by
  unfold pm
  simp only [List.mem_flatMap, List.mem_map, List.mem_dedup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem coe_ins (a : ℕ) (t : List ℕ) : ((ins a t : List ℕ) : Multiset ℕ) = a ::ₘ (t : Multiset ℕ) := by
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.mpr (ins_perm a t)

/-- A list with `a ∈ l` and `b ∈ l.erase a` splits as `a :: b :: rest` up to order. -/
theorem coe_split {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l.erase a) :
    (l : Multiset ℕ) = ({a, b} : Multiset ℕ) + ((l.erase a).erase b : List ℕ) := by
  have h1 : (l : Multiset ℕ) = a ::ₘ ((l.erase a : List ℕ) : Multiset ℕ) := by
    rw [← Multiset.coe_erase]
    exact (Multiset.cons_erase (Multiset.mem_coe.mpr ha)).symm
  have h2 : ((l.erase a : List ℕ) : Multiset ℕ) =
      b ::ₘ (((l.erase a).erase b : List ℕ) : Multiset ℕ) := by
    rw [← Multiset.coe_erase]
    exact (Multiset.cons_erase (Multiset.mem_coe.mpr hb)).symm
  rw [h1, h2]
  simp [Multiset.insert_eq_cons, Multiset.cons_add]

theorem pairMerges_coe {l : List ℕ} {z : Multiset ℕ} :
    z ∈ pairMerges (l : Multiset ℕ) ↔ ∃ w ∈ pm l, z = (w : Multiset ℕ) := by
  classical
  unfold pairMerges
  rw [Multiset.mem_toFinset, Multiset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.mp hs
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
    obtain ⟨t, ht⟩ := exists_add_of_le hle
    have ha : a ∈ l := by
      rw [← Multiset.mem_coe, ht]; simp
    have hb : b ∈ l.erase a := by
      rw [← Multiset.mem_coe, ← Multiset.coe_erase, ht]
      simp [Multiset.insert_eq_cons]
    have ht' : t = (((l.erase a).erase b : List ℕ) : Multiset ℕ) := by
      rw [← Multiset.coe_erase, ← Multiset.coe_erase, ht]
      simp [Multiset.insert_eq_cons]
    refine ⟨ins (a * b) ((l.erase a).erase b), mem_pm.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [coe_ins, ht, add_tsub_cancel_left, ← ht']
    simp [Multiset.insert_eq_cons]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_pm.mp hw
    have hsplit := coe_split ha hb
    refine ⟨{a, b}, Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩, ?_⟩
    · rw [hsplit]; exact Multiset.le_add_right _ _
    · rw [coe_ins, hsplit, add_tsub_cancel_left]
      simp [Multiset.insert_eq_cons]

theorem sortedB_pairwise : ∀ l : List ℕ, sortedB l = true → l.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: t, h => by
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortedB_pairwise (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact le_trans h.1 (List.rel_of_pairwise_cons ih hy)

theorem code_inj (B : ℕ) : ∀ l l' : List ℕ, (∀ a ∈ l, 0 < a ∧ a < B) → (∀ a ∈ l', 0 < a ∧ a < B) →
    code B l = code B l' → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: t, _, h', h => by
    have := (h' a (by simp)).1
    simp only [code] at h
    omega
  | a :: t, [], hl, _, h => by
    have := (hl a (by simp)).1
    simp only [code] at h
    omega
  | a :: t, a' :: t', hl, hl', h => by
    have ha := hl a (by simp)
    have ha' := hl' a' (by simp)
    simp only [code] at h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) ha.2
    have h1 : a = a' := by
      have := congrArg (· % B) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt ha'.2] at this
      exact this
    subst h1
    have h2 : code B t = code B t' := by
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hB this
    rw [code_inj B t t' (fun x hx => hl x (by simp [hx])) (fun x hx => hl' x (by simp [hx])) h2]

/-! ### The checker, read back -/

theorem checkAll_append (n : ℕ) : ∀ (A B rp : List Entry),
    checkAll n rp (A ++ B) = (checkAll n rp A && checkAll n (A.reverse ++ rp) B)
  | [], B, rp => by simp [checkAll]
  | e :: A, B, rp => by
    simp only [List.cons_append, checkAll, checkAll_append n A B (e :: rp), List.reverse_cons,
      List.append_assoc, List.nil_append, List.cons_append, Bool.and_assoc]

theorem checkAll_get (n : ℕ) : ∀ (L rp : List Entry), checkAll n rp L = true →
    ∀ i < L.length, checkEntry n ((L.take i).reverse ++ rp) (L.getD i dflt) = true
  | [], _, _, i, hi => by simp at hi
  | e :: rest, rp, h, i, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := checkAll_get n rest (e :: rp) h.2 i (by simpa using hi)
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using this

theorem walk_nil (mb u k : ℕ) : walk mb u [] k = ([], 0, 0) := rfl

theorem walk_cons (mb u k : ℕ) (p : Entry) (rp : List Entry) :
    walk mb u (p :: rp) k =
      (cond (bit mb k) (p.c :: (walk mb u rp (k - 1)).1) (walk mb u rp (k - 1)).1,
       (cond (bit mb k) (2 ^ k ||| p.u) 0) ||| (walk mb u rp (k - 1)).2.1,
       cond (bit u k) p.v 0 + (walk mb u rp (k - 1)).2.2) := rfl

theorem exists_lt_succ' {P : ℕ → Prop} {m : ℕ} :
    (∃ t < m + 1, P t) ↔ P 0 ∨ ∃ s < m, P (s + 1) := by
  constructor
  · rintro ⟨t, ht, hp⟩
    cases t with
    | zero => exact Or.inl hp
    | succ s => exact Or.inr ⟨s, by omega, hp⟩
  · rintro (h | ⟨s, hs, hp⟩)
    · exact ⟨0, by omega, h⟩
    · exact ⟨s + 1, by omega, hp⟩

theorem walk_fst (mb u : ℕ) : ∀ (rp : List Entry) (k c : ℕ),
    c ∈ (walk mb u rp k).1 ↔ ∃ t < rp.length, mb.testBit (k - t) = true ∧ (rp.getD t dflt).c = c
  | [], k, c => by simp [walk_nil]
  | p :: rp, k, c => by
    rw [walk_cons, List.length_cons, exists_lt_succ']
    have ih := walk_fst mb u rp (k - 1) c
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
    simp only [Nat.sub_sub, one_add'] at ih
    rw [← ih, bit_eq]
    cases mb.testBit k
    · simp only [cond_false, Bool.false_eq_true, false_and, false_or]
    · simp only [cond_true, List.mem_cons, true_and]
      exact or_congr_left eq_comm

theorem walk_snd (mb u : ℕ) : ∀ (rp : List Entry) (k s : ℕ),
    (walk mb u rp k).2.1.testBit s = true ↔
      ∃ t < rp.length, mb.testBit (k - t) = true ∧ (s = k - t ∨ (rp.getD t dflt).u.testBit s = true)
  | [], k, s => by simp [walk_nil]
  | p :: rp, k, s => by
    rw [walk_cons, List.length_cons, exists_lt_succ']
    have ih := walk_snd mb u rp (k - 1) s
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
    simp only [Nat.sub_sub, one_add'] at ih
    rw [Nat.testBit_lor, ← ih, bit_eq]
    cases mb.testBit k
    · simp only [cond_false, Nat.zero_testBit, Bool.false_or, Bool.false_eq_true, false_and,
        false_or]
    · simp only [cond_true, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, true_and]
      rw [@eq_comm _ k s]

theorem walk_thd (mb u : ℕ) : ∀ (rp : List Entry) (k : ℕ),
    (walk mb u rp k).2.2 =
      ∑ t ∈ Finset.range rp.length, if u.testBit (k - t) = true then (rp.getD t dflt).v else 0
  | [], k => by simp [walk_nil]
  | p :: rp, k => by
    rw [walk_cons, List.length_cons, Finset.sum_range_succ', walk_thd mb u rp (k - 1)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, bit_eq, Nat.sub_sub, one_add']
    cases u.testBit k <;>
      simp only [cond_true, cond_false, Bool.false_eq_true, if_false, if_true, zero_add,
        add_zero] <;> first | rfl | exact add_comm _ _

theorem rev_getD {cert : List Entry} {i t : ℕ} (hi : i ≤ cert.length) (ht : t < i) :
    ((cert.take i).reverse).getD t dflt = cert.getD (i - 1 - t) dflt := by
  have hl : (cert.take i).length = i := by simp; omega
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
    List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
  congr 1
  omega

theorem bounds_of_mem {n : ℕ} (hn : 1 < n) {w : List ℕ} (hw : (w : Multiset ℕ) ∈ factorizations n) :
    ∀ a ∈ w, 0 < a ∧ a < n + 1 := by
  obtain ⟨hp, hg⟩ := mem_factorizations_iff.mp hw
  have hn0 : 0 < n := by omega
  intro a ha
  have ha' : a ∈ (w : Multiset ℕ) := by simpa using ha
  refine ⟨by have := hg a ha'; omega, ?_⟩
  have := Nat.le_of_dvd hn0 (hp ▸ Multiset.dvd_prod ha')
  omega

/-! ### Everything about a checked certificate -/

section Checked

variable {n : ℕ} {cert : List Entry} (hc : checkAll n [] cert = true) (hn : 1 < n)
include hc

local notation "en" j => (List.getD cert j dflt)

theorem chk {i : ℕ} (hi : i < cert.length) :
    checkEntry n ((cert.take i).reverse) (en i) = true := by
  simpa using checkAll_get n cert [] hc i hi

/-- Everything the check gives at one index. -/
theorem facts {i : ℕ} (hi : i < cert.length) :
    (∀ w ∈ pm (en i).l, ∃ j < i, (en i).mb.testBit j = true ∧ (en j).c = code (n + 1) w) ∧
    (∀ j < i, (en i).mb.testBit j = true → ∃ w ∈ pm (en i).l, code (n + 1) w = (en j).c) ∧
    (∀ s, (en i).u.testBit s = true ↔
      ∃ j < i, (en i).mb.testBit j = true ∧ (s = j ∨ (en j).u.testBit s = true)) ∧
    ((en i).v = if (en i).l.length = 1 then 1 else
      -∑ j ∈ Finset.range i, if (en i).u.testBit j = true then (en j).v else 0) ∧
    (en i).l.prod = n ∧ (∀ a ∈ (en i).l, 2 ≤ a) ∧ sortedB (en i).l = true ∧
    (en i).c = code (n + 1) (en i).l ∧
    (0 < i → (en (i - 1)).c < (en i).c) := by
  have h := chk hc hi
  have hlen : ((cert.take i).reverse).length = i := by simp; omega
  unfold checkEntry at h
  simp only [hlen, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hP, hS⟩, _⟩, hU⟩, hV⟩, hprod⟩, hge⟩, hsort⟩, hcode⟩, hlast⟩ := h
  -- reindex the reversed prefix
  have hidx : ∀ t < i, ((cert.take i).reverse).getD t dflt = en (i - 1 - t) :=
    fun t ht => rev_getD (cert := cert) (by omega) ht
  have hrefl : ∀ {P : ℕ → Prop}, (∃ t < i, P (i - 1 - t)) ↔ ∃ j < i, P j := by
    intro P
    constructor
    · rintro ⟨t, ht, hp⟩; exact ⟨i - 1 - t, by omega, hp⟩
    · rintro ⟨j, hj, hp⟩; exact ⟨i - 1 - j, by omega, by rwa [show i - 1 - (i - 1 - j) = j by omega]⟩
  have hsel : ∀ c, c ∈ (walk (en i).mb (en i).u (cert.take i).reverse (i - 1)).1 ↔
      ∃ j < i, (en i).mb.testBit j = true ∧ (en j).c = c := by
    intro c
    rw [walk_fst, hlen]
    rw [← hrefl (P := fun j => (en i).mb.testBit j = true ∧ (en j).c = c)]
    constructor
    · rintro ⟨t, ht, hb, hc'⟩; exact ⟨t, ht, hb, by rw [← hidx t ht]; exact hc'⟩
    · rintro ⟨t, ht, hb, hc'⟩; exact ⟨t, ht, hb, by rw [hidx t ht]; exact hc'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have := (subN_iff _ _).mp hP _ (List.mem_map_of_mem hw)
    obtain ⟨j, hj, hb, he⟩ := (hsel _).mp this
    exact ⟨j, hj, hb, he⟩
  · intro j hj hb
    have := (subN_iff _ _).mp hS _ ((hsel _).mpr ⟨j, hj, hb, rfl⟩)
    obtain ⟨w, hw, he⟩ := List.mem_map.mp this
    exact ⟨w, hw, he⟩
  · intro s
    have hu : (en i).u = (walk (en i).mb (en i).u (cert.take i).reverse (i - 1)).2.1 :=
      Nat.eq_of_beq_eq_true hU
    rw [hu, walk_snd, hlen]
    rw [← hrefl (P := fun j => (en i).mb.testBit j = true ∧ (s = j ∨ (en j).u.testBit s = true))]
    constructor
    · rintro ⟨t, ht, hb, hs⟩; exact ⟨t, ht, hb, by rwa [← hidx t ht]⟩
    · rintro ⟨t, ht, hb, hs⟩; exact ⟨t, ht, hb, by rwa [hidx t ht]⟩
  · rw [hV, walk_thd, hlen]
    by_cases hl1 : (en i).l.length = 1
    · simp only [hl1, if_true]
    · simp only [hl1, if_false, neg_inj]
      refine (Finset.sum_congr rfl ?_).trans
        (Finset.sum_range_reflect (fun j => if (en i).u.testBit j = true then (en j).v else 0) i)
      intro t ht
      have ht' := Finset.mem_range.mp ht
      simp only [hidx t ht']
  · exact Nat.eq_of_beq_eq_true hprod
  · intro a ha; exact Nat.le_of_ble_eq_true (hge a ha)
  · exact hsort
  · exact Nat.eq_of_beq_eq_true hcode
  · intro hi0
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hrev : (cert.take (i' + 1)).reverse = (en i') :: (cert.take i').reverse := by
      rw [List.take_add_one, List.reverse_append]
      have : cert[i']? = some (en i') := by
        rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
      rw [this]; rfl
    rw [hrev] at hlast
    simpa [Nat.blt_eq] using hlast

theorem code_lt {j k : ℕ} (hjk : j < k) (hk : k < cert.length) : (en j).c < (en k).c := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := (facts hc hk).2.2.2.2.2.2.2.2 (by omega)
    simp only [Nat.add_sub_cancel] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjk | rfl
    · exact lt_trans (ih hjk (by omega)) h
    · exact h

theorem mem_fact {i : ℕ} (hi : i < cert.length) :
    ((en i).l : Multiset ℕ) ∈ factorizations n := by
  obtain ⟨-, -, -, -, hp, hg, -⟩ := facts hc hi
  exact mem_factorizations_iff.mpr ⟨by simpa using hp, fun t ht => hg t (by simpa using ht)⟩

theorem l_inj {j k : ℕ} (hj : j < cert.length) (hk : k < cert.length)
    (h : ((en j).l : Multiset ℕ) = (en k).l) : j = k := by
  have hj' := facts hc hj
  have hk' := facts hc hk
  have hperm := Multiset.coe_eq_coe.mp h
  have heq : (en j).l = (en k).l :=
    hperm.eq_of_pairwise' (sortedB_pairwise _ hj'.2.2.2.2.2.2.1) (sortedB_pairwise _ hk'.2.2.2.2.2.2.1)
  have hcj : (en j).c = (en k).c := by rw [hj'.2.2.2.2.2.2.2.1, hk'.2.2.2.2.2.2.2.1, heq]
  rcases lt_trichotomy j k with h1 | h1 | h1
  · exact absurd hcj (ne_of_lt (code_lt hc h1 hk))
  · exact h1
  · exact absurd hcj (ne_of_gt (code_lt hc h1 hj))

theorem pairMerges_eq {i : ℕ} (hi : i < cert.length) (hn : 1 < n) :
    pairMerges ((en i).l : Multiset ℕ) =
      ((Finset.range i).filter (fun j => (en i).mb.testBit j = true)).image
        (fun j => ((en j).l : Multiset ℕ)) := by
  classical
  obtain ⟨hP1, hP2, -, -, -, -, -, -, -⟩ := facts hc hi
  have hx := mem_fact hc hi
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := pairMerges_coe.mp hz
    obtain ⟨j, hj, hb, he⟩ := hP1 w hw
    have hwf := (pair_merge_properties hx (pairMerges_coe.mpr ⟨w, hw, rfl⟩)).1
    have hjN : j < cert.length := by omega
    have hjc := (facts hc hjN).2.2.2.2.2.2.2.1
    refine ⟨j, ⟨hj, hb⟩, ?_⟩
    congr 1
    apply code_inj (n + 1) _ _ (bounds_of_mem hn (mem_fact hc hjN)) (bounds_of_mem hn hwf)
    rw [← hjc, he]
  · rintro ⟨j, ⟨hj, hb⟩, rfl⟩
    obtain ⟨w, hw, he⟩ := hP2 j hj hb
    have hwf := (pair_merge_properties hx (pairMerges_coe.mpr ⟨w, hw, rfl⟩)).1
    have hjN : j < cert.length := by omega
    have hjc := (facts hc hjN).2.2.2.2.2.2.2.1
    have : (en j).l = w :=
      code_inj (n + 1) _ _ (bounds_of_mem hn (mem_fact hc hjN)) (bounds_of_mem hn hwf) (by rw [← hjc, he])
    rw [this]
    exact pairMerges_coe.mpr ⟨w, hw, rfl⟩

theorem ubits_lt {i : ℕ} (hi : i < cert.length) {s : ℕ} (hs : (en i).u.testBit s = true) : s < i := by
  induction i using Nat.strong_induction_on generalizing s with
  | _ i ih =>
    obtain ⟨j, hj, -, hsj⟩ := ((facts hc hi).2.2.1 s).mp hs
    rcases hsj with rfl | hsj
    · exact hj
    · exact lt_trans (ih j hj (by omega) hsj) hj

end Checked

open Classical in
/-- The upper set of a factorization. -/
noncomputable def upperF (n : ℕ) (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  (factorizations n).filter (Refines x)

theorem upperF_decomp {n : ℕ} {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    upperF n x = insert x ((pairMerges x).biUnion (upperF n)) := by
  classical
  ext y
  simp only [upperF, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro ⟨hy, hxy⟩
    by_cases h : x = y
    · exact Or.inl h.symm
    · obtain ⟨z, hz, hzy⟩ := strict_refines_pair hy h hxy
      exact Or.inr ⟨z, hz, hy, hzy⟩
  · rintro (rfl | ⟨z, hz, hy, hzy⟩)
    · exact ⟨hx, refines_refl _⟩
    · exact ⟨hy, refines_trans (pair_merge_properties hx hz).2.2 hzy⟩

section Checked2

variable {n : ℕ} {cert : List Entry} (hc : checkAll n [] cert = true) (hn : 1 < n)
include hc hn

local notation "en" j => (List.getD cert j dflt)

theorem upper_eq {i : ℕ} (hi : i < cert.length) :
    upperF n ((en i).l : Multiset ℕ) = insert ((en i).l : Multiset ℕ)
      (((Finset.range i).filter (fun j => (en i).u.testBit j = true)).image
        (fun j => ((en j).l : Multiset ℕ))) := by
  classical
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [upperF_decomp (mem_fact hc hi), pairMerges_eq hc hi hn]
    ext y
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    have hU := (facts hc hi).2.2.1
    constructor
    · rintro (h | ⟨z, ⟨j, ⟨hj, hb⟩, rfl⟩, hy⟩)
      · exact Or.inl h
      · rw [ih j hj (by omega)] at hy
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy
        rcases hy with rfl | ⟨s, ⟨hs, hsb⟩, rfl⟩
        · exact Or.inr ⟨j, ⟨hj, (hU j).mpr ⟨j, hj, hb, Or.inl rfl⟩⟩, rfl⟩
        · exact Or.inr ⟨s, ⟨by omega, (hU s).mpr ⟨j, hj, hb, Or.inr hsb⟩⟩, rfl⟩
    · rintro (h | ⟨s, ⟨hs, hsb⟩, rfl⟩)
      · exact Or.inl h
      · obtain ⟨j, hj, hb, hsj⟩ := (hU s).mp hsb
        refine Or.inr ⟨_, ⟨j, ⟨hj, hb⟩, rfl⟩, ?_⟩
        rw [ih j hj (by omega)]
        rcases hsj with rfl | hsj
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, ?_, rfl⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ubits_lt hc (by omega) hsj), hsj⟩

theorem mu_eq {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu) {i : ℕ} (hi : i < cert.length) :
    mu ((en i).l : Multiset ℕ) = (en i).v := by
  classical
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    obtain ⟨-, -, -, hV, hp, -, -, -, -⟩ := facts hc hi
    have hn1 : n ≠ 1 := by omega
    obtain ⟨htop, hrec⟩ := hm
    simp only [hn1, if_false] at htop hrec
    by_cases hlen : (en i).l.length = 1
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
      have : a = n := by rw [ha] at hp; simpa using hp
      rw [hV, if_pos hlen, ha, this]
      simpa using htop
    · have hne : ((en i).l : Multiset ℕ) ≠ {n} := by
        intro h
        have := congrArg Multiset.card h
        simp at this
        exact hlen this
      rw [hrec _ (mem_fact hc hi) hne, hV, if_neg hlen]
      congr 1
      have hset : (factorizations n).filter (fun y => ((en i).l : Multiset ℕ) ≠ y ∧
          Refines ((en i).l : Multiset ℕ) y) =
          ((Finset.range i).filter (fun j => (en i).u.testBit j = true)).image
            (fun j => ((en j).l : Multiset ℕ)) := by
        have hup := upper_eq hc hn hi
        ext y
        have hy := congrArg (y ∈ ·) hup
        simp only [upperF, Finset.mem_filter, Finset.mem_insert, eq_iff_iff] at hy
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hyf, hne', hr⟩
          rcases hy.mp ⟨hyf, hr⟩ with rfl | h
          · exact absurd rfl hne'
          · exact h
        · intro h
          refine ⟨(hy.mpr (Or.inr h)).1, ?_, (hy.mpr (Or.inr h)).2⟩
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
          intro he
          have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          exact absurd (l_inj hc hi (by omega) he) (by omega)
      rw [hset, Finset.sum_image, Finset.sum_filter]
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        split_ifs
        · exact ih j hj' (by omega)
        · rfl
      · intro j hj k hk he
        have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact l_inj hc (by omega) (by omega) he

/-- A certificate entry with the wrong sign refutes the hypothesis `H1`. -/
theorem not_H1 {i : ℕ} (hi : i < cert.length)
    (hneg : (-1 : ℤ) ^ ((en i).l.length + 1) * (en i).v < 0) : ¬ OMA.R_oeis_a369713_R2.H1 := by
  intro h
  have key := h n hn (moebius n) (moebius_follows n) _ (mem_fact hc hi)
  rw [mu_eq hc hn (moebius_follows n) hi, Multiset.coe_card] at key
  exact absurd key (not_le.mpr hneg)

end Checked2


set_option maxRecDepth 20000 in
noncomputable def c0 : List Entry := [
  ⟨[16777216], 16777216, 0, 0, 1⟩,
  ⟨[4096, 4096], 68719484928, 1, 1, -1⟩,
  ⟨[2048, 8192], 137438963712, 1, 1, -1⟩,
  ⟨[1024, 16384], 274877924352, 1, 1, -1⟩,
  ⟨[512, 32768], 549755847168, 1, 1, -1⟩,
  ⟨[256, 65536], 1099511693568, 1, 1, -1⟩,
  ⟨[128, 131072], 2199023386752, 1, 1, -1⟩,
  ⟨[64, 262144], 4398046773312, 1, 1, -1⟩,
  ⟨[32, 524288], 8796093546528, 1, 1, -1⟩,
  ⟨[16, 1048576], 17592187093008, 1, 1, -1⟩,
  ⟨[8, 2097152], 35184374185992, 1, 1, -1⟩,
  ⟨[4, 4194304], 70368748371972, 1, 1, -1⟩,
  ⟨[2, 8388608], 140737496743938, 1, 1, -1⟩,
  ⟨[256, 256, 256], 72057606922830592, 32, 33, 0⟩,
  ⟨[128, 256, 512], 144115209550693248, 112, 113, 2⟩,
  ⟨[64, 512, 512], 144115213845660736, 144, 145, 1⟩,
  ⟨[128, 128, 1024], 288230412658935040, 72, 73, 1⟩,
  ⟨[64, 256, 1024], 288230414806418752, 168, 169, 2⟩,
  ⟨[32, 512, 1024], 288230419101386272, 280, 281, 2⟩,
  ⟨[16, 1024, 1024], 288230427691321360, 520, 521, 1⟩,
  ⟨[64, 128, 2048], 576460823170386112, 196, 197, 2⟩,
  ⟨[32, 256, 2048], 576460825317869856, 292, 293, 2⟩,
  ⟨[16, 512, 2048], 576460829612837392, 532, 533, 2⟩,
  ⟨[8, 1024, 2048], 576460838202772488, 1036, 1037, 2⟩,
  ⟨[4, 2048, 2048], 576460855382642692, 2052, 2053, 1⟩,
  ⟨[64, 64, 4096], 1152921643119546496, 130, 131, 1⟩,
  ⟨[32, 128, 4096], 1152921644193288352, 322, 323, 2⟩,
  ⟨[16, 256, 4096], 1152921646340772112, 546, 547, 2⟩,
  ⟨[8, 512, 4096], 1152921650635739656, 1042, 1043, 2⟩,
  ⟨[4, 1024, 4096], 1152921659225674756, 2058, 2059, 2⟩,
  ⟨[2, 2048, 4096], 1152921676405544962, 4102, 4103, 2⟩,
  ⟨[32, 64, 8192], 2305843285165351008, 388, 389, 2⟩,
  ⟨[16, 128, 8192], 2305843286239092880, 580, 581, 2⟩,
  ⟨[8, 256, 8192], 2305843288386576648, 1060, 1061, 2⟩,
  ⟨[4, 512, 8192], 2305843292681544196, 2068, 2069, 2⟩,
  ⟨[2, 1024, 8192], 2305843301271479298, 4108, 4109, 2⟩,
  ⟨[32, 32, 16384], 4611686568720089152, 264, 265, 1⟩,
  ⟨[16, 64, 16384], 4611686569256960080, 648, 649, 2⟩,
  ⟨[8, 128, 16384], 4611686570330701960, 1096, 1097, 2⟩,
  ⟨[4, 256, 16384], 4611686572478185732, 2088, 2089, 2⟩,
  ⟨[2, 512, 16384], 4611686576773153282, 4120, 4121, 2⟩,
  ⟨[16, 32, 32768], 9223373136903307312, 784, 785, 2⟩,
  ⟨[8, 64, 32768], 9223373137440178248, 1168, 1169, 2⟩,
  ⟨[4, 128, 32768], 9223373138513920132, 2128, 2129, 2⟩,
  ⟨[2, 256, 32768], 9223373140661403906, 4144, 4145, 2⟩,
  ⟨[16, 16, 65536], 18446746273001308192, 544, 545, 1⟩,
  ⟨[8, 32, 65536], 18446746273269743656, 1312, 1313, 2⟩,
  ⟨[4, 64, 65536], 18446746273806614596, 2208, 2209, 2⟩,
  ⟨[2, 128, 65536], 18446746274880356482, 4192, 4193, 2⟩,
  ⟨[8, 16, 131072], 36893492545734180888, 1600, 1601, 2⟩,
  ⟨[4, 32, 131072], 36893492546002616356, 2368, 2369, 2⟩,
  ⟨[2, 64, 131072], 36893492546539487298, 4288, 4289, 2⟩,
  ⟨[8, 8, 262144], 73786985091065708560, 1152, 1153, 1⟩,
  ⟨[4, 16, 262144], 73786985091199926292, 2688, 2689, 2⟩,
  ⟨[2, 32, 262144], 73786985091468361762, 4480, 4481, 2⟩,
  ⟨[4, 8, 524288], 147573970181997199372, 3328, 3329, 2⟩,
  ⟨[2, 16, 524288], 147573970182131417106, 4864, 4865, 2⟩,
  ⟨[4, 4, 1048576], 295147940363793072136, 2560, 2561, 1⟩,
  ⟨[2, 8, 1048576], 295147940363860181002, 5632, 5633, 2⟩,
  ⟨[2, 4, 2097152], 590295880727519035398, 7168, 7169, 2⟩,
  ⟨[2, 2, 4194304], 1180591761454937407492, 6144, 6145, 1⟩,
  ⟨[64, 64, 64, 64], 302231526961257774055680, 33554432, 33554563, 0⟩,
  ⟨[32, 64, 64, 128], 604463035908113817403680, 2249195520, 2249195975, -3⟩,
  ⟨[32, 32, 128, 128], 604463053922513937498432, 68786651136, 68786651467, -1⟩,
  ⟨[16, 64, 128, 128], 604463053922514474369360, 141735034880, 141735035597, -3⟩,
  ⟨[8, 128, 128, 128], 604463053922515548111240, 274877972480, 274877973577, -1⟩,
  ⟨[32, 32, 64, 256], 1208926053801825367228800, 70869188608, 70869189037, -3⟩,
  ⟨[16, 64, 64, 256], 1208926053801825904099728, 137606856704, 137606857387, -3⟩,
  ⟨[16, 32, 128, 256], 1208926071816226024194480, 2203521662976, 2203521663863, -6⟩,
  ⟨[8, 64, 128, 256], 1208926071816226561065416, 4681515548672, 4681515549949, -6⟩,
  ⟨[4, 128, 128, 256], 1208926071816227634807300, 9345848918016, 9345848920185, -3⟩,
  ⟨[16, 16, 256, 256], 1208926107845027069690400, 35184506314752, 35184506315299, -1⟩,
  ⟨[8, 32, 256, 256], 1208926107845027338125864, 70377336217600, 70377336218917, -3⟩,
  ⟨[4, 64, 256, 256], 1208926107845027874996804, 141287244308480, 141287244310697, -3⟩,
  ⟨[2, 128, 256, 256], 1208926107845028948738690, 299067162779648, 299067162783857, -3⟩,
  ⟨[32, 32, 32, 512], 2417852080582049212138080, 68719738880, 68719739161, -1⟩,
  ⟨[16, 32, 64, 512], 2417852089589249540620912, 2338614181888, 2338614182813, -6⟩,
  ⟨[8, 64, 64, 512], 2417852089589250077491848, 4398348533760, 4398348534931, -3⟩,
  ⟨[16, 16, 128, 512], 2417852107603649929151136, 35188671266816, 35188671267445, -3⟩,
  ⟨[8, 32, 128, 512], 2417852107603650197586600, 70643957907456, 70643957908859, -6⟩,
  ⟨[4, 64, 128, 512], 2417852107603650734457540, 149550762344448, 149550762346741, -6⟩,
  ⟨[2, 128, 128, 512], 2417852107603651808199426, 282574488420352, 282574488424569, -3⟩,
  ⟨[8, 16, 256, 512], 2417852143632451243082520, 562958950219776, 562958950221431, -6⟩,
  ⟨[4, 32, 256, 512], 2417852143632451511517988, 1126466844901376, 1126466844903805, -6⟩,
  ⟨[2, 64, 256, 512], 2417852143632452048388930, 2270491511537664, 2270491511542009, -6⟩,
  ⟨[8, 8, 512, 512], 2417852215690053736727568, 4503599895838720, 4503599895839891, -1⟩,
  ⟨[4, 16, 512, 512], 2417852215690053870945300, 9007216438837248, 9007216438839957, -3⟩,
  ⟨[2, 32, 512, 512], 2417852215690054139380770, 18015498021404672, 18015498021409177, -3⟩,
  ⟨[16, 32, 32, 1024], 4835704152156897558922320, 2267743518720, 2267743519513, -3⟩,
  ⟨[16, 16, 64, 1024], 4835704161164097618969696, 35321811697664, 35321811698345, -3⟩,
  ⟨[8, 32, 64, 1024], 4835704161164097887405160, 74768946954240, 74768946955709, -6⟩,
  ⟨[4, 64, 64, 1024], 4835704161164098424276100, 140738058911744, 140738058913963, -3⟩,
  ⟨[8, 16, 128, 1024], 4835704179178498275935384, 563229135273984, 563229135275597, -6⟩,
  ⟨[4, 32, 128, 1024], 4835704179178498544370852, 1134696604172288, 1134696604174683, -6⟩,
  ⟨[2, 64, 128, 1024], 4835704179178499081241794, 2533309151379456, 2533309151383789, -6⟩,
  ⟨[8, 8, 256, 1024], 4835704215207299455649040, 4503608225824768, 4503608225825965, -3⟩,
  ⟨[4, 16, 256, 1024], 4835704215207299589866772, 9007749682298880, 9007749682301611, -6⟩,
  ⟨[2, 32, 256, 1024], 4835704215207299858302242, 18032025057755136, 18032025057759677, -6⟩,
  ⟨[4, 8, 512, 1024], 4835704287264902083511820, 36028815012790272, 36028815012793631, -6⟩,
  ⟨[2, 16, 512, 1024], 4835704287264902217729554, 72058727914274816, 72058727914279709, -6⟩]

set_option maxRecDepth 20000 in
noncomputable def c1 : List Entry := [
  ⟨[4, 4, 1024, 1024], 4835704431380107272128520, 144115188613251072, 144115188613253643, -1⟩,
  ⟨[2, 8, 1024, 1024], 4835704431380107339237386, 288230410520363008, 288230410520368653, -3⟩,
  ⟨[16, 16, 32, 2048], 9671408295306593984055360, 37383401635840, 37383401636661, -3⟩,
  ⟨[8, 32, 32, 2048], 9671408295306594252490824, 70437474140160, 70437474141485, -3⟩,
  ⟨[8, 16, 64, 2048], 9671408304313794312538200, 567485452517376, 567485452519133, -6⟩,
  ⟨[4, 32, 64, 2048], 9671408304313794580973668, 1266639562604544, 1266639562607077, -6⟩,
  ⟨[2, 64, 64, 2048], 9671408304313795117844610, 2251800922030080, 2251800922034375, -3⟩,
  ⟨[8, 8, 128, 2048], 9671408322328194835286160, 4503874514714624, 4503874514715853, -3⟩,
  ⟨[4, 16, 128, 2048], 9671408322328194969503892, 9015999664750592, 9015999664753365, -6⟩,
  ⟨[2, 32, 128, 2048], 9671408322328195237939362, 18295874630189056, 18295874630193639, -6⟩,
  ⟨[4, 8, 256, 2048], 9671408358356996149217548, 36029355391975424, 36029355391978797, -6⟩,
  ⟨[2, 16, 256, 2048], 9671408358356996283435282, 72075187438223360, 72075187438228279, -6⟩,
  ⟨[4, 4, 512, 2048], 9671408430414598709971464, 144115205276696576, 144115205276699157, -3⟩,
  ⟨[2, 8, 512, 2048], 9671408430414598777080330, 288231477018099712, 288231477018105375, -6⟩,
  ⟨[2, 4, 1024, 2048], 9671408574529803965697030, 576460788298940416, 576460788298947599, -6⟩,
  ⟨[2, 2, 2048, 2048], 9671408862760214443593732, 1152921505697366016, 1152921505697372167, -1⟩,
  ⟨[16, 16, 16, 4096], 19342816577102387206950960, 35184506306560, 35184506307107, -1⟩,
  ⟨[8, 16, 32, 4096], 19342816581605987371192376, 635518190616576, 635518190618483, -6⟩,
  ⟨[4, 32, 32, 4096], 19342816581605987639627844, 1125969230299136, 1125969230301515, -3⟩,
  ⟨[8, 8, 64, 4096], 19342816590613187565457488, 4507997975871488, 4507997975872659, -3⟩,
  ⟨[4, 16, 64, 4096], 19342816590613187699675220, 9148074886692864, 9148074886695595, -6⟩,
  ⟨[2, 32, 64, 4096], 19342816590613187968110690, 20266201645056000, 20266201645060551, -6⟩,
  ⟨[4, 8, 128, 4096], 19342816608627588222423180, 36037868862308352, 36037868862311771, -6⟩,
  ⟨[2, 16, 128, 4096], 19342816608627588356640914, 72339074584674304, 72339074584679271, -6⟩,
  ⟨[4, 4, 256, 4096], 19342816644656389469245704, 144115738502758400, 144115738502761003, -3⟩,
  ⟨[2, 8, 256, 4096], 19342816644656389536354570, 288247978404085760, 288247978404091447, -6⟩,
  ⟨[2, 4, 512, 4096], 19342816716713992097108486, 576461870873968640, 576461870873975839, -6⟩,
  ⟨[2, 2, 1024, 4096], 19342816860829197319279620, 1152921540577198080, 1152921540577204239, -3⟩,
  ⟨[8, 16, 16, 8192], 38685633149701173981225000, 598147210412032, 598147210413669, -3⟩,
  ⟨[8, 8, 32, 8192], 38685633154204774011248688, 4573979108966400, 4573979108967845, -3⟩,
  ⟨[4, 16, 32, 8192], 38685633154204774145466420, 10135321807159296, 10135321807162325, -6⟩,
  ⟨[2, 32, 32, 8192], 38685633154204774413901890, 18014503736180736, 18014503736185229, -3⟩,
  ⟨[4, 8, 64, 8192], 38685633163211974339731532, 36173960471117824, 36173960471121333, -6⟩,
  ⟨[2, 16, 64, 8192], 38685633163211974473949266, 74309572092755968, 74309572092761037, -6⟩,
  ⟨[4, 4, 128, 8192], 38685633181226374929588360, 144124005643714560, 144124005643717205, -3⟩,
  ⟨[2, 8, 128, 8192], 38685633181226374996697226, 288512173250969600, 288512173250975341, -6⟩,
  ⟨[2, 4, 256, 8192], 38685633217255176243519750, 576478954374823936, 576478954374831165, -6⟩,
  ⟨[2, 2, 512, 8192], 38685633289312778837828100, 1152922655658082304, 1152922655658088477, -3⟩,
  ⟨[8, 8, 16, 16384], 77371266294898747395555360, 5066961897652224, 5066961897653961, -3⟩,
  ⟨[4, 16, 16, 16384], 77371266294898747529773092, 9043070821597184, 9043070821599913, -3⟩,
  ⟨[4, 8, 32, 16384], 77371266299402347559796780, 37225959023181824, 37225959023185257, -6⟩,
  ⟨[2, 16, 32, 16384], 77371266299402347694014514, 90075497240723456, 90075497240728473, -6⟩,
  ⟨[4, 4, 64, 16384], 77371266308409547821170760, 144256612758978560, 144256612758981289, -3⟩,
  ⟨[2, 8, 64, 16384], 77371266308409547888279626, 290488085840396288, 290488085840402137, -6⟩,
  ⟨[2, 4, 128, 16384], 77371266326423948478136454, 576752947518504960, 576752947518512249, -6⟩,
  ⟨[2, 2, 256, 16384], 77371266362452749758513412, 1152940746060333056, 1152940746060339257, -3⟩,
  ⟨[8, 8, 8, 32768], 154742532583042094410530840, 4507997673881600, 4507997673882769, -1⟩,
  ⟨[4, 8, 16, 32768], 154742532585293894492651548, 45614339389915136, 45614339389919185, -6⟩,
  ⟨[2, 16, 16, 32768], 154742532585293894626869282, 72112569619316736, 72112569619321649, -3⟩,
  ⟨[4, 4, 32, 32768], 154742532589797494589784104, 145252083098976256, 145252083098979153, -3⟩,
  ⟨[2, 8, 32, 32768], 154742532589797494656892970, 306339332661182464, 306339332661188529, -6⟩,
  ⟨[2, 4, 64, 32768], 154742532598804694918266950, 578884075931041792, 578884075931049201, -6⟩,
  ⟨[2, 2, 128, 32768], 154742532616819095541678212, 1153229367862624256, 1153229367862630513, -3⟩,
  ⟨[4, 8, 8, 65536], 309485065163832388604723220, 40743502878867456, 40743502878870945, -3⟩,
  ⟨[4, 4, 16, 65536], 309485065166084188619735064, 153298309191041024, 153298309191043745, -3⟩,
  ⟨[2, 8, 16, 65536], 309485065166084188686843930, 361237948236038144, 361237948236044129, -6⟩,
  ⟨[2, 4, 32, 65536], 309485065170587788783976486, 596093631928991744, 596093631928999393, -6⟩,
  ⟨[2, 2, 64, 65536], 309485065179594989078904900, 1155595516885598208, 1155595516885604577, -3⟩,
  ⟨[4, 4, 8, 131072], 618970130325412976925999120, 181832834955083776, 181832834955087681, -3⟩,
  ⟨[2, 8, 8, 131072], 618970130325412976993107986, 295548725546188800, 295548725546194625, -3⟩,
  ⟨[2, 4, 16, 131072], 618970130327664777008119830, 661466195270041600, 661466195270049729, -6⟩,
  ⟨[2, 2, 32, 131072], 618970130332168377138806820, 1174313602836856832, 1174313602836863425, -3⟩,
  ⟨[4, 4, 4, 262144], 1237940260647448253661708300, 153122387330596864, 153122387330599553, -1⟩,
  ⟨[2, 4, 8, 262144], 1237940260648574153702768654, 932245122865692672, 932245122865700737, -6⟩,
  ⟨[2, 2, 16, 262144], 1237940260650825953751334932, 1252000696408997888, 1252000696409004929, -3⟩,
  ⟨[2, 4, 4, 524288], 2475880521293770607215247370, 828662331436171264, 828662331436179201, -3⟩,
  ⟨[2, 2, 8, 524288], 2475880521294896507222753292, 1549238271815450624, 1549238271815458561, -3⟩,
  ⟨[2, 2, 4, 1048576], 4951761042586415314288771080, 2161727821137838080, 2161727821137845761, -3⟩,
  ⟨[2, 2, 2, 2097152], 9903522085171141778482397190, 1729382256910270464, 1729382256910277633, -1⟩,
  ⟨[16, 16, 32, 32, 64], 5070603760954608787639957979296, 5071530931574032343402148790272, 5071530931574032380993857291197, 6⟩,
  ⟨[8, 32, 32, 32, 64], 5070603760954608787640226414760, 10142442779717839431500524683264, 10142442779717839506338193212861, 4⟩,
  ⟨[16, 16, 16, 64, 64], 5070603912070358757467815411888, 83076750355527409273130668393496576, 83076750355527409273165990372967083, 2⟩,
  ⟨[8, 16, 32, 64, 64], 5070603912070363261067979653304, 166173783120885000845596455759511552, 166173783120885000846236511630690303, 12⟩,
  ⟨[4, 32, 32, 64, 64], 5070603912070363261068248088772, 332347566241316428536222522636500992, 332347566241316428537489231556250095, 6⟩,
  ⟨[8, 8, 64, 64, 64], 5070603912070372268268173918416, 664613997892609054485198368000704512, 664613997892609054489706365976609939, 2⟩,
  ⟨[4, 16, 64, 64, 64], 5070603912070372268268308136148, 1329227998260796101354363208968699904, 1329227998260796101363511283855526571, 4⟩,
  ⟨[2, 32, 64, 64, 64], 5070603912070372268268576571618, 2658537121208246359406838937206915072, 2658537121208246359427105138853024199, 4⟩,
  ⟨[16, 16, 16, 32, 128], 10141207370793449591051133124816, 83081820339260681576902764726845440, 83081820339260681576940152624792439, 4⟩,
  ⟨[8, 16, 32, 32, 128], 10141207370793454094651297366232, 166163645939766244192138555276918784, 166163645939766244192774421371242367, 12⟩,
  ⟨[8, 16, 16, 64, 128], 10141207521909204064479154798824, 340282387208919100132026700705774436352, 340282387208919100132027303663362590461, 12⟩,
  ⟨[8, 8, 32, 64, 128], 10141207521909208568079184822512, 681229510100284759173667193938306400256, 681229510100284759173671772590718731775, 12⟩,
  ⟨[4, 16, 32, 64, 128], 10141207521909208568079319040244, 1362459060772816440572642585852057223168, 1362459060772816440572652870845680962559, 25⟩,
  ⟨[2, 32, 32, 64, 128], 10141207521909208568079587475714, 2724918040415991897022446158635253891072, 2724918040415991897022466706414958219759, 12⟩,
  ⟨[4, 8, 64, 64, 128], 10141207521909217575279513305356, 5449834782720632319620634270534165594112, 5449834782720632319620670453566514843135, 12⟩,
  ⟨[2, 16, 64, 64, 128], 10141207521909217575279647523090, 10899669646585755613217098057168030007296, 10899669646585755613217172648216409347055, 12⟩,
  ⟨[8, 8, 16, 128, 128], 10141207824140713011335063929120, 348449143889305215175921443155029383970816, 348449143889305215175921448221995586619085, 6⟩,
  ⟨[4, 16, 16, 128, 128], 10141207824140713011335198146852, 696898287778600527134848416071865732169728, 696898287778600527134848425123736963861245, 6⟩,
  ⟨[4, 8, 32, 128, 128], 10141207824140717514935228170540, 1393801891820156990135477908599179181031424, 1393801891820156990135477945833935169998203, 12⟩,
  ⟨[2, 16, 32, 128, 128], 10141207824140717514935362388274, 2787603784289331281753975925354387738722304, 2787603784289331281753976015711365529424895, 12⟩,
  ⟨[4, 4, 64, 128, 128], 10141207824140726522135489544520, 5596964371115595848255710401017143837589504, 5596964371115595848255710545282574165592829, 6⟩,
  ⟨[2, 8, 64, 128, 128], 10141207824140726522135556653386, 11193928742231211503550296927431683653763072, 11193928742231211503550297218201291716777725, 12⟩,
  ⟨[2, 4, 128, 128, 128], 10141207824140744536536146510214, 22300745198530623143954787396986484685799424, 22300745198530623143954787973739432204393593, 4⟩,
  ⟨[16, 16, 16, 16, 256], 20282414514913262968359801061696, 83076749736559603239729376090128384, 83076749736559603239764560596443683, 1⟩,
  ⟨[8, 16, 16, 32, 256], 20282414590471140205073811898696, 340448525491018821942381277301635547136, 340448525491018821942381948017089472375, 12⟩,
  ⟨[8, 8, 32, 32, 256], 20282414590471144708673841922384, 680564744022695814805870054798417461248, 680564744022695814805874628846256530861, 6⟩,
  ⟨[8, 8, 16, 64, 256], 20282414741586894678501699354976, 348449808361360907565782000727869892853760, 348449808361360907565782005799238876940031, 12⟩,
  ⟨[4, 16, 16, 64, 256], 20282414741586894678501833572708, 696899616682157605233351497014816360366080, 696899616682157605233351506198625375627947, 13⟩,
  ⟨[4, 8, 32, 64, 256], 20282414741586899182101863596396, 1399241094117539243228683658272520246657024, 1399241094117539243228683695643642750725629, 25⟩,
  ⟨[2, 16, 32, 64, 256], 20282414741586899182101997814130, 2798484846610096398365868408467462570377216, 2798484846610096398365868500812393928381439, 24⟩,
  ⟨[4, 4, 64, 64, 256], 20282414741586908189302124970376, 5575207567280590819927566906753933627097088, 5575207567280590819927567051010547090860715, 6⟩]

set_option maxRecDepth 20000 in
noncomputable def c2 : List Entry := [
  ⟨[2, 8, 64, 64, 256], 20282414741586908189302192079242, 11150415134642306345985065450894742553362432, 11150415134642306345985065741400430680921855, 12⟩,
  ⟨[8, 8, 8, 128, 256], 20282415043818401373557660582296, 89202980794284791457053933881964179511836672, 89202980794284791457053933886472460663145725, 4⟩,
  ⟨[4, 8, 16, 128, 256], 20282415043818403625357742703004, 178405966906779645225001812149984378581155840, 178405966906779645225001812195599556529573887, 24⟩,
  ⟨[2, 16, 16, 128, 256], 20282415043818403625357876920738, 356811933812910084973489666659077264553017344, 356811933812910084973489666731471314725401463, 12⟩,
  ⟨[2, 8, 32, 128, 256], 20282415043818408128957906944426, 1427291291384870821863188056489251031685791744, 1427291291384870821863188056795872162993305599, 24⟩,
  ⟨[2, 4, 64, 128, 256], 20282415043818417136158168318406, 2876883242896382165332376753657002555277836288, 2876883242896382165332376754236170090461789437, 25⟩,
  ⟨[2, 2, 128, 128, 256], 20282415043818435150558791729668, 5753592261220900770518653236040058722884517888, 5753592261220900770518653237193289740014680185, 6⟩,
  ⟨[4, 8, 8, 256, 256], 20282415648281419267269747278356, 11417981541648977162295016886734711120851894272, 11417981541648977162295016886775455182103915949, 6⟩,
  ⟨[2, 8, 16, 256, 256], 20282415648281421519069829399066, 45671926209128608207416588045414049841131028480, 45671926209128608207416588045775305391625762679, 12⟩,
  ⟨[2, 2, 64, 256, 256], 20282415648281435029870221460036, 182732306156759926021763046673393405464670109696, 182732306156759926021763046674549020223009388793, 6⟩,
  ⟨[8, 16, 16, 16, 512], 40564828954268644196405158609464, 340365443670680158640164457547028234240, 340365443670680158640165055694645511799, 4⟩,
  ⟨[8, 8, 16, 32, 512], 40564829029826521433119035228736, 349129874614382380829256739860755920191488, 349129874614382380829256745000296796964863, 12⟩,
  ⟨[4, 16, 16, 32, 512], 40564829029826521433119169446468, 698259416926836416848205942938847378669568, 698259416926836416848205953110040759290877, 12⟩,
  ⟨[4, 8, 32, 32, 512], 40564829029826525936719199470156, 1393796907225621020340481909141940612366336, 1393796907225621020340481946367917698600319, 12⟩,
  ⟨[2, 16, 32, 32, 512], 40564829029826525936719333687890, 2790315408752329690040637423247722257842176, 2790315408752329690040637513323256010806173, 13⟩,
  ⟨[8, 8, 8, 64, 512], 40564829180942273654746974782040, 89202981458736490497437551497616938401529856, 89202981458736490497437551502124936377435283, 4⟩,
  ⟨[4, 8, 16, 64, 512], 40564829180942275906547056902748, 178411407435364315338513296951074338071642112, 178411407435364315338513296996829581293178879, 24⟩,
  ⟨[2, 16, 16, 64, 512], 40564829180942275906547191120482, 356822812212232074759393056539666124892012544, 356822812212232074759393056614031772082951165, 12⟩,
  ⟨[4, 4, 32, 64, 512], 40564829180942280410147154035304, 719199032657845458003224935502545626295435264, 719199032657845458003224935647939153429318653, 12⟩,
  ⟨[2, 8, 32, 64, 512], 40564829180942280410147221144170, 1438398067974065779328811723461366363969290240, 1438398067974065779328811723769959011876001791, 24⟩,
  ⟨[2, 4, 64, 64, 512], 40564829180942289417347482518150, 2854495470482592624486185344655998994127781888, 2854495470482592624486185345234884188664159487, 12⟩,
  ⟨[4, 8, 8, 128, 512], 40564829483173782601603018130068, 11417981546964753607835929532589021361722097664, 11417981546964753607835929532629773953633930751, 12⟩,
  ⟨[4, 4, 16, 128, 512], 40564829483173784853403033141912, 22835984861372357852485312831251966021288853504, 22835984861372357852485312831405273148069825269, 13⟩,
  ⟨[2, 8, 16, 128, 512], 40564829483173784853403100250778, 45671969733377891272770091493359733700357521408, 45671969733377891272770091493720973071784695679, 24⟩,
  ⟨[2, 4, 32, 128, 512], 40564829483173789357003197383334, 91366153163451203788285935948456838229049475072, 91366153163451203788285935949052942600346394111, 24⟩,
  ⟨[2, 2, 64, 128, 512], 40564829483173798364203492311748, 188396869661758567840017051434271125420552224768, 188396869661758567840017051435426748476769425661, 12⟩,
  ⟨[4, 4, 8, 256, 512], 40564830087636800495315037717264, 365375409353999868171480187846960056923152449536, 365375409353999868171480187847141890334604414847, 12⟩,
  ⟨[2, 8, 8, 256, 512], 40564830087636800495315104826130, 730750818707997139600353739346072526263452434432, 730750818707997139600353739346368093690775394047, 12⟩,
  ⟨[2, 4, 16, 256, 512], 40564830087636802747115119837974, 1461501724528262038555760046423624023520669859840, 1461501724528262038555760046424285509019543461887, 24⟩,
  ⟨[2, 2, 32, 256, 512], 40564830087636807250715250524964, 2923048050376774761332786111870020439921844551680, 2923048050376774761332786111871194772817677048317, 12⟩,
  ⟨[4, 4, 4, 512, 512], 40564831296562835156839170049036, 5846006549323616865111675236945215945387240587264, 5846006549323616865111675236945369067791772060309, 2⟩,
  ⟨[2, 4, 8, 512, 512], 40564831296562836282739211109390, 11692013098732304322270613796692015897407370821632, 11692013098732304322270613796692948143648819945375, 12⟩,
  ⟨[2, 2, 16, 512, 512], 40564831296562838534539259675668, 23384026371519018555413508030579808029110140141568, 23384026371519018555413508030581060030957605395357, 6⟩,
  ⟨[8, 8, 16, 16, 1024], 81129657832979406652495739487280, 348789426094007109861392888997596234776576, 348789426094007109861392894099755398530797, 6⟩,
  ⟨[4, 16, 16, 16, 1024], 81129657832979406652495873705012, 696898370530911556862767159535933558095872, 696898370530911556862767168579005051439787, 4⟩,
  ⟨[8, 8, 8, 32, 1024], 81129657908537281637409668203576, 89203661358856375295091096257357381231443968, 89203661358856375295091096261935758395704765, 4⟩,
  ⟨[4, 8, 16, 32, 1024], 81129657908537283889209750324284, 179801119458774744849118158037609634383003648, 179801119458774744849118158084421160415465471, 24⟩,
  ⟨[2, 16, 16, 32, 1024], 81129657908537283889209884542018, 359599516326312161969744542171471957710602240, 359599516326312161969744542261600265876411325, 12⟩,
  ⟨[2, 8, 32, 32, 1024], 81129657908537288392809914565706, 1427250414964908085075746036375770088272297984, 1427250414964908085075746036682109526171588541, 12⟩,
  ⟨[4, 8, 8, 64, 1024], 81129658059653036110837689877588, 11417986986830164141614712538087243525138677760, 11417986986830164141614712538127991454828989887, 12⟩,
  ⟨[4, 4, 16, 64, 1024], 81129658059653038362637704889432, 22841538270924220098476488154371081110275751936, 22841538270924220098476488154524380107366861483, 12⟩,
  ⟨[2, 8, 16, 64, 1024], 81129658059653038362637771998298, 45683087428225746453618564776387209960924119040, 45683087428225746453618564776750705659665651709, 24⟩,
  ⟨[2, 4, 32, 64, 1024], 81129658059653042866237869130854, 94198347721272618085550758432563205611005673472, 94198347721272618085550758433161581867321204223, 24⟩,
  ⟨[2, 2, 64, 64, 1024], 81129658059653051873438164059268, 182687704836504129387851171135041221910065053696, 182687704836504129387851171136196817462955809007, 6⟩,
  ⟨[4, 4, 8, 128, 1024], 81129658361884545057693666116752, 365375431116114126073541064083372173957938544640, 365375431116114126073541064083554015886221053791, 12⟩,
  ⟨[2, 8, 8, 128, 1024], 81129658361884545057693733225618, 730750862221594589840916651382753229960468496384, 730750862221594589840916651383049060483124106989, 12⟩,
  ⟨[2, 4, 16, 128, 1024], 81129658361884547309493748237462, 1461523938086756367246809276883396715680089767936, 1461523938086756367246809276884058474111072935935, 24⟩,
  ⟨[2, 2, 32, 128, 1024], 81129658361884551813093878924452, 2928712265602771508617346243866882691669988212736, 2928712265602771508617346243868057313172121917951, 12⟩,
  ⟨[2, 4, 8, 256, 1024], 81129658966347562951405752812814, 11692013185802066643646003808617948075263478726656, 11692013185802066643646003808618880338590457274303, 25⟩,
  ⟨[2, 2, 16, 256, 1024], 81129658966347565203205801379092, 23384070798954987532985648681699482893710964817920, 23384070798954987532985648681700734913684939086783, 12⟩,
  ⟨[2, 4, 4, 512, 1024], 81129660175273597612929885144586, 46768052394673989937950830487324444385948660137984, 46768052394673989937950830487325273049433056747295, 12⟩,
  ⟨[2, 2, 8, 512, 1024], 81129660175273598738829892650508, 93536104963572510200096548039104487481869483376640, 93536104963572510200096548039106036721294242488095, 12⟩,
  ⟨[2, 2, 4, 1024, 1024], 81129662593125669187778198374408, 187072209578525735486522513759411116146150676103168, 187072209578525735486522513759413277874007809990159, 6⟩,
  ⟨[8, 8, 8, 16, 2048], 162259315590400929312877087557672, 89551429938032075239162233722419101934026752, 89551429938032075239162233727490461891823325, 4⟩,
  ⟨[4, 8, 16, 16, 2048], 162259315590400931564677169678380, 179103200159713933824218898973760299280105472, 179103200159713933824218899019410523154288637, 12⟩,
  ⟨[2, 16, 16, 16, 2048], 162259315590400931564677303896114, 356811923262167939032797061150732960340639744, 356811923262167939032797061222845531174212407, 4⟩,
  ⟨[4, 8, 8, 32, 2048], 162259315665958806549591098394676, 11419376018788832093805032714183800547413327872, 11419376018788832093805032714225670854317968877, 12⟩,
  ⟨[2, 8, 16, 32, 2048], 162259315665958808801391180515386, 47101961452626311175759703753678530888907882496, 47101961452626311175759703754057808732138510335, 24⟩,
  ⟨[4, 4, 8, 64, 2048], 162259315817074561023019052959824, 365380989963549784160023987012179570874816397312, 365380989963549784160023987012361549560450912253, 12⟩,
  ⟨[2, 8, 8, 64, 2048], 162259315817074561023019120068690, 730761969038725986676347559280702309845784592384, 730761969038725986676347559280997864482595149535, 12⟩,
  ⟨[2, 4, 16, 64, 2048], 162259315817074563274819135080534, 1464356143606703639262901442068821392825822216192, 1464356143606703639262901442069483030724958232575, 24⟩,
  ⟨[2, 2, 32, 64, 2048], 162259315817074567778419265767524, 3105690979330869466280833318652413384855599972352, 3105690979330869466280833318653588120674243713511, 12⟩,
  ⟨[2, 4, 8, 128, 2048], 162259316119306069969875096307854, 11692035442953915341786186831418323841764548411392, 11692035442953915341786186831419256379131852496895, 24⟩,
  ⟨[2, 2, 16, 128, 2048], 162259316119306072221675144874132, 23389735188075949462828428315636579610209554530304, 23389735188075949462828428315637831918774813465591, 12⟩,
  ⟨[2, 2, 8, 256, 2048], 162259316723769087863587149449484, 93536149390710774939338458922608587083467204853760, 93536149390710774939338458922610136340990571585343, 12⟩,
  ⟨[2, 2, 4, 512, 2048], 162259317932695122525111281781256, 187072209752665293869775264519212297130327570120704, 187072209752665293869775264519214458859301667610143, 12⟩,
  ⟨[2, 2, 2, 1024, 2048], 162259320350547193537009608035334, 374144419156881350551166088825031682701590565748736, 374144419156881350551166088825033412083883471543311, 4⟩,
  ⟨[8, 8, 8, 8, 4096], 324518631067465040518882942521376, 89202981458736490458600809542496976164093952, 89202981458736490458600809547004974139966611, 1⟩,
  ⟨[4, 8, 8, 16, 4096], 324518631105243979137239947939876, 11596735959856558550875311782459072827835285504, 11596735959856558550875311782509402286442156027, 12⟩,
  ⟨[4, 4, 16, 16, 4096], 324518631105243981389039962951720, 22836660004262764856985875583809150409454387200, 22836660004262764856985875583962449406544841387, 6⟩,
  ⟨[2, 8, 16, 16, 4096], 324518631105243981389040030060586, 46028738483467923165674492620442571815128137728, 46028738483467923165674492620803829569001887607, 12⟩,
  ⟨[4, 4, 8, 32, 4096], 324518631180801856373953891668016, 366090427002736638069514358056602611857980653568, 366090427002736638069514358056784526951156027259, 12⟩,
  ⟨[2, 8, 8, 32, 4096], 324518631180801856373953958776882, 732178067084746672178830341353634539290092371968, 732178067084746672178830341353948196984462514167, 12⟩,
  ⟨[2, 4, 16, 32, 4096], 324518631180801858625753973788726, 1552848278718554194785349714499457676325320392704, 1552848278718554194785349714500137653030738731007, 24⟩,
  ⟨[2, 2, 32, 32, 4096], 324518631180801863129354104475716, 2923003277557196718225862665585283768367525658624, 2923003277557196718225862665586458082077300496847, 6⟩,
  ⟨[4, 4, 4, 64, 4096], 324518631331917609721481872281676, 5846012124532508181398868284634064960738872524800, 5846012124532508181398868284634218224551590890155, 4⟩,
  ⟨[2, 4, 8, 64, 4096], 324518631331917610847381913342030, 11694878749987327499001920209787837221348285874176, 11694878749987327499001920209788771891336638898175, 24⟩,
  ⟨[2, 2, 16, 64, 4096], 324518631331917613099181961908308, 23566713913034607988918552064711680311147462918144, 23566713913034607988918552064712934986036237310959, 12⟩,
  ⟨[2, 4, 4, 128, 4096], 324518631634149118668337915629706, 46768074717234452371693330104602454402530304589824, 46768074717234452371693330104603283357080511061887, 12⟩,
  ⟨[2, 2, 8, 128, 4096], 324518631634149119794237923135628, 93541813823733380785715191291171315804159764070400, 93541813823733380785715191291172865350619038228351, 12⟩,
  ⟨[2, 2, 4, 256, 4096], 324518632238612136562049968771336, 187072254267277271242066568115241585009682322292736, 187072254267277271242066568115243746756807056432703, 12⟩,
  ⟨[2, 2, 2, 512, 4096], 324518633447538171786524121633286, 374144419331190930698854514316213782992557881425920, 374144419331190930698854514316215512375967721987103, 4⟩,
  ⟨[4, 8, 8, 8, 8192], 649037262097151140167608663285788, 11507190647524406117924772969429488308913700864, 11507190647524406117924772969470236237756370357, 4⟩,
  ⟨[4, 4, 8, 16, 8192], 649037262134930078785965601595424, 388389807301610520912755463823285495688452898816, 388389807301610520912755463823476527069898215413, 12⟩,
  ⟨[2, 8, 8, 16, 8192], 649037262134930078785965668704290, 776423148747211710449663698406184375701081161728, 776423148747211710449663698406552369510467246061, 12⟩,
  ⟨[2, 4, 16, 16, 8192], 649037262134930081037765683716134, 1461859245855100370090892371968601391209411248128, 1461859245855100370090892371969262913134029447165, 12⟩,
  ⟨[2, 4, 8, 32, 8192], 649037262210487956022679612432430, 11784785733346585551330737469563960858386972540928, 11784785733346585551330737469564894747140135329789, 24⟩,
  ⟨[2, 2, 16, 32, 8192], 649037262210487958274479660998708, 26307032448746398352036005366494160166915099590656, 26307032448746398352036005366495415548873904495581, 12⟩,
  ⟨[2, 4, 4, 64, 8192], 649037262361603709370207593046090, 46770912590384515961841171157311379316243685179392, 46770912590384515961841171157312210402652515737597, 12⟩,
  ⟨[2, 2, 8, 64, 8192], 649037262361603710496107600552012, 93718803878331017336728523528592514872673956790272, 93718803878331017336728523528594066790934497992701, 12⟩,
  ⟨[2, 2, 4, 128, 8192], 649037262663835218317063602839688, 187077941196542668144319958192119920279363885465600, 187077941196542668144319958192122082317036848946813, 12⟩,
  ⟨[2, 2, 2, 256, 8192], 649037263268298235647825669005574, 374144464019538401916670340186676696836239729360896, 374144464019538401916670340186678426237798222666813, 4⟩,
  ⟨[4, 4, 8, 8, 16384], 1298074524156523339465060037705752, 376800708306391676460105812342224928748664258560, 376800708306391676460105812342411477320271400937, 6⟩,
  ⟨[2, 8, 8, 8, 16384], 1298074524156523339465060104814618, 730851520467988573946965913585966437585391714304, 730851520467988573946965913586261992220812908249, 4⟩,
  ⟨[2, 4, 8, 16, 16384], 1298074524194302278083417043124254, 13199403745961258926561672032226491332661675556864, 13199403745961258926561672032227499980579812679673, 24⟩,
  ⟨[2, 2, 16, 16, 16384], 1298074524194302280335217091690532, 23384431095199457512885370831345416086308513644544, 23384431095199457512885370831346668143835929910201, 6⟩,
  ⟨[2, 2, 8, 32, 16384], 1298074524269860155320131020406828, 96460595244785019612373950122486986534899477905408, 96460595244785019612373950122488557261957827141625, 12⟩,
  ⟨[2, 2, 4, 64, 16384], 1298074524420975908667659001020488, 187257835406201842804446016522656183315044769988608, 187257835406201842804446016522658347749726096465657, 12⟩,
  ⟨[2, 2, 2, 128, 16384], 1298074524723207417051565023838342, 374150195049717566491536974926401068957548779929600, 374150195049717566491536974926402798649593091333241, 4⟩,
  ⟨[4, 4, 4, 8, 32768], 2596149048275267736934062879703060, 6212273988464278627291321967775108767997952524288, 6212273988464278627291321967775299623425325141969, 4⟩]

set_option maxRecDepth 20000 in
noncomputable def c3 : List Entry := [
  ⟨[2, 4, 8, 8, 32768], 2596149048275267738059962920763414, 12438731250874822730900660652371621893913708593152, 12438731250874822730900660652372557197877922766833, 12⟩,
  ⟨[2, 4, 4, 16, 32768], 2596149048313046675552419885121562, 48256493332119621293476574627310698869344998260736, 48256493332119621293476574627311540688432572407793, 12⟩,
  ⟨[2, 2, 8, 16, 32768], 2596149048313046676678319892627484, 116973474368987118706849340055410816453196908593152, 116973474368987118706849340055412393696029883506673, 12⟩,
  ⟨[2, 2, 4, 32, 32768], 2596149048388604552789133862404136, 190097261063045855497974695699932431457522596970496, 190097261063045855497974695699934615103008522903537, 12⟩,
  ⟨[2, 2, 2, 64, 32768], 2596149048539720306699611863547974, 374335670347533745684205127495274685380194019049472, 374335670347533745684205127495276417467249533656305, 4⟩,
  ⟨[2, 4, 4, 8, 65536], 5192298096512756534123868645818386, 58996710625693557643425308833164330957517214449664, 58996710625693557643425308833165481592037635530721, 12⟩,
  ⟨[2, 2, 8, 8, 65536], 5192298096512756535249768653324308, 94506633220217839484155463753067769950719950454784, 94506633220217839484155463753069327035106741723105, 6⟩,
  ⟨[2, 2, 4, 16, 65536], 5192298096550535472742225617682456, 212260276859230353510988289376528916682842077921280, 212260276859230353510988289376531181958270273200097, 12⟩,
  ⟨[2, 2, 2, 32, 65536], 5192298096626093349415989607989286, 377341453988372497193713877746935322137416083439616, 377341453988372497193713877746937073404352432971233, 4⟩,
  ⟨[2, 2, 4, 8, 131072], 10384596192987734128503480144494608, 297780958606171469584000784665942665254896255631360, 297780958606171469584000784665944970534955515912129, 12⟩,
  ⟨[2, 2, 2, 16, 131072], 10384596193025513066558887129382934, 401912950265998302506013328996977830405381449318400, 401912950265998302506013328996979662807479835697089, 4⟩,
  ⟨[2, 2, 4, 4, 262144], 20769192385918799847953524706246668, 274762307818209748622292748550661207695315318079488, 274762307818209748622292748550663509034724904411009, 6⟩,
  ⟨[2, 2, 2, 8, 262144], 20769192385937689316699753188425742, 502756563241830603862067582454401358761640794783744, 502756563241830603862067582454403515985862305259393, 4⟩,
  ⟨[2, 2, 2, 4, 524288], 41538384771818710224909020814639114, 701520785918833400737768719703815849434847620628480, 701520785918833400737768719703818119249059815366401, 4⟩,
  ⟨[2, 2, 2, 2, 1048576], 83076769543609086245291323821129736, 561216628735066720590214975763052679547878096502784, 561216628735066720590214975763054841275699234348545, 1⟩,
  ⟨[16, 16, 16, 16, 16, 16], 21267655538463388703883282656129974368, 6277101735386680763835789423207666416102355444464034512896, 6277101735386680763835872499957402975705595209024630956579, 0⟩,
  ⟨[8, 16, 16, 16, 16, 32], 42535309809275799390173498244981588072, 1645523388817974144805496797220413506375772820652255645725097984, 1645523388817974144805497137752015747131454236545595261375768439, -5⟩,
  ⟨[8, 8, 16, 16, 32, 32], 42535311076926701849884824997682217072, 13803495984627905211566090173861067639849517330237151320900177359798272, 13803495984627905211566090174210537796846077951036515639064041817630719, -16⟩,
  ⟨[8, 8, 8, 32, 32, 32], 42535311076926777407759809911610933368, 55213970774349618707916171297898391365542275711728975675205724852453376, 55213970774349618707916171387102052724408792211664472857675647240512957, -3⟩,
  ⟨[8, 8, 16, 16, 16, 64], 85070618350900620762753929422550597760, 13803494339135902479199573111832038133293044370962997021085535012126720, 13803494339135902479199573112180828307098081524581911143874303641732863, -10⟩,
  ⟨[4, 16, 16, 16, 16, 64], 85070618350900620762753929422684815492, 27606985387268965882233752375346999406480112755158233887461335329931264, 27606985387268965882233752376043899106239020096948827450147901973080747, -6⟩,
  ⟨[8, 8, 8, 16, 32, 64], 85070619618551523222463004375303323784, 14474066368691245957623945974511174156992344304227817331353891822070940041216, 14474066368691245957623945974511263709103677837683195367439839589134379698175, -20⟩,
  ⟨[4, 8, 16, 16, 32, 64], 85070619618551523222465256175385444492, 28948132737382492128670111961918059034874649329023427509621335678617911296000, 28948132737382492128670111961918239538678526712013300703393396085659214540799, -59⟩,
  ⟨[2, 16, 16, 16, 32, 64], 85070619618551523222465256175519662226, 57896265474751819994898511158061751535526100113047397835782886534516140146688, 57896265474751819994898511158062111145934206295569153788673757489418436793343, -20⟩,
  ⟨[4, 8, 8, 32, 32, 64], 85070619618551598780340241089314160788, 115792972660861748878171554744435982094536428959291423337994437338822306955264, 115792972660861748878171554744447401476000732583477333352943572756877958082047, -31⟩,
  ⟨[2, 8, 16, 32, 32, 64], 85070619618551598780342492889396281498, 231588153881396969019890161628983781362374643619989000061312566586806804414464, 231588153881396969019890161629030894487813822332660121879423915329869441914879, -62⟩,
  ⟨[8, 8, 8, 8, 64, 64], 85070622153853290362947039523967598752, 237142198758023620883619211600331427068540283842297206899580413316804515442196480, 237142198758023620883619211600331427157743265301033697397017967124772461033325715, -3⟩,
  ⟨[4, 8, 8, 16, 64, 64], 85070622153853328141885657880973017252, 474284398399470774156480817096090578414298270545309706144802069730434319755771904, 474284398399470774156480817096090590011039674919759634769327649881518617365237759, -30⟩,
  ⟨[4, 4, 16, 16, 64, 64], 85070622153853328141887909680988029096, 948568796798941337689181741475248164912211299885532792586624335110774327689084928, 948568796798941337689181741475248187754446490447931655331508645144578375109192363, -17⟩,
  ⟨[2, 8, 16, 16, 64, 64], 85070622153853328141887909681055137962, 1897137593597882886002745978002725960212337020292197982958734349302827985636687872, 1897137593597882886002745978002726006252236765395232538044927809882085194142308351, -30⟩,
  ⟨[4, 4, 8, 32, 64, 64], 85070622153853403699762894594916745392, 3794738348485326777671439343489052035808321400377478163334953076870333423882862592, 3794738348485326777671439343489052401904329033938170845677032073955545737653055487, -31⟩,
  ⟨[2, 8, 8, 32, 64, 64], 85070622153853403699762894594983854258, 7589476696970653555342476929569400871657035110151100024886726277438794812243312640, 7589476696970653555342476929569401603846252567507685781742609856094053705864108031, -30⟩,
  ⟨[2, 4, 16, 32, 64, 64], 85070622153853403699765146394998866102, 15178953401008695369795679060324672506560156908389656641004373041297060001692516352, 15178953401008695369795679060324674062262941901415344681687266064700986176281501695, -61⟩,
  ⟨[2, 2, 32, 32, 64, 64], 85070622153853403699769649995129553092, 30357906802017387369597221208541876691462947870105561076561526058779631370083762176, 30357906802017387369597221208541879797153930093707453206600933916342589390561941999, -16⟩,
  ⟨[4, 4, 4, 64, 64, 64], 85070622153853554815516242122897359052, 60708402882054033466233988057304985813365043728249228965018846067825735906648653824, 60708402882054033466233988057304991659377168260757410366363020375227482346218465963, -3⟩,
  ⟨[2, 4, 8, 64, 64, 64], 85070622153853554815517368022938419406, 121416805764108068617464642823856758848823729802327698766459362756369293256094121984, 121416805764108068617464642823856770543702479789655278900514570829841833432177631231, -20⟩,
  ⟨[2, 2, 16, 64, 64, 64], 85070622153853554815519619822986985684, 242833611542350910383159813014269843447054601822341958799681791306199968008634368000, 242833611542350910383159813014269867013768514856950028870155191505891720473089350639, -10⟩,
  ⟨[8, 8, 8, 16, 16, 128], 170141235434150263507912539977874931896, 14474024958157221222999842618656405507530483946130604938578904913094226477056, 14474024958157221222999842618656495059300704345171967678587014372456090257149, -10⟩,
  ⟨[4, 8, 16, 16, 16, 128], 170141235434150263507914791777957052604, 28948049916316087950556431757527141275921640862631011247079586378880982712320, 28948049916316087950556431757527320379127200565382515719422541497196173021183, -20⟩,
  ⟨[2, 16, 16, 16, 16, 128], 170141235434150263507914791778091270338, 57896044618658110573567139873595447262274815278707162402103050053153554694144, 57896044618658110573567139873595804074208711270612474849924755618396360438647, -5⟩,
  ⟨[8, 8, 8, 8, 32, 128], 170141236701801128188685248373704360128, 237142198813237539005011765218284403598685914757870099285525814095810991147188224, 237142198813237539005011765218284403687889576781502731750509117990345824661816831, -5⟩,
  ⟨[4, 8, 8, 16, 32, 128], 170141236701801165967623866730709778628, 474400189715715767489789857008869877416627752352399181730971493136033212178366464, 474400189715715767489789857008869889014759550479903392841471017622492039081873407, -61⟩,
  ⟨[2, 8, 16, 16, 32, 128], 170141236701801165967626118530791899338, 1897369174463532541319845237795648179083825545620385505061252230230393836275761152, 1897369174463532541319845237795648226542642871100716831450533874844524145025185791, -62⟩,
  ⟨[2, 8, 8, 32, 32, 128], 170141236701801241525501103444720615634, 7588550417237572022407778827751402108708667093500249003973746496285077788736618496, 7588550417237572022407778827751402840886780456649646627702528386574286584459261951, -27⟩,
  ⟨[4, 8, 8, 8, 64, 128], 170141239237102933108107901879374053596, 7770675568903799710632889512576856820850678798835170682889335876011080277371910094848, 7770675568903799710632889512576856820862185989488676777607850801779618744309602766335, -20⟩,
  ⟨[4, 4, 8, 16, 64, 128], 170141239237102970887046520236312363232, 15541351601004225923567014869484130436831716636045305845888268796318096172758647963648, 15541351601004225923567014869484130437220112018539869016854415351596815976913042395135, -62⟩,
  ⟨[2, 8, 8, 16, 64, 128], 170141239237102970887046520236379472098, 31082703202008451846923392350387282434353516824176060373773042364763121481360500326400, 31082703202008451846923392350387282435129951123307180438998854986794910541253907011583, -63⟩,
  ⟨[2, 4, 16, 16, 64, 128], 170141239237102970887048772036394483942, 62165406404009836278838413354000639572926277073039407211911515600493146673286207242240, 62165406404009836278838413354000639574391013115037104916929370329896778375434250223615, -61⟩,
  ⟨[2, 4, 8, 32, 64, 128], 170141239237103046444923756950323200238, 124452233318911547210076171387923953251156124473238895648100795884063528425835697537024, 124452233318911547210076171387923953262943798153226299641119292832453178511010746073087, -123⟩,
  ⟨[2, 2, 16, 32, 64, 128], 170141239237103046444926008750371766516, 248904470343381971660358851513769447798161042508932245507791515966328021285656007278592, 248904470343381971660358851513769447824656471653300638485502924462018050066730553170943, -62⟩,
  ⟨[2, 4, 4, 64, 64, 128], 170141239237103197560677104478303813898, 497808903632843074424797162516531490841371512491897554332216399216019950974161211359232, 497808903632843074424797162516531490888142447383149557881444866237801782709810114068479, -31⟩,
  ⟨[2, 2, 8, 64, 64, 128], 170141239237103197560678230378311319820, 995617807265700283676662349264535485209391205601909025885619280334569996362328167153664, 995617807265700283676662349264535485303115718471239494358298986993999256326274903433215, -30⟩,
  ⟨[4, 4, 8, 8, 128, 128], 170141244307706542946953208890646331672, 7957171782556614544042522417832830441345105553652510981826223291018091262150000022388736, 7957171782556614544042522417832830441345482354382600762061465334015811450761813457489919, -16⟩,
  ⟨[2, 8, 8, 8, 128, 128], 170141244307706542946953208890713440538, 15914343565113229088078304852212307952543755528625984036722543211930071171878120935391232, 15914343565113229088078304852212307952544486380190008168427229254497179321143834665768701, -10⟩,
  ⟨[2, 4, 8, 16, 128, 128], 170141244307706580725891827247651750174, 31828687137637151887358326184868941059119717547360792927101997539821108990839178359996416, 31828687137637151887358326184868941059132916951150326313318806781760397759337744809549823, -60⟩,
  ⟨[2, 2, 16, 16, 128, 128], 170141244307706580725894079047700316452, 63657374275274077618265400892710183199190816430735011189193776719912359919497335556538368, 63657374275274077618265400892710183199214206570820992149478231564478719792174999159274495, -16⟩,
  ⟨[2, 2, 8, 32, 128, 128], 170141244307706656283769063961629032748, 127315719855351719412737607018290934781690952115980103592365439907187114940252373532016640, 127315719855351719412737607018290934781787418420259444206647718496557814512110363162935295, -30⟩,
  ⟨[2, 2, 4, 64, 128, 128], 170141244307706807399522411489609646408, 256618789987449907352231160091365399484306237639302178641123602915960958567591447214686208, 256618789987449907352231160091365399484493501184025822380011693920592713901779148573245181, -31⟩,
  ⟨[2, 2, 2, 128, 128, 128], 170141244307707109631030795395632464262, 509258994083621521567111422205191713646310169391551554463581122733224367720655150022393856, 509258994083621521567111422205191713646684319586601272030072659710588729109574344874491001, -3⟩,
  ⟨[8, 8, 8, 8, 16, 256], 340282469600649511219295646331682423088, 237156672769178232755165416573319995269173197843383066759687289077328376590499840, 237156672769178232755165416573319995358724628446029179510225157537112639501649663, -5⟩,
  ⟨[4, 8, 8, 16, 16, 256], 340282469600649548998234264688687841588, 474313345552159958409662801404014124339909952305569241250718358023623924892303360, 474313345552159958409662801404014135937343150733596865235791686676790398578028543, -30⟩,
  ⟨[2, 8, 16, 16, 16, 256], 340282469600649548998236516488769962298, 1897195486108807205987253836185632661162240746057874876552338548236223236557242368, 1897195486108807205987253836185632707190979229528399261263663698668847176936879991, -20⟩,
  ⟨[4, 8, 8, 8, 32, 256], 340282470868300413679006973084517269820, 7770675684695060734965026503296776255960761378842585946133909907579630212701585670144, 7770675684695060734965026503296776255972269963286686771496158206115096901692993990141, -21⟩,
  ⟨[2, 8, 8, 16, 32, 256], 340282470868300451457945591441522688322, 31090291057556100579210362427473536469319874660492100987848003874217059770375151288320, 31090291057556100579210362427473536470097727844571206659332275700498980847883017189375, -61⟩,
  ⟨[4, 4, 8, 8, 64, 256], 340282473403602218598429626590119854424, 7957171783019755514966753134646807489165186113673540296914183982695202557827142331138048, 7957171783019755514966753134646807489165562914387313145274888112087872060002652552327167, -31⟩,
  ⟨[2, 8, 8, 8, 64, 256], 340282473403602218598429626590186963290, 15914343566039509263086493738440905106894849440787858308434377514720217255772919873667072, 15914343566039509263086493738440905106895580292308369507566492209414053213428799908271871, -20⟩,
  ⟨[2, 4, 8, 16, 64, 256], 340282473403602256377368244947125272926, 31828808548885238480782633228252056457286979584962283468361491408554142749349401889603584, 31828808548885238480782633228252056457300181843307213578983039793893192380375815967211519, -119⟩,
  ⟨[2, 2, 16, 16, 64, 256], 340282473403602256377370496747173839204, 63657617094065123037720170689001455388921371556178011533700550250806737543846890280321024, 63657617094065123037720170689001455388944938674988951155108115794156240054766703257517055, -30⟩,
  ⟨[2, 2, 8, 32, 64, 256], 340282473403602331935245481661102555500, 128309395027073075377299245946223216538945709309489746861462080974274646969563899427291136, 128309395027073075377299245946223216539042352592673357762720775408078958271280196231823359, -61⟩,
  ⟨[2, 2, 4, 64, 64, 256], 340282473403602483050998829189083169160, 254631439710703000647404834613405130374986559555012470187931284984047208241845464454922240, 254631439710703000647404834613405130375173817390506103331467631569094408542514398144757503, -31⟩,
  ⟨[2, 4, 8, 8, 128, 256], 340282478474205828437274933601459241366, 2037035976341897288831807630950306947085172533375297223275418641088640611182306381612974080, 2037035976341897288831807630950306947085184972128979559611376478157349981719840150719037439, -61⟩,
  ⟨[2, 2, 8, 16, 128, 256], 340282478474205866216213551958431105436, 8148144876716855524831158279476442075579009382253246624347745004481726251149555589430902784, 8148144876716855524831158279476442075579126355772260886690485878593667331062793668009099263, -61⟩,
  ⟨[2, 2, 2, 64, 128, 256], 340282478474206092889843573250402025926, 33105813201326677194999539415507922315996220467837529845981580150446185898495221993568206848, 33105813201326677194999539415507922315996594803575040952180651525568268525654234556576038141, -21⟩,
  ⟨[2, 2, 8, 8, 256, 256], 340282488615413048114965547624104460820, 130370302485436752296025492685241790172230613922036651348570463532089778533368806166237282304, 130370302485436752296025492685241790172230708428714473099398122029860141186670437048248369151, -16⟩,
  ⟨[8, 8, 8, 8, 8, 512], 680564937299822630970083432376890819112, 237142198758023620883619211576386184242510770430448034600356832322761716658077696, 237142198758023620883619211576386184331713751889184525097794383824886653035512979, -1⟩,
  ⟨[4, 8, 8, 8, 16, 512], 680564937933648082199939095753308242476, 7771149867774443489010079782006352504790746697492570815655576929801573940735095341056, 7771149867774443489010079782006352504802432642558304284134632742364290098770960764927, -20⟩,
  ⟨[4, 4, 8, 16, 16, 512], 680564937933648119978877714110246552112, 15542299735548887085650967153835471020895872656878880811726924094829973163239358332928, 15542299735548887085650967153835471021284263161101465579959377956502131153656175972351, -30⟩,
  ⟨[2, 8, 8, 16, 16, 512], 680564937933648119978877714110313660978, 31084599413201743356125011645111775964664431156895772739316631359644829588527159181312, 31084599413201743356125011645111775965441211117619589675089959381635841867585483167743, -30⟩,
  ⟨[2, 4, 16, 16, 16, 512], 680564937933648119978879965910328672822, 62165404609119402926644264672927204374203274177999485212671182443698375600103260946432, 62165404609119402926644264672927204375665133423939741853174861688715015429308044730367, -20⟩,
  ⟨[4, 4, 8, 8, 32, 512], 680564939201298984659650422506075980344, 7957175576947558492212171289560985021261565515598207219186145267759360701234082301870080, 7957175576947558492212171289560985021261943029931067618300455239078920722273151246192639, -30⟩,
  ⟨[2, 8, 8, 8, 32, 512], 680564939201298984659650422506143089210, 15914351153663532861156964012996353208919725529502878983888541656999382402750343112818688, 15914351153663532861156964012996353208920457808271766278060200398366699882104970176550911, -20⟩,
  ⟨[2, 4, 8, 16, 32, 512], 680564939201299022438589040863081398846, 31953033116661096564817919357057703345154832051157954166359069029389276064258975932088320, 31953033116661096564817919357057703345168124226144918416809670450643024798809670272671743, -120⟩,
  ⟨[2, 2, 16, 16, 32, 512], 680564939201299022438591292663129965124, 63906035878657583745587210158978386950179142250824668291417343178823163775688929263484928, 63906035878657583745587210158978386950205449685383726550780541779030209607251456835902461, -31⟩,
  ⟨[2, 2, 8, 32, 32, 512], 680564939201299097996466277577058681420, 127314778875110440364158621251673042812173527120844398419757632498693983903691868458713088, 127314778875110440364158621251673042812269987716266303412513726584507699350487265157505023, -30⟩,
  ⟨[4, 4, 4, 8, 64, 512], 680564941736600789579071950111704613460, 1018518048876109093547039378154392538992705627655650678874061746348696046232730235324858368, 1018518048876109093547039378154392538992711839935219796573619892122976512764885663453859839, -20⟩,
  ⟨[2, 4, 8, 8, 64, 512], 680564941736600789579073076011745673814, 2037036097752218187977507291031831499243428156789075590007400588652233097609048151067459584, 2037036097752218187977507291031831499243440595531482419533013725217348110165122906854973439, -60⟩,
  ⟨[2, 4, 4, 16, 64, 512], 680564941736600827358010568468710031962, 4074569275907236443625525737353667676295071902609601685333755847403779651946545663570870272, 4074569275907236443625525737353667676295120159108634301594555040105224712184543180926935039, -60⟩,
  ⟨[2, 2, 8, 16, 64, 512], 680564941736600827358011694368717537884, 8149138794644379068617680483403087079101789440747451120742762186546003028729709272676433920, 8149138794644379068617680483403087079101906596920909445865140531726186723523644447220817919, -61⟩,
  ⟨[2, 2, 4, 32, 64, 512], 680564941736600902915887805182687314536, 16550917307780690354544556034627674484715137810612405801232367434461748954175794032500801536, 16550917307780690354544556034627674484715328090644975620324786640208434686978241644262318079, -60⟩,
  ⟨[2, 2, 2, 64, 64, 512], 680564941736601054031641715660688458374, 32592579506689561845888104976590939858722264090130623219065425244910243428925549595888451584, 32592579506689561845888104976590939858722638425801145232594829313179335570791649157693299967, -10⟩,
  ⟨[2, 4, 4, 8, 128, 512], 680564946807204399417917257123044000402, 65185151728378190348258274627852453961099183103294310276049661611745113378140709429614477312, 65185151728378190348258274627852453961099242100027302171348042293288580366899047467935719423, -61⟩,
  ⟨[2, 2, 8, 8, 128, 512], 680564946807204399417918383023051506324, 130370303456741559309087240706403899727860050398129152071525162280533530440829202212849713152, 130370303456741559309087240706403899727860144910471581069541081039325903240692412952032043007, -30⟩,
  ⟨[2, 2, 4, 16, 128, 512], 680564946807204437196855875480015864472, 260742594263833965239127198361574141210608335951826152938598974176867760744104674131200442368, 260742594263833965239127198361574141210608548217834630451832970014925230548985564003217432575, -60⟩,
  ⟨[2, 2, 2, 32, 128, 512], 680564946807204512754732549244006171302, 521990472821049844283904717383593511875531482602331458042781548750819043101766033761726627840, 521990472821049844283904717383593511875531859949561513901482461795013872706566795682647629311, -20⟩,
  ⟨[2, 2, 4, 8, 256, 512], 680564956948411619095607871145689219856, 1042962421826014700790528227942519747478556235623118130883156185459015455782057891311594242048, 1042962421826014700790528227942519747478556533404121600200977127414367234801434221921568743423, -62⟩,
  ⟨[2, 2, 2, 16, 256, 512], 680564956948411656874545926552674108182, 2085928822237742815988117662818431815671608151200899511608822927246547774603738088368557260800, 2085928822237742815988117662818431815671608553113894640689594661997808649240212872242404450303, -20⟩,
  ⟨[2, 2, 4, 4, 512, 512], 680564977230826039561519790012544058380, 4171849679533086792036729748143635779157656370020165860536849748087896215491321910327007772672, 4171849679533086792036729748143635779157656644782473853056318712302910047465896690127442059167, -16⟩,
  ⟨[2, 2, 2, 8, 512, 512], 680564977230826058450988536241026237454, 8343699362951392797425524822849388054146126787395779096662776020523896505121317962971233648640, 8343699362951392797425524822849388054146127290152342512973173909382703120036645502669359456159, -10⟩,
  ⟨[4, 8, 8, 8, 8, 1024], 1361129873965819772931370331220142457892, 7770912711102612944749238617346464546202180528598686667702617620659167450204773285888, 7770912711102612944749238617346464546213687719246875688178675402997135249969162620351, -5⟩,
  ⟨[4, 4, 8, 8, 16, 1024], 1361129874599645224161225994596492772392, 7972713607978820667155675984506392069977976756524322910769345257585452403928313330925568, 7972713607978820667155675984506392069978376571630605664146366390854899551116523056599039, -30⟩]

set_option maxRecDepth 20000 in
noncomputable def c4 : List Entry := [
  ⟨[2, 8, 8, 8, 16, 1024], 1361129874599645224161225994596559881258, 15945426267403318367079273788608233265309545205421412597481664822390300257201426681298944, 15945426267403318367079273788608233265310321728923513202765695665724976411658035620943869, -20⟩,
  ⟨[2, 4, 8, 16, 16, 1024], 1361129874599645261940164612953498190894, 31890854431944675812160922897502367843308660697540139521065842328262162663552521317908480, 31890854431944675812160922897502367843321860458197780130761223221838898639814860270936063, -60⟩,
  ⟨[2, 2, 16, 16, 16, 1024], 1361129874599645261940166864753546757172, 63657374260511491114667620877741896021334322672240162784707332639384618657834162511151104, 63657374260511491114667620877741896021357707103335532469082519685915952173389661839694783, -10⟩,
  ⟨[2, 4, 8, 8, 32, 1024], 1361129875867296126620937321349327619126, 2037160314732255202685096159640972527184650407867434691952323636472075540188308626525388800, 2037160314732255202685096159640972527184662937944072619478103106533618777358614897857863679, -60⟩,
  ⟨[2, 2, 8, 16, 32, 1024], 1361129875867296164399875939706299483196, 8275707315477290956556712777372409054924627608184805658643578888916780166503961652029816832, 8275707315477290956556712777372409054924747504722571927606187231070224758518895552342466559, -60⟩,
  ⟨[2, 4, 4, 8, 64, 1024], 1361129878402597931540358848954956252242, 65185648687357235782782582547220285046725347688636883269896577061180840102455019994018217984, 65185648687357235782782582547220285046725406688218855269278488160775294056277911718554705919, -60⟩,
  ⟨[2, 2, 8, 8, 64, 1024], 1361129878402597931540359974854963758164, 130371297131880859124772522271472325510737672913255498233380281229627937117737401369747259392, 130371297131880859124772522271472325510737767419900103108903921580473750451011918617930309631, -30⟩,
  ⟨[2, 2, 4, 16, 64, 1024], 1361129878402597969319297467311928116312, 260995234710691502286000727367798445130334776257333672997444610135057343286852943198981980160, 260995234710691502286000727367798445130334988520548666481526800151119178153906509882486366207, -60⟩,
  ⟨[2, 2, 2, 32, 64, 1024], 1361129878402598044877174141075918423142, 554073785563102492158610422218691956907830227611836305492684864222604034881364808527750627328, 554073785563102492158610422218691956907830604961853780194280535160618623896882550920361483775, -20⟩,
  ⟨[2, 2, 4, 8, 128, 1024], 1361129883473201541379204155966262084752, 1042964410147544383854453047819304216129607633661847523616155108801465410199110269325298106368, 1042964410147544383854453047819304216129607931448537748203380115061509498641227833442838716415, -61⟩,
  ⟨[2, 2, 2, 16, 128, 1024], 1361129883473201579158142211373246973078, 2086434098760730767591117218214416103258337951205196806878950336581434247936985502943694290944, 2086434098760730767591117218214416103258338353123922966064513159587734324046617647977942949887, -20⟩,
  ⟨[2, 2, 2, 8, 256, 1024], 1361129893614408761056894207038920328462, 8343703337652094506498355881928870565200912226718991987537937477791074440884576440440156323840, 8343703337652094506498355881928870565200912729475600092408549265853267554396022240086137380799, -20⟩,
  ⟨[2, 2, 2, 4, 512, 1024], 1361129913896823181522806125905775166986, 16687398722017625672476393499296179188466716724147865987463392600325517725803772272897433796608, 16687398722017625672476393499296179188466717425668652080776654866012002343737509696806935338783, -22⟩,
  ⟨[2, 2, 2, 2, 1024, 1024], 1361129954461652050788833927407238907912, 33374797436264338615758598748015627741329093621283335519716196779762294872354631697648104505344, 33374797436264338615758598748015627741329094182499964254953120864802994085757390847545279258127, -3⟩,
  ⟨[4, 4, 8, 8, 8, 2048], 2722259747297814056853944128906578626592, 7964942458718923648111039319522228815403393567861780708543838770631727687381909631926272, 7964942458718923648111039319522228815403770457779192983670987118539812677929387552673789, -10⟩,
  ⟨[2, 8, 8, 8, 8, 2048], 2722259747297814056853944128906645735458, 15914343803196182032048994255988158434203021360319874178735051996210828822671451697971200, 15914343803196182032048994255988158434203752211840342842571261896499478509139510965573343, -5⟩,
  ⟨[2, 4, 8, 8, 16, 2048], 2722259747931639508083799792282996049958, 2068895746651852942701631767493059424471158393973477740823956829718823030875837366779510784, 2068895746651852942701631767493059424471172339917025441633080274107599349179559681792679935, -60⟩,
  ⟨[2, 2, 8, 16, 16, 2048], 2722259747931639545862738410639967914028, 8211801281540317215846392265800158808573184692596033105708232675824582891671660215710777344, 8211801281540317215846392265800158808573301666118488468418814423965375869897404023053492223, -30⟩,
  ⟨[2, 2, 8, 8, 32, 2048], 2722259749199290410543511119035797342260, 130497617241551187096511013639436584240406662382744070496840194070302742059249718629719080960, 130497617241551187096511013639436584240406759813867747048558564436104786563782177929110233087, -30⟩,
  ⟨[2, 2, 4, 8, 64, 2048], 2722259751734592215462932646641425975376, 1043218044148291598811219811919933278865261133297424741319548780014927781233909412057887801344, 1043218044148291598811219811919933278865261431264009409589214234026798991388497209017462956031, -60⟩,
  ⟨[2, 2, 2, 16, 64, 2048], 2722259751734592253241870702048410863702, 2118517415630838091754484429245194311028477418232298479524702276161880452072042705836952256512, 2118517415630838091754484429245194311028477820336499947419467858364413792306784882269472432127, -20⟩,
  ⟨[2, 2, 2, 8, 128, 2048], 2722259756805195825301777390702744832142, 8344208619031643522945342516046309742108769649475654799611787899204056685588679773433175736320, 8344208619031643522945342516046309742108770152237993978233659096014026937677281126263766917119, -20⟩,
  ⟨[2, 2, 2, 2, 512, 2048], 2722259787228817456000645269003027089928, 33374797440149735678522740818414346209347269319733975831223250588632172641649353319086326546432, 33374797440149735678522740818414346209347269880950604740769832702011223567963952514022609264159, -5⟩,
  ⟨[4, 4, 4, 8, 8, 4096], 5444519493961802624699090598379544121372, 1026475224926762089107166654502743593562578362923884123890651440177183383042337410809593856, 1026475224926762089107166654502743593562584586623171590912088048478790041271629852140638203, -10⟩,
  ⟨[2, 4, 8, 8, 8, 4096], 5444519493961802624699091724279585181726, 2052958220291950882372593418625641103902990460191627527744156012451196589653609552950591488, 2052958220291950882372593418625641103903002898934383487133734905773452987345083677513097215, -20⟩,
  ⟨[2, 4, 4, 8, 16, 4096], 5444519494595628075928946261755961544738, 69291068053229286587852215301209851946009792559948423684406531642624840766935493327808626688, 69291068053229286587852215301209851946009853022302730774409724469674248698721262465171070975, -60⟩,
  ⟨[2, 2, 8, 8, 16, 4096], 5444519494595628075928947387655969050660, 138518478697575359466837100713445797739008972781204235286076830123897223839215293316171038720, 138518478697575359466837100713445797739009090679535513295355818562425125901335358734696718335, -30⟩,
  ⟨[2, 2, 4, 16, 16, 4096], 5444519494595628113707884880112933408808, 260804326714004533815442202436626837885816850787814210764617620884302697422192812888271355904, 260804326714004533815442202436626837885817063048496067936933225524145161400273529914783703039, -30⟩,
  ⟨[2, 2, 4, 8, 32, 4096], 5444519495863278978388657588508762837040, 1059386149865597044491271404360217106550257878691728619565210804550988229906651956006606602240, 1059386149865597044491271404360217106550258176574795510234893689787122442726468771751856709631, -60⟩,
  ⟨[2, 2, 2, 16, 32, 4096], 5444519495863279016167595643915747725366, 2607406302543463093458146359658659559997453495110019742764199498095037234325246665427001540608, 2607406302543463093458146359658659559997453897297004542822523869283992780692090609231152029695, -20⟩,
  ⟨[2, 2, 4, 4, 64, 4096], 5444519498398580764418610932835929821260, 4172104809206600660681742053868665468571422198364231525539692520136518569541296672780396265472, 4172104809206600660681742053868665468571422473312165297159239196632025615225543452311909572607, -30⟩,
  ⟨[2, 2, 2, 8, 64, 4096], 5444519498398580783308079679064412000334, 8376292934554802254165779859599913166473525297268099837263869372037415542119139827381878915072, 8376292934554802254165779859599913166473525800215925654722289670074529298650218896073015959551, -20⟩,
  ⟨[2, 2, 2, 4, 128, 4096], 5444519503469184374257455676897248678026, 16687909973704147625225726828348702977745448249743395085110314562773634312145074250883971153920, 16687909973704147625225726828348702977745448951269957223956172430974735491807192249115871289215, -20⟩,
  ⟨[2, 2, 2, 2, 256, 4096], 5444519513610391584490411636330676097288, 33374801420678117992392538614715622685704535685399126426360683209689435589815197549991412367360, 33374801420678117992392538614715622685704536246615800024573673375419814173675196343782524067391, -5⟩,
  ⟨[2, 4, 4, 8, 8, 8192], 10889038987289779760389385789125557231642, 67230820439595091986849873806223403032719575846968643979025077883043462582833563250618007552, 67230820439595091986849873806223403032719635578986931674842191991341144826061827123141681149, -30⟩,
  ⟨[2, 2, 8, 8, 8, 8192], 10889038987289779760389386915025564737564, 130387250328822886781595225443875330686235525551883810905896389570142965385837679434675519488, 130387250328822886781595225443875330686235620058617968061388530939208468874843383627123793917, -10⟩,
  ⟨[2, 2, 4, 8, 16, 8192], 10889038987923605211619241452501941100576, 1311886463167842996602639488119562705408641524768314844680496552312081693460642447010102771712, 1311886463167842996602639488119562705408641846283549576707952795056059826663414255699129016317, -60⟩,
  ⟨[2, 2, 2, 16, 16, 8192], 10889038987923605249398179507908925988902, 2085992786553688239438872864030856296313982359935521408283303123529729478873936124504231116800, 2085992786553688239438872864030856296313982761848876848836180757892442779462042602722794938365, -10⟩,
  ⟨[2, 2, 2, 8, 32, 8192], 10889038989191256114078952216304755417134, 8865313229980995758027070584172306921355087245912379755272110479356103666865869438588068823040, 8865313229980995758027070584172306921355087751867465335699998996184045853961439583856664518653, -20⟩,
  ⟨[2, 2, 2, 4, 64, 8192], 10889038991726557900108905560631922401354, 16720253383099049753651818096908949320493185515601474947468531932816584403512393289442231582720, 16720253383099049753651818096908949320493186217313596027923651640789866357261874316282100195325, -20⟩,
  ⟨[2, 2, 2, 2, 128, 8192], 10889038996797161500503016213054010433672, 33375312663137140576383487134908331897057602234394925582657793442902244528561413578685834854400, 33375312663137140576383487134908331897057602795617330537402005708611802967488494224364426763901, -5⟩,
  ⟨[2, 2, 4, 8, 8, 16384], 21778077973945734031769976170617549897752, 1175807402793039084021989898590580401265985664557946882608400647577143990320816308838289375232, 1175807402793039084021989898590580401265985962583321307706622134168173542038415438649936060409, -30⟩,
  ⟨[2, 2, 2, 8, 16, 16384], 21778077974579559482999831271043946790942, 10438504402541901911976768430078925817504351920598231044099656025465836510766939731612512813056, 10438504402541901911976768430078925817504352427792725859783204655494821073875408441183339290617, -20⟩,
  ⟨[2, 2, 2, 2, 64, 16384], 21778077978382512162044761287534697267272, 33408153900376697247084859957046955358054475956768979236526691922080361209106133232672535740416, 33408153900376697247084859957046955358054476518176942790210505626193928051010731994862894194425, -5⟩,
  ⟨[2, 2, 4, 4, 8, 32768], 43556155947257642555641687624423099629588, 5311571308292172469944972132527453554941703836483928773533736221691549239132900461373208657920, 5311571308292172469944972132527453554941704210445571022597726294566839667541033363199114616817, -30⟩,
  ⟨[2, 2, 2, 8, 8, 32768], 43556155947257642574531156370651581808662, 8516847417054486326688371423239610091356189353917279463909703218750668214310510768552784429056, 8516847417054486326688371423239610091356189857654986291494860376553256129837467442732901343217, -10⟩,
  ⟨[2, 2, 2, 4, 16, 32768], 43556155947891468006871542724849496522778, 19095175242159472572680409883149510881696464722224486413463180572247970303981518283763167002624, 19095175242159472572680409883149510881696465451867582463413226561404024464086340036214942343153, -20⟩,
  ⟨[2, 2, 2, 2, 32, 32768], 43556155949159118899886519397013080014888, 33945167509637876141577378951653877675761669312049161680600644448041409979256242871840133873664, 33945167509637876141577378951653877675761669876473529605024009870934883458648846384224379346929, -5⟩,
  ⟨[2, 2, 2, 4, 8, 65536], 87112311893881459641164048587441183981586, 27051837765721975225644958742076541978763500267883633408447945167426183660857111458115517153280, 27051837765721975225644958742076541978763501010315047191004979935849612392975595290063028625377, -20⟩,
  ⟨[2, 2, 2, 2, 16, 65536], 87112311894515285082949169596228350050328, 36242944090943176446888185688179656241427725660104337771318210874913152085389286676415006113792, 36242944090943176446888185688179656241427726249432037061921517282452128302721487705915875401697, -5⟩,
  ⟨[2, 2, 2, 2, 8, 131072], 174224623787129093802764036984788142391312, 44847384054980045675286100276020869593709128154949252494005268132986058695589620923333676630016, 44847384054980045675286100276020869593709128850258656454182331468389117860363572804702844231617, -5⟩,
  ⟨[2, 2, 2, 2, 4, 262144], 348449247573307449419238555256972353208332, 62577745192995412570166651547936097107501109053417561619542234604166593528729703613953967390720, 62577745192995412570166651547936097107501109795860393383640917051638488548603778938577285554049, -5⟩,
  ⟨[2, 2, 2, 2, 2, 524288], 696898495146139529740609983548873087909898, 50062196154396330056133321238348877686000887242734049295633787683333274822983762891163173912576, 50062196154396330056133321238348877686000887944254835214467188421101994526801882140222989278977, -1⟩,
  ⟨[8, 8, 8, 8, 16, 16, 16], 356812072050052118840360796853358802954616912, 1174271571356077379688227073116151095596460815717148441946015674649715653835199229114857992077082491510325248, 1174271571356077379688227073353307768379442542811399593224509457382605441931684336720664372601854540795037439, 5⟩,
  ⟨[4, 8, 8, 16, 16, 16, 16], 356812072050052118840398575791977159960035412, 2348543142713356252084159658153649390902642004498760905185856966482526518574798456825467594463552899194552320, 2348543142713356252084159658627962736482408949941096895203069038516031950132707996462086226293424515284955135, 15⟩,
  ⟨[2, 8, 16, 16, 16, 16, 16], 356812072050052118840398575794228960042156122, 4697086285420237793465684057620038872258457554150132362288320329256151067275885810107162622259848694563078144, 4697086285420237793465684059517234358367264760137386198665514979055366404099078449764614968881038261772908407, 6⟩,
  ⟨[8, 8, 8, 8, 8, 16, 32], 713624122832448065391919438908641730583593048, 38479695949697619536507070890472499595648727339814241624247303171275007767037309557550588745697220354022519603200, 38479695949697619536507070890472736752321551732073718269124635456602106056993767309434141966675095714832072493055, 6⟩,
  ⟨[4, 8, 8, 8, 16, 16, 32], 713624122832448699217370668764305107001016412, 76968786070006307037670376561585761913899138554887565745878876706185779145258968154989469689421758268310552576000, 76968786070006307037670376569356911926413873035954704099365909777756601878289166640323523363918550871466800312319, 53⟩,
  ⟨[2, 8, 8, 16, 16, 16, 32], 713624122832448699217408447702923464006434914, 307851658844118604703307486993475986151484069336470962891987251243405918748852239426363103607110539428401659248640, 307851658844118604703307487024568174404526513395953289981078310159814043161480989701050165441556624959997522999295, 64⟩,
  ⟨[4, 8, 8, 8, 8, 32, 32], 713624144100102336204330125198857319435206756, 645562469531121319984854577879448816315864995987978141746805909801128899897839875147788754344594134642330234210834448384, 645562469531121319984854577879448824086777822882680323825613115100110210532960078542092737207001328028291994707532606975, 16⟩,
  ⟨[2, 8, 8, 8, 16, 32, 32], 713624144100102970029781355054520695852630122, 2582252340731084222891091967242927443823503879950637180639446108119796004285589322671829292463849626296135857505847738368, 2582252340731084222891091967242943389257360065213881417099883782840620318398849355909743380869145207578228289916500965375, 58⟩,
  ⟨[8, 8, 8, 8, 8, 8, 64], 1427248213763414090739733839585426544250585200, 38478521676166620308911549036041771137912377732649247334757686103360989278140645359771694350531251900048786587648, 38478521676166620308911549036042008280111135756270130953969286434788147021405946393469091368498376672509819913363, 1⟩,
  ⟨[4, 8, 8, 8, 8, 16, 64], 1427248224397241226145939182730534338676392052, 645562546479944806874664177427033929948877953073464825166505402838755855194597079618045567469631656791013385285727682560, 645562546479944806874664177427033937720264963047604975247979439004269962610557684820792135383821915494259807531767877631, 30⟩,
  ⟨[4, 4, 8, 8, 16, 16, 64], 1427248224397241859971390412586197715026706552, 1291125092997466295073710754493817509901426496095793655891601224961089544260094477158728781144545387876458081301009793024, 1291125092997466295073710754493825482615983535827872279127852609047994777369712866201058474376104380185032641067127664639, 89⟩,
  ⟨[2, 8, 8, 8, 16, 16, 64], 1427248224397241859971390412586197715093815418, 2582250185990235505261281238707152346032325910010021974020508287397977077087512075465648996621666077784375284307085754368, 2582250185990235505261281238707168291460491377255167369797448857517389241785881016056277106677773378549509939276623632383, 64⟩,
  ⟨[2, 4, 8, 16, 16, 16, 64], 1427248224397241859971428191524816072032125054, 5164500371985168095687034674397497475031744600645738943649130752810362161448420233531988722498329001048583544609462812672, 5164500371985168095687034674397529366007595261655132018905514646039909943757747483714062055914628070675966800504503140351, 110⟩,
  ⟨[2, 2, 16, 16, 16, 16, 64], 1427248224397241859971428191527067872080691332, 10328999512648247810338618936154126407177321006300559082612756542571149709748411607589617629451517295992252035173663637504, 10328999512648247810338618936154190064794415129319889884310027722385675849015563063146691210150472007476718201743965355007, 15⟩,
  ⟨[4, 4, 8, 8, 8, 32, 64], 1427248245664895496958349869020749927460896896, 42307582003807269997447400807718960638716548359965000337193796016306635642016621692784675612609180163244506042569602996633600, 42307582003807269997447400807718960646681494612959105052431130489261275485856740788847952478328494650390572437477445005144063, 66⟩,
  ⟨[2, 8, 8, 8, 8, 32, 64], 1427248245664895496958349869020749927528005762, 84615164007614521206484707401844197308688344166386811081391993193721167160823154564178520995010819401009434305387024525295616, 84615164007614521206484707401844197324602695558133353425625719526878444525600166882535410856939226719982487270933575255906303, 30⟩,
  ⟨[2, 4, 8, 8, 16, 32, 64], 1427248245664896130783801098876413303878320262, 169250986093057768863533005571086020737951062298509395209997179260339387724867167519782407902338596314337928941934083936616448, 169250986093057768863533005571086022806971283941922150398455987503655508736339854645752980043690989075063906766577612196151295, 362⟩,
  ⟨[2, 2, 8, 16, 16, 32, 64], 1427248245664896130783838877815031660850184332, 338501972343724126162577080547364949913540099996128998971165934331280981250011285971381032179279825292338287394695238203211776, 338501972343724126162577080547364958253899680985697690485885395873823832876750410355774709227852546024159942027035959608999935, 180⟩,
  ⟨[2, 2, 8, 8, 32, 32, 64], 1427248245664897398434703558587740056679612564, 677086576053113731801615623892983645289355468717211777288843900620273182643926366220680855048313020458324368894001588174061568, 677086576053113731801615623892983775787967387095423582147549324211269923539563752629627912638305278964638633679518173988126719, 89⟩,
  ⟨[4, 4, 4, 8, 8, 64, 64], 1427248288200204038583171241600055205123063964, 21661481985358268134229436654668120781338077018687139810190023834425821695998614420077963294904184926849250410635734437934923776, 21661481985358268134229436654668120782364552243614365068539397089241018959691308060482485524035047034374801882536446237190057983, 31⟩,
  ⟨[2, 4, 8, 8, 8, 64, 64], 1427248288200204038583171241601181105164124318, 43322963970716536268458909145115413237244584711177487326293646279845026056958961462704931347577686673823665920109891648019759104, 43322963970716536268458909145115413239297542931470364546267234368631622367496715402166477003388049158897231405331628910678827007, 60⟩,
  ⟨[2, 4, 4, 8, 16, 64, 64], 1427248288200204672408622471455718581540487330, 86646010573429171317994980711549173536498895100474329347593048062506962053522585742181474271179200321285042149357244650442719232, 86646010573429171317994980711549173605790460476942343866957754530285845820248640179401185968116063236395173766842648938164518911, 179⟩,
  ⟨[2, 2, 8, 8, 16, 64, 64], 1427248288200204672408622471456844481547993252, 173292021146858342335376510808089031039499290002014436368650434905901309599611363645855036544197698761522307206049537572462395392, 173292021146858342335376510808089031178018763346063545439086504137269556149008790840558177793196776224401519874801741484949233663, 95⟩,
  ⟨[2, 2, 4, 16, 16, 64, 64], 1427248288200204672408660250394336938512351400, 346584042293086254074668788788493231252113151722715692432560489641204062340313865019160141987015850692141787605969098616785076224, 346584042293086254074668788788493231513172107933763897963426239360807394925198934888705574554586018228262012619115675108302127103, 91⟩,
  ⟨[2, 2, 4, 8, 32, 64, 64], 1427248288200205940059524931167045334341779632, 694521266154916577928085244299009186335103922582279138952711497037478735294035163168223914764556334321103484885583027874299904000, 694521266154916577928085244299009187394745696591494100342853565244682162148472155534516375401363907612831562718893116900467277823, 184⟩,
  ⟨[2, 2, 2, 16, 32, 64, 64], 1427248288200205940059562710105100741326667958, 1389043193365801942497398859338884094070864818978533319701713512764259700706889856163299173535401031272429109151137675225744801792, 1389043193365801942497398859338884096710863697143487141294598427545841805763740355359035003029513245835106213044095715941922889727, 62⟩,
  ⟨[2, 2, 4, 4, 64, 64, 64], 1427248288200208475361310961120389661508763852, 2772669694120814860780870280266874387363060087282572684710943435140225226148922130932991121803609925545943271553991733733593448448, 2772669694120814860780870280266874391535164896489173345406820267212991021578654477216994985023525046565573582519508793545198927871, 31⟩,
  ⟨[2, 2, 2, 8, 64, 64, 64], 1427248288200208475361329850589135889990942926, 5545339388242890583355117578828168385878271112774946519974787299726499562928182978251189475008952077607694967889876440999224410112, 5545339388242890583355117578828168394254564047329748774154701991449531413580836937491286366951372934208005158217635806108825411583, 20⟩,
  ⟨[4, 8, 8, 8, 8, 8, 128], 2854496416893000412247773327229211760436183212, 645562508000248861656124015764674645855443074394041487589551053792459276387737682519617886092014918869943609085730488320, 645562508000248861656124015764674653626355785496654435761442364256913368132105385140509504446795892874051859678626237951, 6⟩,
  ⟨[4, 4, 8, 8, 8, 16, 128], 2854496427526827547653978670374319554794881200, 42308873127591910839856002310056779037648132933845300044363673489985588776377319289977881352190681587607918318839173803409408, 42308873127591910839856002310056779045628617217986458085154544072754551297646931128312563667416826898690561945938417334341631, 61⟩,
  ⟨[2, 8, 8, 8, 8, 16, 128], 2854496427526827547653978670374319554861990066, 84617746255029908767199959038538211646749548110828054439774342984994072820376427378219011093259544776300688306389633032257536, 84617746255029908767199959038538211662694974616299908278789194541063564619810614689893192078424378608073795997323307532638207, 33⟩,
  ⟨[2, 4, 8, 8, 16, 16, 128], 2854496427526828181479429900229982931212304566, 169235492510370050615566592961708575034256806240988052307976316491128206448493435197322719824691018799896083298604100781867008, 169235492510370050615566592961708577103214720194530434240854032266324209198871856019874622008143695651298058614628421193433087, 176⟩,
  ⟨[2, 2, 8, 16, 16, 16, 128], 2854496427526828181479467679168601288184168636, 338470985020124444883436542246791590816410351142288903532827925343153738194864735264387989320076066598970285812958128012001280, 338470985020124444883436542246791599028212604017053137117929168069574896611536140938087168979992310003382572665272496031760383, 64⟩,
  ⟨[2, 4, 8, 8, 8, 32, 128], 2854496448794481818466389356664535143646494910, 43322984628639221915889470457730341491366110739022575811989991406136947769885037995081421662128952285209992742022560593192419328, 43322984628639221915889470457730341493419193290131156144233916257473660293961921183814884087272136819691908744618660326855933951, 117⟩,
  ⟨[2, 2, 8, 8, 16, 32, 128], 2854496448794482452291840586520198520030363844, 173968818515633654301405231162069124212569403875808649041636629104477702083518023063846238502494289729640852846879878830729723904, 173968818515633654301405231162069124351215445983572566814421911750905766335449712167963703404181372905136626641959182654351867903, 181⟩,
  ⟨[2, 4, 4, 8, 8, 64, 128], 2854496491329790360091210729243840421308661978, 44362715188567634386887160428710694804520550022978932104147584602350266410847644232349111017124219714021007594339494415571930316800, 44362715188567634386887160428710694804587780844025620027513384929489396482785829855995063204867779658060873536742988979544032018431, 177⟩,
  ⟨[2, 2, 8, 8, 8, 64, 128], 2854496491329790360091210729244966321316167900, 88725430377135111160939718600711179173523481083595945604373243034950175747383044677720321729723808184577759930468783714648228626432, 88725430377135111160939718600711179173653868334896103867298010769804652218040970245108911942121181050869159087948956905177710845951, 63⟩,
  ⟨[2, 2, 4, 8, 16, 64, 128], 2854496491329790993916661959099503797692530912, 177452215919006557552366965837451574451660633955151756351125760948065935610843893642156415912605851162812875430167117761827932471296, 177452215919006557552366965837451574452972775049152344142488395139304033760058497062218669961336013247276903148833656737354003513343, 353⟩,
  ⟨[2, 2, 2, 16, 16, 64, 128], 2854496491329790993916699738037559204677419238, 354904431176936342055213037118106666631815474451174544009041779953253667211903407628222543177535607281141477980561518009335156834304, 354904431176936342055213037118106666633934569072586640210661676360756107789062744535423132515109288141306345506801622349035962630143, 62⟩,
  ⟨[2, 2, 2, 8, 32, 64, 128], 2854496491329792261567564418810267600506847470, 715354197114742706115395636935655334393309772676318359733962077858408005206805123444879951876302942693093146534359269038265515114496, 715354197114742706115395636935655334402208187746135887690297230020181545879474159192750416142398647305377518098355003778325563310079, 119⟩,
  ⟨[2, 2, 2, 4, 64, 64, 128], 2854496491329794796869350448763611927673831690, 1430697562166341728417482388310906502115967483097105664935160508026821088182138163772681860335100470853764603330372220485882450280448, 1430697562166341728417482388310906502132688245746483806656194512083224218507661889479526630285824076418567016246160441911654856523775, 66⟩,
  ⟨[2, 2, 4, 8, 8, 128, 128], 2854496576400407443340853474404702776681562392, 5678427534881545813456287997696661135461589410920758009659490913419595262885740090135270674159364636361732998191766649783724294537216, 5678427534881545813456287997696661135462765220313815336251197912459989374536139829321988383890658880738003115711762437976641708752895, 91⟩,
  ⟨[2, 2, 2, 8, 16, 128, 128], 2854496576400408077166304704259803203078455582, 11356860485133577869715512167364946980664122623388440300547217230175095198824369592121916409124377594448012036271002338132984867061760, 11356860485133577869715512167364946980674561127791953707352506080817158034213260424419258746467238491956540523879716617632882716803071, 61⟩,
  ⟨[2, 2, 2, 2, 64, 128, 128], 2854496576400411880118983749189819693828931912, 25552923901017429745884285632185169571959099857743198477236655876545634291547014320989914379401004205908151010204803724871708281143296, 25552923901017429745884285632185169571992508017611454011401180442421189095025043531787450037441406113583476746397538535388558526775037, 16⟩,
  ⟨[4, 4, 8, 8, 8, 8, 256], 5708992823152173055263852302516782192740270376, 42308227565045480205192940557471519036338716317571266541587983182958455300494346753395781728953189270533163433152900273012736, 42308227565045480205192940557471519044303659013432389886467933890120946316151662736530293081306567992386259829566862228090879, 16⟩,
  ⟨[2, 8, 8, 8, 8, 8, 256], 5708992823152173055263852302516782192807379242, 84615164005190375515155266061380340756252991570737908960999199228281407520482010775085012905795678275098658694616313623478272, 84615164005190375515155266061380340772167335373934090993263925718623636298296512339371969756677250707826776154252192175544063, 6⟩,
  ⟨[2, 4, 8, 8, 8, 16, 256], 5708992833786000190670057645661889987166077230, 43492196880897993528269371509118419550628727285001016385101058184759159140891889480556308085793247385422146198689694599444692992, 43492196880897993528269371509118419552713545275136050238846107365891924313561214916166382386122316061154361352694845657900384255, 118⟩]

set_option maxRecDepth 20000 in
noncomputable def c5 : List Entry := [
  ⟨[2, 2, 8, 8, 16, 16, 256], 5708992833786000824495508875517553363549946164, 173630316538571868210011143088139428432089356857178107250100939602348358919979807051559708743732794240615937909562347768996954112, 173630316538571868210011143088139428570671492929058702902286191318059392581106046377743680379060160360571220555585047218402361343, 92⟩,
  ⟨[2, 2, 8, 8, 8, 32, 256], 5708992855053654461482468331952105575984136508, 88726107133178119203643791541424446606188246185332398683381894669454111930124898615706435748932874882853575508756711299007517818880, 88726107133178119203643791541424446606318760750417365647738876677747781180369204556258776960647594153063575039545044053057082949631, 61⟩,
  ⟨[2, 2, 4, 8, 8, 64, 256], 5708992897588963003107289704531410853646303576, 5678428887567357333525353439036921521325020402352513385979025969442699071551276741519708408600722536972676406138794637785961192226816, 5678428887567357333525353439036921521326196210752017086871300592187981833126933872164796645294115836210342975644471833642347584815103, 181⟩,
  ⟨[2, 2, 2, 8, 16, 64, 256], 5708992897588963636932740934386511280043196766, 11362403119480876220272812805033686737519559942026933764087149841878126871827762628327880902949856202225370944218075881768533165604864, 11362403119480876220272812805033686737530031043983550473120490886696448431237711274966843154511856031927128209485759374243606357344255, 115⟩,
  ⟨[2, 2, 2, 2, 64, 64, 256], 5708992897588967439885419979316527770793673096, 22735891491790683109418016678818042984622181949267342943971736361119557636315738241587707237152412221362608811185366808993254940344320, 22735891491790683109418016678818042984655590107152133539173805680364545059073202832440540211891216647745848908452391235301651384631039, 16⟩,
  ⟨[2, 2, 2, 8, 8, 128, 256], 5708992982659580086356932449691710259032228246, 90854845957609810442196854144270837913025211919182409109239390135228437554897848286302038588040689947478333992915602917410316578979840, 90854845957609810442196854144270837913033729279838015075362993413597996561158023163860877298953248628005410833595148453366227668041727, 61⟩,
  ⟨[4, 4, 4, 8, 8, 8, 512], 11417985635670518341296010253090797157441602084, 21703789567362152276722667532986813022249651245815482519042019366151135951954257674134803611089228612680243814561009685405630464, 21703789567362152276722667532986813023276134241418406945524648186042402028503237306503935823214788415800931596831265357355601919, 20⟩,
  ⟨[2, 4, 8, 8, 8, 8, 512], 11417985635670518341296010253091923057482662438, 43407579780286735596650806313469813304002173277559556722207035626054349370815143268767238401845057836150555952047381888775487488, 43407579780286735596650806313469813306055131497852448416246992353425836207755190482870970015084374515376411405787921603420938239, 30⟩,
  ⟨[2, 4, 4, 8, 8, 16, 512], 11417985646304345476702215596235904951867408938, 44449530265496213295997757641203633527887610942939233839891253333122644677726531576162550489480066215173158473160862369497403621376, 44449530265496213295997757641203633527958947664648014108241986361683496820415162456860609674438015876872209387018334425528232042495, 179⟩,
  ⟨[2, 2, 8, 8, 8, 16, 512], 11417985646304345476702215596237030851874914860, 88898722070336237833573127054236197187739902371985156961489041584263340369412387120091681604339883506722492707080786750312389017600, 88898722070336237833573127054236197187878437767443445840757291202059467291030414641286859521073688528090703986240034626769065598975, 60⟩,
  ⟨[2, 2, 4, 8, 16, 16, 512], 11417985646304346110527666826091568328251277872, 177797782601368538871054176787941454574683968617069386772181430469397465781107994167012411085661319797426309292670503492081160290304, 177797782601368538871054176787941454575995918739815119604661835190698174453745027512111931315712271354884012990912023346830473420799, 177⟩,
  ⟨[2, 2, 2, 16, 16, 16, 512], 11417985646304346110527704605029623735236166198, 354901720857874007313232761739648678963621113867143565073469937322154394103940000978141960601127192483791104589841358945384390459392, 354901720857874007313232761739648678965707106657582591156161195302786256155564867308264698170146672077097278040398944777978967416831, 20⟩,
  ⟨[2, 2, 4, 8, 8, 32, 512], 11417985667571999747514626282526120540685468216, 5679121377924975205038189183348804274799728358925923667555546181796551021647846941146665606853628025578196420486416065582909729275904, 5679121377924975205038189183348804274800920462743950619814029896670763364393825035400524807190723850530093003305034545559114858094591, 179⟩,
  ⟨[2, 2, 2, 8, 16, 32, 512], 11417985667572000381340077512381220967082361406, 12068044843702586674427866900358759959174778193472721673554102020693842750020422298915025921728579941813762985729079762160149174681600, 12068044843702586674427866900358759959185738184435603698243848911008058834791963641032221985484563268309784199474140425332588502048767, 121⟩,
  ⟨[2, 2, 4, 4, 8, 64, 512], 11417985710107308289139428765637242539885986388, 45430194292095013034182542332785058780619329677530089371227075653046257300137640150819194170185317144366141994910415459733676752896000, 45430194292095013034182542332785058780624641504962701692965063076200646619322171895758387670625483570164694669292861007637089271930879, 179⟩,
  ⟨[2, 2, 2, 8, 8, 64, 512], 11417985710107308289139447655105988768368165462, 90860385876504696420158009214742004865953553120921248415857465793627339839238399417554492384164083922955862152081681276864993937063936, 90860385876504696420158009214742004865962069969338170298581614414568853816872753809774131060274951995524806141925415120104951310704639, 61⟩,
  ⟨[2, 2, 2, 4, 16, 64, 512], 11417985710107308922964879995492342966282879578, 183129290675884344641675111500582954556991493988239227055969985028868601733705385246760907099862724170831030185238217431937215287525376, 183129290675884344641675111500582954557010589425574860486145971277875030191537762232608153252483443638576282206226138024552017822736383, 119⟩,
  ⟨[2, 2, 2, 2, 32, 64, 512], 11417985710107310190615773010469015129866371688, 386133083113443231297675036748543089868587916533972180738943437754335266432425842551604589075850049650879134566663674908909657502253056, 386133083113443231297675036748543089868621862465374195259863992225743302662914499802908625883001930592737353760431993475616134556803071, 30⟩,
  ⟨[2, 2, 2, 4, 8, 128, 512], 11417985795177925372389071510797541945271911058, 726849820401653278531518173450186249789017402488236091175966507682313648843334373483264106591806581580710809478735435121510118565347328, 726849820401653278531518173450186249789044454837257385418543713435619103833812402250762251751029366653870080291084550932445005504045055, 121⟩,
  ⟨[2, 2, 2, 2, 16, 128, 512], 11417985795177926006214513295918550732437979800, 1456516673191378823005499400571413116238430355652133376259141376719350222345345140426997879138723632478124633650804060302169289388982272, 1456516673191378823005499400571413116238466599111455077886590957995680926759712360627839149567242525333601114635401767544630214240755711, 30⟩,
  ⟨[2, 2, 2, 2, 8, 256, 512], 11417985965319159538888347556384612066833466128, 2907377089376010412950124689072700858468483507130750711227243049595956389331690773679174137561384959857782909800157328522753610447060992, 2907377089376010412950124689072700858468528354518790105378377705387263481021705715855710950319835325433273105362807334357163021662347263, 30⟩,
  ⟨[2, 2, 2, 2, 4, 512, 512], 11417986305601627554974192922100229800250573836, 5814709805206173496726519627210807887051420689249107719685969745192763203156067714256463605400935568755934584376468694910504634108870656, 5814709805206173496726519627210807887051483266994304600614193677142809041913351835081913525069700736206342796028147116890805256648957855, 17⟩,
  ⟨[2, 4, 4, 8, 8, 8, 1024], 22835971260707208913360326154241078886926386210, 44406080485294610471474306208630914466321482306480738901332827911483970080367150212128842785658772071690015821340256111430553567232, 44406080485294610471474306208630914466388729041393616485007568402770807087749306853000039561099528963981272639013228073462022479871, 60⟩,
  ⟨[2, 2, 8, 8, 8, 8, 1024], 22835971260707208913360326154242204786933892132, 88725514995521885203500705212786832677855609247838852815558249226914199987998555521730334569135762084201972743632735472738809937920, 88725514995521885203500705212786832677985996498167913789042990335503070955208099903075181269707067302132268407654347754721786142719, 15⟩,
  ⟨[2, 2, 4, 8, 8, 16, 1024], 22835971271341036048766531497386186681318638632, 5856051856958287330482549372820325455098809262654714221606570165737587525474585459462889809212347746156855069179882880130077249503232, 5856051856958287330482549372820325455100253962273328855207836070663164525262003432127399613743256530437548520929430679956738340233215, 180⟩,
  ⟨[2, 2, 2, 8, 16, 16, 1024], 22835971271341036682591982727241287107715531822, 11711757134416459110267399353596437194271601337706756614245707570954403633803491487232367610064884046066352767530353658301227038932992, 11711757134416459110267399353596437194282039846398713490688693107778074821595683711654170842226368259753223413555204282538538932576255, 60⟩,
  ⟨[2, 2, 2, 8, 8, 32, 1024], 22835971292608690319578942183675839320149722166, 91564644661743843672316000690359430307273647164894018190301388860388557610809739913119217049730968602402788727517473057062773495693312, 91564644661743843672316000690359430307282685626181995359125327650936535912612544414896849481124125545858881581610817933276520667619327, 60⟩,
  ⟨[2, 2, 2, 4, 8, 64, 1024], 22835971335143998861203744666786961319350240338, 728263877890654548599604423127961269439736271647850801249605101767595521355867136779111412573365745525448547621693746631900058265583616, 728263877890654548599604423127961269439763356340286711309085660190662115841943436901741394925463925642700001204411816714305536469704703, 120⟩,
  ⟨[2, 2, 2, 2, 16, 64, 1024], 22835971335143999495029186451907970106516309080, 1476391161457926343422806568540251136159293107026825566979633386998769349247095869831618519730751843897862001930246448832926211108765696, 1476391161457926343422806568540251136159329383327380865605860480499785883968475163303417803572077466627822565646924315803060562357592063, 30⟩,
  ⟨[2, 2, 2, 2, 8, 128, 1024], 22835971420214615944453377967213169085505340560, 2910194116394986347507571485842458962700852180420854855558684052280043300143339562147490003554813616773396331599545593653833701762531328, 2910194116394986347507571485842458962700897028320137680029803004365367524492214743056380075130198082232217420217834083505800459744911359, 30⟩,
  ⟨[2, 2, 2, 2, 2, 512, 1024], 22835971930638317968582146015786595685631002122, 11629419599592181927950545904185944891252755497457434714972912182175577613763402734814124846019726154917601906315877642931737449713369088, 11629419599592181927950545904185944891252805559653592996818622080783235809194381868789712337371337354097590140501436702950028365431316255, 8⟩,
  ⟨[2, 2, 4, 8, 8, 8, 2048], 45671942510780590057488957956541642345862400032, 5767198613652275687330350726481125614184715507095485257758476448385618789602020910639444068962726447421284154058457029417297306976256, 5767198613652275687330350726481125614185891315531907967966648843767172009750651549770623395822998346560155967323007824025291089518591, 60⟩,
  ⟨[2, 2, 2, 8, 8, 16, 2048], 45671942521414417192895163299686187190267676710, 102211878203593642101127657378104683687628521907909249352700074942606225768411861426610805723687465906897071341916131671955427588833280, 102211878203593642101127657378104683687639125412258181355669646738344714326426001117285213953940690518362855864711297342727656133631999, 60⟩,
  ⟨[2, 2, 2, 2, 8, 64, 2048], 45671942585217380005332367024352870189068453968, 2930074172963692880393117717179724828047249951673493542805626762830524350279496896439438296888484126654033660525684486010422587870412800, 2930074172963692880393117717179724828047294832415012502960658171908861682848605316031104290581755959663432474986074229552334594917801983, 30⟩,
  ⟨[2, 2, 4, 4, 8, 8, 4096], 91343885010927352345746202671673460085298827292, 51154001276488223331068414732213991283246183170347054552968873193230155438967446997622947808817512440070103086862209387046775189143552, 51154001276488223331068414732213991283251625550282214048297390859421362901841889603744190588330884966214985260409249867084369395458047, 90⟩,
  ⟨[2, 2, 2, 8, 8, 8, 4096], 91343885010927352345746221561142206313781006366, 90949327921370822212552046631869567818536339918124049034412006397038043655929804001459040467028463326655165360644316322788059463548928, 90949327921370822212552046631869567818544856782494178056278358425054198776379351145018571387692981048236486628611039371815373607280639, 20⟩,
  ⟨[2, 2, 2, 4, 8, 16, 4096], 91343885021561179481152408014818004929704103970, 920102033338982107431053649939886643262905601763579997526330163310733342924457577203145666743240215818523165640433548556867967695978496, 920102033338982107431053649939886643262934801372798010841708996472677067424407474554239491270156253727877210299508057617024095669460991, 120⟩,
  ⟨[2, 2, 2, 2, 16, 16, 4096], 91343885021561180114977849799939013716870172712, 1454056264588173037428837516613917617518264724590059341502563065133980048862974790253129937930761109191382599286729957630070336851542016, 1454056264588173037428837516613917617518300967602103191070793805344301869895303407504425847330431022760167424898992369001670425672949759, 15⟩,
  ⟨[2, 2, 2, 2, 8, 32, 4096], 91343885042828833751964809256373565929304363056, 3271513868971137734835749677479640572169277792682787770338132621741005746744147805602805641384764324255888826333721755103691086185365504, 3271513868971137734835749677479640572169323210569584317857890434102628127042183031435851801439217334137832454581323992185981101764780031, 30⟩,
  ⟨[2, 2, 2, 2, 4, 64, 4096], 91343885085364141976676905014026165418798878796, 5838884701427894509155254656375579821639393180358746226970833004908493188089940636416813942556930517467531326818501901211053638710984704, 5838884701427894509155254656375579821639455791467870893373925654700420217227260543186572519879284927828437878877198290630682372349108223, 30⟩,
  ⟨[2, 2, 2, 2, 2, 128, 4096], 91343885170434758901470184951723111930100977802, 11632292074532819412983704163302844784375021919807178310475719803735745357489253401364526224904940937575109242994814861036968443285340160, 11632292074532819412983704163302844784375071982518566864734660744813975663429196380792442966768074098012186151728667266713911934943502207, 6⟩,
  ⟨[2, 2, 2, 4, 8, 8, 8192], 182687770011220876922260729880875150971156570138, 825811941696943497776834880605176050231508418529933208748775638290258810316827535566225977114056931940526998272744439833541663166300160, 825811941696943497776834880605176050231535513591048282895809023341299159947671859802454711337333901560315187372457971661632913016889341, 60⟩,
  ⟨[2, 2, 2, 2, 8, 16, 8192], 182687770021854704057666925779285604176331022368, 4376470570630506040434075457505335896182582245759600908379490425388697940122249263426232881775769242535421403900230162689151337882451968, 4376470570630506040434075457505335896182627884253118817395982114698387111129637461602945390090962362344212792178100329078209489236140029, 30⟩,
  ⟨[2, 2, 2, 2, 2, 64, 8192], 182687770085657666394735069415764503410572795978, 11656392119514117535743159739391416467925291430866344908147101612250447645896699899279989682442798118787931767400491380883305886665146368, 11656392119514117535743159739391416467925341526426423265500514207849814876200155599987235917154840527623729891788659290207050454093799421, 6⟩,
  ⟨[2, 2, 2, 2, 8, 8, 16384], 365375540011807926075289774854545004053661761560, 3037958730454294425342876853281893952181235374747774705082791066887828274536467882652439157280183652929749602026190665581570405244600320, 3037958730454294425342876853281893952181280396290448489944470142665724538437545228240230026443051321924411072055962749756412138518224889, 15⟩,
  ⟨[2, 2, 2, 2, 4, 8, 32768], 730751080012982024064435158076426187708966141972, 10130314719870021037031200572439063197553876464579495465173269651080160078080483556358787769323079695003127644887334854948638510198816768, 10130314719870021037031200572439063197553943213155850005446101452374255032379375810350125506638282856235299658644782716205469576300863473, 30⟩,
  ⟨[2, 2, 2, 2, 2, 16, 32768], 730751080023615851041385000612107379659287592986, 13628226080542629197799821397900085019130775512887213630277941234636986652126211062366082200883066854264297280117490836253773780536524800, 13628226080542629197799821397900085019130828504341101995598989421983124933689692655265604669644740852867935941046782984516600887211204593, 6⟩,
  ⟨[2, 2, 2, 2, 2, 8, 65536], 1461502160015330220518095012942580302551887970322, 16717290658798958482634447581424104290133751295808315386474274581154703626608152236502394166416562007897537996944122092471295837458137088, 16717290658798958482634447581424104290133813808368357139183289987215989533605158583965201418082004086810416207626181348231967141068283873, 6⟩,
  ⟨[2, 2, 2, 2, 2, 2, 262144], 5846008640021444029839237664976929655828225720332, 17444129383094565373183771389312108824487392656495633446755764780335342914721550159828585217130325573458300518550388270404830439086751744, 17444129383094565373183771389312108824487455234240826442168334946986890850818657660938381077523709214375352157038936874183769016372305793, 1⟩,
  ⟨[8, 8, 8, 8, 8, 8, 8, 8], 2993156780501679629547577636295363306281691361837120, 5954262829429611647380060634218533145425030026750509549825967711687797048224955787888157087447151129073766576998532529631515456541611261952, 5954262829429611647380060672697054821591650335662058585867975991798932804495086741857443522235298150479712970467623898129892129051431175315, 0⟩,
  ⟨[4, 8, 8, 8, 8, 8, 8, 16], 5986313382597323234069095852391438715448902635487300, 6243515149491186171273500580395130086425793354952210889200386829215369531274333672137844242103155266496513867097749772592626396889804212371718144, 6243515149491186171273501225957715044892278635844736235288632903420469670506468355675542149277930360755967129426494045819876808077535490969358335, -7⟩,
  ⟨[4, 4, 8, 8, 8, 8, 16, 16], 5986313561003348625267386040896374670922054591578184, 409186313017339974963168718525108262649105523487192319630731815963604162976020648484972665962768664068016668977777148776388742838723326847342925053952, 409186313017339974963168760834626952864502670860805152390982444328568164159552383299400866354289604220922457144793035495628896490595950183316648357887, -44⟩,
  ⟨[2, 8, 8, 8, 8, 8, 16, 16], 5986313561003348625267386040896374670922054658687050, 818372626010281427629182504948256823715026510765201606065911739279679262945945597346554790435323746945673722586810621227498342616573764187216513335296, 818372626010281427629182589566003079091317126413308858684417097542158908115696432548196187655246960586827335692351532470597331040495006724676340668415, -25⟩,
  ⟨[2, 4, 8, 8, 8, 16, 16, 16], 5986313561003359259094521447101717816029849017385038, 1636745252068964499586658063951974218444931019482080897622713362829623521235728326167156975380785208340478388531443540293801162554097464566085733842944, 1636745252068964499586701556154019617118122360486351354794842995051740938913232396773050022089544974259765946404706457398169153820014716642969553731583, -121⟩,
  ⟨[2, 2, 8, 8, 16, 16, 16, 16], 5986313561003359259095155272552947671693225401253972, 3273490504041172228195084938634022451583810875351005057310730945474575067156529950300658419208387864009940571215438373711376171501682802963370284679168, 3273490504041172228195258568960890022964368594255311393394070611367584312806848801652659683779814772991053171835710180970368211541666884398273882226687, -57⟩,
  ⟨[4, 4, 8, 8, 8, 8, 8, 32], 11972626586788610443112132284583589533783325115678800, 409180069866865823240383699006059003003051836706021140034769331325686462260993162897859441393129744405265338685580309467084867134562885649052127461376, 409180069866865823240383741314286569318323257250533543345260489004643594214865020773863864036432079007478281688833290234440773421702604939418689531903, -26⟩,
  ⟨[2, 8, 8, 8, 8, 8, 8, 32], 11972626586788610443112132284583589533783325182787666, 818347652742321443213137002082908236763170616431389603009974527375015345399884701599593849587419808477386890155189461390646214600487827015216910041088, 818347652742321443213137086698072244416171518863554875376527046815805796058274997947901743387467943000623251462590620371803910822010340763618904561663, -7⟩,
  ⟨[2, 4, 8, 8, 8, 8, 16, 32], 11972626765194635834310422473088525489256477138878550, 420630917882853222409557696848063216498780992497075611285936570088319775061734101564999128266488964033607996287518139755232042006660163473500776779743232, 420630917882853222409557740424896565049650925523571504897493179269712454471820658400706559881791937984934818726565178027060112367526344592460997275418623, -194⟩,
  ⟨[2, 2, 8, 8, 8, 16, 16, 32], 11972626765194646468137557879293868634364271531130972, 1685796562653427813730796941625304182238337452009899123022256020482824745758869404520431104613827847853149089287060216944355541144994374075642721127628800, 1685796562653427813730885841362797802545917826659634808425202340493607511550136066853891775740327146693371247220276842296559329367754704169069189703663615, -206⟩,
  ⟨[2, 2, 8, 8, 8, 8, 32, 32], 11972627122006686616707002850098397400202781151723620, 27459197187303661515987819847689793041640941729271397112410796139974792487742496665947395670503787359790582102042755727053051605491753199750524748163897622528, 27459197187303661515987819936415984958474890330909738191462822544068527614161458103461473586676130727481083843879865133945608599432789527990521272230377160703, -49⟩,
  ⟨[4, 4, 4, 8, 8, 8, 8, 64], 23945252995171184861198205148967891169326270169219180, 209906172743927409036009988331631243816630150271940043102166636167496675436957758791837251205994168160163886106541732097240954343645924504673658039435264, 209906172743927409036010010035421456741251996866913810480048275652914484412345686924136070533168384121664497515900157876170601954242765192915851847069695, -40⟩,
  ⟨[2, 4, 8, 8, 8, 8, 8, 64], 23945252995171184861198205148967891170452170210279534, 419812351731345964441175009814809567158958693507930946504248823543757444156947307426157517696812654290224267381608252670718155945658168852467345080188928, 419812351731345964441175053222389347445694366486409350565165186269649798831328709931580310862054021693601043264464928351028638869633940754318535651942399, -42⟩,
  ⟨[2, 4, 4, 8, 8, 8, 16, 64], 23945253173577210252396495337472827124799422192418930, 13730434945763874568141051022037451224592962514791417936729319526761921737981143478735928596724825015486167495660546606405758437656142789893173657746540593152, 13730434945763874568141051066530346868159623592665062540911162361548647141299630513765314242111908531734286908722642151788785609554287438551021218263774265343, -407⟩,
  ⟨[2, 2, 8, 8, 8, 8, 16, 64], 23945253173577210252396495337472827125925322199924852, 27460866618137089307059833745812417172697921158894695433281956252288181797738109211831447692115175744562061126382261303859361284894305587823142306231126851584, 27460866618137089307059833834711224024107718811448715968841857748525678245723718453612239660528892853659681652085742762279847907638083413476616986416417595391, -121⟩,
  ⟨[2, 2, 4, 8, 8, 16, 16, 64], 23945253173577220886223630743678170269907216584671352, 54921749603227318745687886235728605795936564231083911346595432111646634334303398817556972995233451580052314213840629108469295199068774796210527258501663686656, 54921749603227318745687892092128738769319944077485667933171664186484642184893580058434498736086485543386032749410722142357071359064502382313053603720213823487, -556⟩,
  ⟨[2, 2, 2, 8, 16, 16, 16, 64], 23945253173577220886224264569129400125007642981564542, 109843492659672830226439608225175213790971663296675196666278547968093890964010596606757253749718572850323875475703332290141755653475673024430877392849954930688, 109843492659672830226439619942480395281001589147876733269490579674187661370955939509144843323508154459221109727576912395157272690307461247587404012110517108735, -126⟩,
  ⟨[2, 2, 4, 8, 8, 8, 32, 64], 23945253530389261034793075714482699035745726205264000, 7029566231423816488652303447651865416611816339279109572703207088118314055374385035319206705195693823470490173019676631854848816639340959439224401710785583120384, 7029566231423816488652303453419757197873590350237793148523763771857570556696668773951179181755407063964063363905154253341178740344124593079063948105001665036287, -421⟩,
  ⟨[2, 2, 2, 8, 8, 16, 32, 64], 23945253530389271668620211120688042180290570610540678, 14278913237351279650840837880340832539880429306012534510768277817187976355299982299327197053842557485705295662618546343556773746104070145656624759248168993947648, 14278913237351279650840837983269445865581474139929030278590245235567925489468892142382226482232237687812761121025013692645202315707718800043985406114231778017279, -404⟩,
  ⟨[2, 2, 4, 4, 8, 8, 64, 64], 23945254244013362599586236468483553388329155795353756, 56236476076116038288741376083811572956470678859600359428960498529824152719642745822866213947151813928769223166653572247226855301115598874699341320023239376764928, 56236476076116038288741376134965575587049627742880273139307781768607585881828186985071414827312403208626707393528786895785520077684089053169288921259901032857599, -305⟩,
  ⟨[2, 2, 2, 8, 8, 8, 64, 64], 23945254244013362599586236468502442857075384277532830, 112472952126044950689989874135082677416233973475584888415817713181838315618855543897419929655001873016955773008391747984615018259945911559462732475853381916688384, 112472952126044950689989874226032005337770389159910386624537463260968816502026649307713927977587125086636285843609293271275753608815659358206689437646890544914431, -75⟩,
  ⟨[2, 2, 2, 4, 8, 16, 64, 64], 23945254244013373233413371874688896532874000200630434, 225385251328550956775493711739651172234677094456796283223935754577272054337406414421133041161796428465201873670199027643237399104917120202141082003999833146261504, 225385251328550956775493712661172816537003959619628985544879199633482525885622722609858265586275084264304900847059879250792597225291376082680473695473562931953663, -405⟩,
  ⟨[2, 2, 2, 2, 16, 16, 64, 64], 23945254244013373233414005700130681653882787366699176, 450770073607197000367487273116929081185897536699034922814600182659412613681101690393300320383692836049738382744522562321191391972364129336324710864746931994755072, 450770073607197000367487274593699058640783137712906713249880779514989778239028703858405617073109432409734648437822571365217159099710000630706466122374010485342207, -53⟩,
  ⟨[2, 2, 2, 2, 8, 32, 64, 64], 23945254244013394501067642687090138088434999800889520, 927901399226775052818585374487913793300142120199734853932622762523059613537728921356808538684195092544514380189012664528628196903678911634031759754621471541952512, 927901399226775052818585377782141392713818009635513002255675900668943866789493099595407099400901181769310021401487213557759240781923852954253035026844637581541375, -104⟩,
  ⟨[2, 2, 2, 2, 4, 64, 64, 64], 23945254244013437036375867399185895741034489295405260, 1799565517869678380897300687076951603814022744064359077115873191117592258660681979353433087069297120065238281489288243037284410803509889833326300609764979072040960, 1799565517869678380897300692915836305241917254480488754160746333040271991778091586759755386122572057437339422306276921183661171684412663986294058271314511958114303, -40⟩,
  ⟨[2, 4, 4, 8, 8, 8, 8, 128], 47890505811936333697370350877736494442663960358420650, 13730014724475520138946438443374145945431165903668791866115179829464582108452850613938265417423670604847933898506747754702891844007507853068015301592128421888, 13730014724475520138946438487780311045892384639886761651020436547477009968616459809609434925428378234881176429407646789630874445434048438075539643392040370175, -102⟩,
  ⟨[2, 2, 8, 8, 8, 8, 8, 128], 47890505811936333697370350877736494443789860365926572, 27459191460499643577228018644404190829929562066334501378815166148313494690548517357322794937166141087184367342233024122083879961454604555026232861426475597824, 27459191460499643577228018733129705825456490765183217511733255838969450479128425141002612264226350537796560279027114441127489710658998744463735761638162161663, -24⟩,
  ⟨[2, 2, 4, 8, 8, 8, 16, 128], 47890505990342359088568641066241430398137112348065968, 7084472862924104291336762105488979598115070777563219349873733476742891821782555946528381475187525770472022077542273121399388599978874982459662626522757232328704, 7084472862924104291336762111433802365935892401097197858707887740945840072351690271457790445136659198742068586041250527860233184411878234544674568358015660982271, -400⟩,
  ⟨[2, 2, 2, 8, 8, 16, 16, 128], 47890505990342369722395776472446773542681956753342646, 14168942478640704737567982159899760446019808958015724830619443303218439898036388380820004648052404999386374483746101731171902387083942134408340420832140594249728, 14168942478640704737567982262466540378450401527771336619700525490716255152989344653422618053491642966262685321592031216024275326885511527213086512020054096216063, -217⟩,
  ⟨[2, 2, 2, 8, 8, 8, 32, 128], 47890506347154409870965221443251302308520466373935294, 112692518500014354142653223860879232413536428260785924437168506849945907367330672613749208802106198582882742352394264195143819721106633297670579196009584909090816, 112692518500014354142653223952538369875070754376488387815726527919486711882459887967699670171695576602598466375601143461118016662177187140874494467457940497367039, -135⟩,
  ⟨[2, 2, 2, 4, 8, 8, 64, 128], 47890507060778511435758382197252156661103895964025050, 7198702383799470690217709556986323692242143800154752306111101836039290214414207051788402960633826240877295073536697609995265108053994131990553633158661019787067392, 7198702383799470690217709557812152276744892480972655945768820830424789129880847647863889021561692459698753766867533834871029031368629256394277932599741638282051583, -401⟩,
  ⟨[2, 2, 2, 2, 8, 16, 64, 128], 47890507060778522069585517603448055071557101138477280, 14427280152281544971095538948942960157742343704123933322494505055423986035943793211127726488121075714313593491708767809247586984731721256239526462407474245829394432, 14427280152281544971095538953342150004185515332542649055432862697502798571180914101654736971505671147153445297147864881862082024971192902793027978050201488480796671, -192⟩,
  ⟨[2, 2, 2, 2, 2, 64, 64, 128], 47890507060778585872547854671591691550456335380250890, 32392179320763618366239333222734515721411619028774656263705991562429973786648570066447127436505786722885011688211814303553118195803199269453946358157781498360496128, 32392179320763618366239333234390941112962066015557005965324046468364357623244478460264371000617767360339955849002255931108108331123962851749499424187583521447215103, -26⟩,
  ⟨[2, 2, 2, 2, 8, 8, 128, 128], 47890508488026714565344703705282199570234522898268440, 57587853958459013662612343445342587393117317781229575830571640345551887590422456336151995504433517304505838922760800428799881682894316548827028052058888343490920448, 57587853958459013662612343448383385342784170996926221806061637165192508567529102556951418330103134642873786766794783694171576323368521938464145612083055210428104703, -52⟩,
  ⟨[2, 2, 4, 8, 8, 8, 8, 256], 95781011445466631369714642335273700989339340703269160, 7057012436112825026993528739484632586975415143766913920915871917601661664498836211662471900481028984972983803836283843766825981031886186465618489150951437369344, 7057012436112825026993528745251831200796223064702596477151424524657904712826071322385398501585319307090303322701133974842007640323282336104872122053151223185407, -103⟩,
  ⟨[2, 2, 2, 8, 8, 8, 16, 256], 95781011623872656760912932523778636944249542705938734, 126531952289895880952853204320995116368441560508586061882881241037676286933787920255519734534328466644381284908885328208199851928430963189992700330585829809324032, 126531952289895880952853204423301308669890397009737822802673485107342521632830987356674472762032159072838506004575053156511697539955021581620997822746777400377343, -140⟩,
  ⟨[2, 2, 2, 2, 8, 8, 64, 256], 95781012694308809108102673654779918473124687091073368, 57614218321226505618686861563796996088303092324939495041800986658149563642105713506473897135405763210978233821397990725451556886824751973139012886976637553881382912, 57614218321226505618686861566834982565767421481932501480488383760526693707439560845223818292767636666088373589204727098224004142102679332500520305935103588032315391, -100⟩,
  ⟨[2, 2, 4, 4, 8, 8, 8, 512], 191562022712527226714403225250329224613380922957365796, 63279775012578593645984854648719382660515478121526456427107250688539269045668188404688211464928067555165846713417178244274112922999368366447134456151130113048576, 63279775012578593645984854699962111694240597156003054272077299945908980415868554842310296022478925960925960717730690396220215851190678274349373320841128023416831, -209⟩,
  ⟨[2, 2, 2, 8, 8, 8, 8, 512], 191562022712527226714403225250348114082127151439544870, 112500413411653860603430983695987263661043982952325963255864954226930707045158657669552036931447161670774014047905931635039207415269463043739674301234243262480384, 112500413411653860603430983786936591667198790457036704715402389547407364608722023865204021005813734352268173703244426870661336139695652356733951100374460359761919, -35⟩,
  ⟨[2, 2, 2, 4, 8, 8, 16, 512], 191562022890933252105601515438834160568291124960035370, 7437323010961940159337613618024692185036761485569769300954931187279766995201819066719532806014001003498634993168818394524236236739013671523907191727620833912291328, 7437323010961940159337613619043589994236790804062859007619349424273163933336080663402624963752854614791387166616344408602632602136209644985059590185052907491024895, -415⟩,
  ⟨[2, 2, 2, 2, 8, 16, 16, 512], 191562022890933262739428650845030058978744330134487600, 14846530544224827058329645046030693492672466604005858296227182535621799344299082965493961503221975227917519300951422371223796039624253361960365028064521451665883136, 14846530544224827058329645050407187988756276040706647599241120671032593896321358829014843109932529016548551459910638464164361802132439695697645937251097761680449535, -103⟩,
  ⟨[2, 2, 2, 2, 8, 8, 32, 512], 191562023247745302887998095815834587744582839755080248, 58486103011521248208884412793376809233437007276184901173208543006129454158918656031131742905019497461398855991037261761748493851897452847661737113703813498617724928, 58486103011521248208884412796778926947193851391940232783092975522978129906676659087638435525300805005059189605326715985777090145901755321320636125192498292203708415, -105⟩,
  ⟨[2, 2, 2, 2, 4, 8, 64, 512], 191562023961369404452790939657128716638643759639167572, 117000328176153922798284938727190005326010711638292740579537618785314796756915133703075790994078187901724506728635349335918406706461394081408822094879000212298268672, 117000328176153922798284938737344494973269839001974138000277601366424656062619175112937959327751062108390162595832596693414449091737751389620339717102138600808505343, -207⟩,
  ⟨[2, 2, 2, 2, 2, 16, 64, 512], 191562023961369415086617916606971252319835709960618586, 259141830395964790910001695984252366846782524889150874206326767918402537489345545123194369874884013180125633195575701147667484833129474855641526832368261976763138048, 259141830395964790910001695997907565471683354222379413844819872047805819128656836391534241333829976797366451529309076094742518521622623529269919684666300882038546431, -42⟩,
  ⟨[2, 2, 2, 2, 2, 8, 128, 512], 191562025388617607582377102708805396818513131720409746, 464293181768158799628592180702170221541562670645824194219944623261633819609812683089722074538965250033742796146080777501559816349095535010040190159521287240939470848, 464293181768158799628592180718890384702451835733357433764166903036694792630954133465204565424489057004960040394807002066042149270755058336081096571400535407381700607, -42⟩,
  ⟨[2, 2, 2, 2, 2, 2, 512, 512], 191562033952106818384524680202388315322393583014642700, 921381066763646266202382072089199013451234429048541499974709760630658898705173798838894271387172506870490505850752823150913225931745076430947219759517698899555909632, 921381066763646266202382072106643142845191466585058488483295102357225692416439701353867165250222653283667005444373355450469549771657690461790748642129858529728438175, -5⟩,
  ⟨[2, 2, 2, 4, 8, 8, 8, 1024], 383124045246648417403780391080478050799519494450447394, 7318519596679282233483914550495878820571641356870977037122981127056952474561140731231548097551332732333965733796589393868227528674569915668722296116988015739404288, 7318519596679282233483914551321696526568208552172012138840023074878099828508705424745852957386631226630062516880291514623614143610445056405897994259110804070539263, -140⟩,
  ⟨[2, 2, 2, 2, 8, 8, 16, 1024], 383124045425054442794978681268973542020338057222292520, 71999700329269547081939491092163824248239720247857422673470662586875854922184099293362331906048219413331518083359076326346128616394052090033941927076230915944349696, 71999700329269547081939491096659541979706144980270769673322006390432507875040500406281155238709149725258009532141828203696513014740423464408688646305920884527800319, -105⟩,
  ⟨[2, 2, 2, 2, 2, 8, 64, 1024], 383124046495490595142167947030914735361429437048423506, 489516529263269386812505538126674981769129560736126054233512104707417570883393138839711158309646509572141360287077468716623295035609106373515242825965169705167618048, 489516529263269386812505538143419250524402179058587113874008813055053140851566463066140617404941909716760025348015151834567698701872853270467691543208811171225214975, -42⟩,
  ⟨[2, 2, 2, 2, 8, 8, 8, 2048], 766248090314890798782534722740766258438267948226316320, 57747776284644309819982146626000532766585252854453508032691729732822258945650426335423311306786661549197812938834959614745556102571696362414382737829386439171768320, 57747776284644309819982146629038586006043141644006561636742930919931614598322269599738414392291488008203985582248355082575777724438453877696191485665193466776264703, -35⟩,
  ⟨[2, 2, 2, 2, 4, 8, 8, 4096], 1532496180451375561540043069148635948257242346072051740, 183049555015476302825603785531473386882760801500909233009286992360644141563571162723605967915852059250287407051401381420325536325132924318596533961421451354355793920, 183049555015476302825603785541645934885750188804562665896122562195550987154180490503681599964055063746852764887238142998756471565167097078634779090064624427449982975, -105⟩]

set_option maxRecDepth 20000 in
noncomputable def c6 : List Entry := [
  ⟨[2, 2, 2, 2, 2, 8, 16, 4096], 1532496180629781586931241200880778076748799653990895650, 710603433848097868664924557289000834608468659835787732198264342694039745867061509116892476370109560886830007834564625384710745623465324635878894972817652630918529024, 710603433848097868664924557306278734038745672054419734560169077966783710653599110490449471962584174197814686583819353592705534768217590422272473979881609466426171391, -42⟩,
  ⟨[2, 2, 2, 2, 2, 2, 64, 4096], 1532496181700217731303060590457153685122807720310739020, 955569289960974911708958379032502546823923667927327092870600483622754302134624023655764241728466418058643201418559838124169435710186989253945408624415760802830614528, 955569289960974911708958379049973690327848052399687736749308698511764338608654168349814985141147616257904021695603460389260788325915599207122890239240549670775169023, -7⟩,
  ⟨[2, 2, 2, 2, 2, 8, 8, 8192], 3064992360724345087055060237333463750286938674076590106, 568662703630260022787252067371508106961129715753362262423935504378136270196876066808326742723531804343750003104077041143573524829414479480690676318861356711289028608, 568662703630260022787252067388361635518018994594936954964711663229122136821176355791263491347276172532889502077186878648968492453665555943726897489789951962012196861, -21⟩,
  ⟨[2, 2, 2, 2, 2, 2, 8, 32768], 12259969442362162232169793845625953399889780860910600212, 1727582897104587410999246786951417033805963693427935987110690139882945630977851342202511623463894089145569629683272023727311974165309811080579269829452222920371732480, 1727582897104587410999246786974630445563154638494855016225113284698865118683378917293024548501519851363990168113493588146798001201638836128136843748461315325987659761, -7⟩,
  ⟨[4, 4, 4, 8, 8, 8, 8, 8, 8], 50216840821498048009399321828474386283325397978666772725820, 3895584260777704305975901554789648650096861064433767121868798886093383534812989586577183543469516911417316476960466195370173347611162603332634214847426132537243565293568, 3895584260777704515882080542221787217341540552972889152179478267474461393407256861454883188425128518754489062253867180688551739804510424307705666569810128637847315869695, 13⟩,
  ⟨[2, 4, 8, 8, 8, 8, 8, 8, 8], 50216840821498048009399321828474386283325399104566813786174, 7789325766465163718713403913006549122024329100927877778684679702704225260952936131722684407874005669139544346315936900581704229116548876200115811807034182703372067405824, 7789325766465164138525755644352699633912801998681205851273865518274370358306458354795915300693705844377612238238330099091730217054260782434285885582525921879924644700159, 8⟩,
  ⟨[2, 4, 4, 8, 8, 8, 8, 8, 16], 100433678649839315517119014109371136271287490801542291783746, 61855859623025204557580704914053025013636916073957303880413695896232948985704116061529799040469546603338826261694287911620226465763796645623042881755513127667366020511694848, 61855859623025218288435872428226426237707448882553985252231395699024941404477288773426079170197711921097711386230056121017612320172611101414650129879889787193068963707748351, 150⟩,
  ⟨[2, 2, 8, 8, 8, 8, 8, 8, 16], 100433678649839315517119014109371136271287491927442299289668, 123695646736153293156336092035598540417280386158224924072635840390439168316161950715692461754133917650149089687857805158076773342153012136929024630293476940893866459955986432, 123695646736153320617203528526583324776806090656382781397994967979963971694909356735638294414086961483671046790041503974280084728314163602048418748863501252641545064992989183, 40⟩,
  ⟨[2, 2, 4, 8, 8, 8, 8, 16, 16], 100433681642995917612762618630889352367362899968753531879496, 31905713831961732445732296774604903140535148877015857310030597387718256037002212018804245423354292829878861899728736289518769963322622222239886896966404956239514728782962360320, 31905713831961739557668145426467961110117350858929869829443577073317077218351297709547966585565440835556522584153624982917032956824966066898225573388043316189916676767063474175, 332⟩,
  ⟨[2, 2, 2, 8, 8, 8, 16, 16, 16], 100433681642996096018788009829179540872298854878955534549070, 63811365378801414614073135656365647392648172269687354231542406144688002160871275182808099972156187708162829804520423731470177811290869204510051635448201661294885768430396375040, 63811365378801541255868892127537555643047650569698481997665561164690056829359399848368452405029865120833963911714122703877839471631150307540344255813936032713081165535080611839, 180⟩,
  ⟨[2, 2, 4, 8, 8, 8, 8, 8, 32], 200867354306521850532558398671164636247211676447293296345168, 31782208383349463688986668817244364230579444222843396088341933432951387938926429532566882657637176728084197685586220488881927313477110808275588134638784734852473132454202310656, 31782208383349470746012512739829101866483856461682231232993618979944138239120388188722251482737174648726396856031495249261206251153789673665416727044208263761211197033533145087, 161⟩,
  ⟨[2, 2, 2, 8, 8, 8, 8, 16, 32], 200867357299678452628202003192682852343287085051554549465174, 570839083161032162060112406576128987370387597979188971021941167455644141665682776854464382937944456528035232889729081931024221155278753013561088107821482596401799404630182985728, 570839083161032288839331909325019383159290072633339122456423872504725079041390882760356372179739912108530964281273080880392198098662200135712080674072463884083499980613446795263, 245⟩,
  ⟨[2, 2, 4, 4, 8, 8, 8, 8, 64], 401734705619886920563437167794751636180170578429616869867628, 284987719374797014587567030765673105788058554170480182048522662412151409913095745316862521975270233104951043292532731859655651783925805106490636965296630632685084775755773116416, 284987719374797077894801256491992762054170438031992386937492209026399168010953082570140015062141075686651983547106229460528172597602234299431225961382281125253340214777849315327, 402⟩,
  ⟨[2, 2, 2, 8, 8, 8, 8, 8, 64], 401734705619886920563437167794751636199060047175845352046702, 506658297426040394867525284400238544663327627266709511445861782785988693846543298600093936532106920399067486562685827495388308953022556674360272495794907402344503757730970861568, 506658297426040507367938696874079597331107425652773735532204070806771713857848406194602638330315380200814301260405498732282508687749891311661236847835041563167086694619005575167, 68⟩,
  ⟨[2, 2, 2, 4, 8, 8, 8, 16, 64], 401734708613043522659080772316269852276245987033878122987634, 130750976035433256813177211770685311580282325021120201009998912769072288386658994208333979367863603902674615204510472599630071418018376330546069170126339266841760506137975843717120, 130750976035433264370702829917094293305039712050995554442200142637571194129825853212544740467233922587653814145319455332745609777277987369954313286792676896424362912784052461240319, 984⟩,
  ⟨[2, 2, 2, 2, 8, 8, 16, 16, 64], 401734708613043701065106163514560040771737207852440894832760, 261501947210002910456209161854248322847674318541245870123622553789590862056954067255580237248795985776524737815609678159636310605132239657749005429513551217838208508055530506289152, 261501947210002982933924374726196999957626985438112480691504463333272817074816117859976903408698971974468268488078199116290369723987439176599818109780791199733590292283037640032255, 320⟩,
  ⟨[2, 2, 2, 2, 8, 8, 8, 32, 64], 401734714599356726850367981359306284458952070713711418933376, 1041558794120163345397122949287484314008395954261641563092376054276423407136523404637419599428119236885135756498973070198100281356831534146059174874844597323180027114816787965804544, 1041558794120163404044905675503093849408825608248946942562357031973867971025617604132258596082361158426944891830199694546764356965119943421789463367181773387815316200104267765252095, 260⟩,
  ⟨[2, 2, 2, 2, 4, 8, 8, 64, 64], 401734726571983135232942399445062236117638779550868304822428, 2082990971982124124473312179326371091482938552580350373188369227393531475994188512475674854204742846127148117575954340270680839965737722377561917359933007923476559202515526862503936, 2082990971982124307551436713029989305950569730526203083560235999847466491194571275064194849040423710880676498578274571037022629826438638487822604052021315978599355100720905167306751, 390⟩,
  ⟨[2, 2, 2, 2, 2, 8, 16, 64, 64], 401734726571983313638967790643193968259767271108176223666338, 4684425959093091827209091256858572072724177475764686697749083397973427744611542446703091432666048698510278441857762542533141805125803771820028159325614772423738037508250164202045440, 4684425959093092566640284166855629829902795272922998458012189685954616098039867133355587102346090263559939930358561674380591564296892390417755802326593341352538773669048260132601855, 147⟩,
  ⟨[2, 2, 2, 2, 2, 2, 64, 64, 64], 401734726571984384075112162462583544635375645116242543509708, 8299039083251133240507972421025810058190872343079463676421671898656982607149172840135646944308591681009216064047796139133266578813425277720156369875648160022440382927795574324330496, 8299039083251134196077262382053326181835330185922588688891919921296200341717748971498867733687261733642024211179608735995249125969826383536847862008114619323281851169889327957409791, 13⟩,
  ⟨[2, 2, 2, 4, 8, 8, 8, 8, 128], 803469408246617060625194706041925636083867320449671001800874, 130213953274156760606971731135751558403518373629270531751316111129912322055330407731127045618820850529272155457608268503068193122690491186833491272759195735785107321035609786548224, 130213953274156767925492295399523590665932402823594356361023031580372826743707362687473614403969219585790600263555490866760709594545909257743102280810126487730442616788151001153535, 257⟩,
  ⟨[2, 2, 2, 2, 8, 8, 8, 16, 128], 803469411239773662720838310563443852170497994962293024096432, 1296808449603015574390310209768197598677571497628503246909733439156568867314745336180347871321533942079493271567330620155291882229272946999379667253991813601563214709685818729955328, 1296808449603015646537632865939359616074008690306524491152463797999355460392789513409590518984908098858521057697821943749667484521503340940705841361362024389113495090172134743343103, 259⟩,
  ⟨[2, 2, 2, 2, 2, 8, 8, 64, 128], 803469429198713275294699937692077779658528058218028352930010, 17149326124829709713417586861754411361442727647202078216646128245713601783213676776932590928192173105436126253989107784992929930366551909506390924389531639946914663717350299056209920, 17149326124829710285714136058775839482618578386948624562291679988692874762017820033200115967202014516914766096748582136138156833399492815556053019924803945176395189762960245626241023, 146⟩,
  ⟨[2, 2, 2, 2, 8, 8, 8, 8, 256], 1606938813500077340748709782536273635881816070961090055373096, 1038107032922185059376376085344672129080574984752363192655621334059800692283940666416876173721500248096498847197503388809813838187513942902533863164409110895251641941187583151177728, 1038107032922185117124183371144973790480112687692301129832546420225835461737079302345627450929656822403503264358730585999447767163330392736644417322718445218475043758989375942164479, 68⟩,
  ⟨[2, 2, 2, 2, 4, 8, 8, 8, 512], 3213877624006997900995739935524652722770988113461418456515108, 3255738686399240996196106145492546178971252216520784078945567320139974480634334364133803351697694047581468739769791970516338480656397605687431993163606872753733611577314844050718720, 3255738686399241179295635164821783846771025621040975118906957528290176917806040142031453016814236027604802475761709803127021108692484173943967413058946036543630339174959074164858879, 278⟩,
  ⟨[2, 2, 2, 2, 2, 8, 8, 16, 512], 3213877627000154503091383540046012482504256058712785625809450, 21062641160303887841902214817871809445971623441052857809523855356835537744649846990184645814125789791759258364388563161106244527834200737408758792645523295658615486053349800905015296, 21062641160303888646103656795776995117718241674599380912007091992428101618196901880481642722441583314017417068759915377238282227999295637264911154827078635496105705530608707109380095, 166⟩,
  ⟨[2, 2, 2, 2, 2, 2, 8, 64, 512], 3213877644959094115665237191804770224426701154885207448355412, 42135412973852114045519547819004583640847085862164901256010590736448640559640057525648587788039048098641290649398735943279828887580206679347077855981559564861388836320086812526641152, 42135412973852115807328911855053996053621955551181476781824175680171738846697979114003401548603041239283751941046542169216209001841066299614786418787298534592587686713461770394001407, 56⟩,
  ⟨[2, 2, 2, 2, 2, 8, 8, 8, 1024], 6427755245020839021489800241501886265637754590209607571866658, 18543147698436937283352322640869876393586869100333389896855593692055104751001433279223690874982370080725384305794250401658828331368246370907119471914946775226554656183950495683969024, 18543147698436937852183721808829948783974901718931657355411456824632557932964745875375722870537538437486579098032521104798259665481628668435021315348596265400231325154505452223930367, 56⟩,
  ⟨[2, 2, 2, 2, 2, 2, 8, 8, 4096], 25711020971103885744454154101995886706361190875362961070755868, 64317491317655390856942321887212997840692916599757771949932688610205118576900076269195459258680108811467067242475162232327124841668882517272246559928766437149448317952723397617123328, 64317491317655392699641175709674446285104357639848705725522695564950893299015583652045233190455032701604196287983938411573468362202064690343823621855404254647287397956876578771181567, 28⟩,
  ⟨[2, 2, 4, 4, 8, 8, 8, 8, 8, 8], 842498835516731016530110461969151557617173683499453816710730088508, 22241403449202122257626506149384623769426711804819461783976723287141899069173187664702429782356476337384740672236572230017638009764207115650273649110850845362647934466232091046953615360, 22241403734313509573336955505372377021534601135595571479460956661729177834762428314429961510692133593136156419491398239837862323847187837017923542945000145131588699102686989629710663679, -115⟩,
  ⟨[2, 2, 2, 8, 8, 8, 8, 8, 8, 8], 842498835516731016530110461969151557617173702388922562939212267582, 34656754031294053189495630477548577933255950931688832988763730017576332280920608838730353272806210889895028748977584191251364301781839147371471178614519824714334990422009407541820260352, 34656754537952350871679095389527434944823871875002353739765483946507250699975726075784013732269555825463868166069273183949978730355422909029715100067190934985867619547403652423649058815, -20⟩,
  ⟨[2, 2, 2, 4, 8, 8, 8, 8, 8, 16], 1684997620816621211562172914538981286759961102562978400983203184706, 4467667226578236450627471199416089858782872509760929021992124368472694543769558639800465387803976136403862594973562443290587752098665746944293177301395149510875536734631910061885381148672, 4467667357868578270332441884167658755431378016137227803922209261496204645886430596824086603809224967011556960399886281375603320989558791470732695386576922595767718116760898817301277573119, -384⟩,
  ⟨[2, 2, 2, 2, 8, 8, 8, 8, 16, 16], 1684997671033459039903440422258673567656711081080336569269470888008, 43658480733552621978086771402199816229237895090926570023147909271796771813442332648673679361197316823411365105110489890459458128396377229664983723214655947155079042800127651817969988665344, 43658482033052034776026710349147205741371214850251763713413427343223716674325547833069451890583976751917757442952948593665408311582419072428031609024561011498603467479069180858902427729919, -211⟩,
  ⟨[2, 2, 2, 2, 8, 8, 8, 8, 8, 32], 3369995191416401601626297819678640745045535931245294040838939082832, 35127342292929708838934605628554065137069970433994983272718437524021889834957323925797251249813204036997664694902398591150961371074999445985588013315707021108157224927969565933882371473408, 35127343335090134202076986799850656021691813542548881586673569227877100556930207981475427158610760509246481595675344311250328583870702513638399478055257321207742842529816257535145465085951, -99⟩,
  ⟨[2, 2, 2, 2, 4, 8, 8, 8, 8, 64], 6739990332615962381754547629957959661299772881884466798040704876652, 109711863796231411905321339945477919661200754397695714056077181186675359324857639260201406467905761247765779898679077249729989427985543207372430446814026283417517787303758823323193762119680, 109711867052195161116287238313480587971621022373747411069939296337629400079731872668095895837488103412626741187015671654816246160544824054717295556125182300758171497637784508217632011321343, -546⟩,
  ⟨[2, 2, 2, 2, 2, 8, 8, 8, 16, 64], 6739990382832800210095815137677651942038066507039095705072119578738, 723843354818575270367749841301009084822806774328282737446973662645721177835327210040814484687090714178133080453128511527730563866622511869183124379382765508626684357194807245187943600488448, 723843377567178521173930259190882875888586873881194918933969204418694737494035637089825437550246697136135696460102601279616456568157153121272595308240425356543714399178538622217249433321471, -326⟩,
  ⟨[2, 2, 2, 2, 2, 2, 8, 8, 64, 64], 6739990684133827180143420183987830257067011780804293811479414571164, 1413557906770716354042101502801782745527923213283897311636843842747237224528235498372181343628626855376326008150788767886219017931324811381990750643009905180366865892250815463693784478384128, 1413557971728621330419875652460494896970939049845200842290317362444785063704733154401034499118084925440153216831103332781396374683765815125211195251371777136782038970198596967160484533895167, -103⟩,
  ⟨[2, 2, 2, 2, 2, 8, 8, 8, 8, 128], 13479980615015083942011047250516597494283615871585204059976549531818, 622204788513158718362510242095128688297015835320037908623528032359691952620354524870248348253616438072534418362640381093433842444569289811849718636245991352958712805207746398794032105914368, 622204807089484244342055864218866184080434058831309766227700098322977975226452239096764691890941330806264346176254111599389689103689079303353945461042595434851333613863267093960432067543039, -102⟩,
  ⟨[2, 2, 2, 2, 2, 2, 8, 8, 8, 512], 53919922309409813303550044973860449122785857332627052295810424242724, 2158136888828858211942692867686600205561677302928243375365523804548302157340530379969532732404152120866972528027060342813588712255289284941800422682363718259213437422259036460152726744989696, 2158136955220854047707473587597338314722473000696006808499198993445141240123047436834749314282209445848178304419227732245920603919723991161797523387428345610326488449721049122529308777111551, -84⟩,
  ⟨[2, 2, 2, 2, 4, 8, 8, 8, 8, 8, 8], 14134785785711503394956250254426702988031325814759646619699490334076567612, 122526481430283563000617401520271495541566195263022849698171674064677799900623660282141213194558313958899085462181490430706972050622875532179636900676133681813408060102448521608670937780060160, 122636208102807307929120277882363077239476177478898847167236433039133734306203078142525317117475077968929766401064924902069818949755644145168283432511577992868066954738306609021826729557098495, 155⟩,
  ⟨[2, 2, 2, 2, 2, 8, 8, 8, 8, 8, 16], 28269570728924171273181483978742944006911094170801981992144297340799287362, 775258464322521453167542831437354189972091562755126394453886228627415897553036977785184403485568968321761486197075612179745932247577467003609338935187173114019381907557310645814863388135653376, 776021518165701878671089597293570299349242914754437015394944827408506244491139863141942402563124882295063366761957536491363724510978820663179143089790874122556141536002608394643423009240514559, 80⟩,
  ⟨[2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 64], 113078280388200178542532886324640390112214334906239517064237803599942385772, 2209932174160750809029317496511078610495157558198521216374296375857461409116703109088801517981851771767779868699709791041114841349416227780403632826740447497434559920393253335196392186869448704, 2212159911438550625503964588233880640712244080644411128277040207441465305765132654874918357502879848759145438926476634700147089341698045365490104244431886986608185115013386322924545896341307391, 118⟩,
  ⟨[2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 8, 8], 237142368375397391853417716024822006624749953333467610330463488337928120835244092, 15968542161677683265244100619951019637126299775369959757027173812647463085230370852770694839610799899225248083507580425587410466524814032993884314619027749658881981360260927325290059672863113216, 18249762470488780874564686422801165299572914028994239722316770071597100668834709546023651245269485599114569238294377629242754818885501751993010645278888856753007978697441059800331496768986415103, 2⟩]

noncomputable def cert : List Entry := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6

theorem ok0 : checkAll 16777216 [] c0 = true := by decide +kernel
theorem ok1 : checkAll 16777216 (c0).reverse c1 = true := by decide +kernel
theorem ok2 : checkAll 16777216 (c0 ++ c1).reverse c2 = true := by decide +kernel
theorem ok3 : checkAll 16777216 (c0 ++ c1 ++ c2).reverse c3 = true := by decide +kernel
theorem ok4 : checkAll 16777216 (c0 ++ c1 ++ c2 ++ c3).reverse c4 = true := by decide +kernel
theorem ok5 : checkAll 16777216 (c0 ++ c1 ++ c2 ++ c3 ++ c4).reverse c5 = true := by decide +kernel
theorem ok6 : checkAll 16777216 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5).reverse c6 = true := by decide +kernel

open OMA.S_oeis_a369713

theorem cert_checked : checkAll 16777216 [] cert = true := by
  unfold cert
  simp only [checkAll_append, List.append_nil, ok0, ok1, ok2, ok3, ok4, ok5, ok6, Bool.and_self]

/-- The last certificate entry is the factorization `2^6 · 8^6` of `2^24`. -/
theorem last_entry : (cert.getD 642 dflt).l = [2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 8, 8] ∧
    (cert.getD 642 dflt).v = 2 ∧ 642 < cert.length := by decide +kernel

/-- An explicit counterexample: for `n = 2^24` and `x = {2,2,2,2,2,2,8,8,8,8,8,8}` (12 factors),
the Möbius value from `x` to the top `{n}` is `2`, so `(-1)^(|x|+1) μ = -2 < 0`. -/
theorem counterexample (mu : Multiset ℕ → ℤ) (hm : FollowsMoebius 16777216 mu) :
    mu ([2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 8, 8] : Multiset ℕ) = 2 := by
  obtain ⟨hl, hv, hlen⟩ := last_entry
  rw [← hl, ← hv]
  exact mu_eq cert_checked (by norm_num) hm hlen

/-- The hypothesis `oeis-a369713.R2.H1` (sign alternation) is false. -/
theorem disproof : ¬ OMA.R_oeis_a369713_R2.H1 :=
  not_H1 cert_checked (by norm_num) last_entry.2.2 (by rw [last_entry.1, last_entry.2.1]; norm_num)

end R2H1Disproof

#print axioms R2H1Disproof.disproof
#print axioms R2H1Disproof.counterexample
