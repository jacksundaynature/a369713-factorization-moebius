import Mathlib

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

theorem moebius_unique {n : ℕ} {mu nu : Multiset ℕ → ℤ}
    (hmu : FollowsMoebius n mu) (hnu : FollowsMoebius n nu) :
    ∀ x ∈ factorizations n, mu x = nu x := by
  classical
  intro x
  induction hxcard : x.card using Nat.strong_induction_on generalizing x with
  | h k ih =>
    intro hx
    by_cases ht : x = top n
    · subst x
      exact hmu.1.trans hnu.1.symm
    · rw [hmu.2 x hx ht, hnu.2 x hx ht]
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨hy, hne, hxy⟩ := Finset.mem_filter.mp hy
      exact ih y.card (hxcard ▸ refines_card_lt hy hne hxy) y rfl hy

noncomputable def a (n : ℕ) : ℕ := ∑ x ∈ factorizations n, (moebius n x).natAbs

theorem a_well_defined {n : ℕ} {mu : Multiset ℕ → ℤ} (hmu : FollowsMoebius n mu) :
    (∑ x ∈ factorizations n, (mu x).natAbs) = a n := by
  apply Finset.sum_congr rfl
  intro x hx
  rw [moebius_unique hmu (moebius_follows n) x hx]

instance factorizationOrderTop (n : ℕ) [Fact (0 < n)] : OrderTop (Factorization n) where
  top := ⟨top n, top_mem (Fact.out : 0 < n)⟩
  le_top x := refines_top x.property

theorem moebius_exists_unique_on (n : ℕ) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ ∀ nu, FollowsMoebius n nu → ∀ x ∈ factorizations n, nu x = mu x := by
  exact ⟨moebius n, moebius_follows n, fun nu hnu => moebius_unique hnu (moebius_follows n)⟩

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

private theorem good_prod_prime {p : ℕ} (hp : p.Prime) {x : Multiset ℕ}
    (hx : ∀ t ∈ x, 2 ≤ t) (hprod : x.prod = p) : x = {p} := by
  obtain rfl | ⟨t, s, rfl⟩ := empty_or_cons x
  · simp at hprod
    exact (hp.ne_one hprod.symm).elim
  have ht : 2 ≤ t := hx t (by simp)
  have hs : ∀ a ∈ s, 2 ≤ a := fun a ha => hx a (by simp [ha])
  have hd : t ∣ p := by rw [← hprod]; exact Multiset.dvd_prod (by simp)
  have htp : t = p := (hp.eq_one_or_self_of_dvd t hd).resolve_left (by omega)
  subst t
  have hsprod : s.prod = 1 := by
    have h : p * s.prod = p * 1 := by simpa using hprod
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [good_prod_one hs hsprod]
  rfl

private theorem divisor_semiprime {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p * q) : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  obtain ⟨b, c, hb, hc, rfl⟩ := Nat.dvd_mul.mp hd
  rcases hp.eq_one_or_self_of_dvd b hb with rfl | rfl <;>
    rcases hq.eq_one_or_self_of_dvd c hc with rfl | rfl <;> simp

private theorem good_prod_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) (hprod : x.prod = p * q) :
    x = {p * q} ∨ x = {p, q} := by
  obtain rfl | ⟨t, s, rfl⟩ := empty_or_cons x
  · have := hp.two_le
    have := hq.two_le
    simp at hprod
    nlinarith
  have ht : 2 ≤ t := hx t (by simp)
  have hs : ∀ a ∈ s, 2 ≤ a := fun a ha => hx a (by simp [ha])
  have hd : t ∣ p * q := by rw [← hprod]; exact Multiset.dvd_prod (by simp)
  rcases divisor_semiprime hp hq hd with he | rfl | rfl | rfl
  · omega
  · right
    have h : s.prod = q := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hprod)
    rw [good_prod_prime hq hs h]
    rfl
  · right
    have h : s.prod = p := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [mul_comm] using hprod)
    rw [good_prod_prime hp hs h]
    exact Multiset.cons_swap _ _ _
  · left
    have h : s.prod = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) (by simpa using hprod)
    rw [good_prod_one hs h]
    rfl

theorem factorizations_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : factorizations (p * q) = {({p * q} : Multiset ℕ), {p, q}} := by
  ext x
  constructor
  · intro hx
    simpa using good_prod_semiprime hp hq (factorization_factors hx) (factorization_prod hx)
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> apply mem_factorizations_iff.mpr
    · simp only [Multiset.prod_singleton, Multiset.mem_singleton, forall_eq, true_and]
      nlinarith [hp.two_le, hq.two_le]
    · simp [hp.two_le, hq.two_le]

theorem a_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : a (p * q) = 2 := by
  classical
  have hn : p * q ≠ 1 := by nlinarith [hp.two_le, hq.two_le]
  have hne : ({p, q} : Multiset ℕ) ≠ {p * q} := by
    intro h
    have hc := congrArg Multiset.card h
    simp at hc
  have htop : moebius (p * q) {p * q} = 1 := by
    simpa [FollowsMoebius, hn] using (moebius_follows (p * q)).1
  have hpair : moebius (p * q) {p, q} = -1 := by
    have hf : ({p, q} : Multiset ℕ) ∈ factorizations (p * q) := by rw [factorizations_semiprime hp hq]; simp
    have hrec := (moebius_follows (p * q)).2 {p, q} hf (by simpa [hn] using hne)
    have hr : Refines ({p, q} : Multiset ℕ) {p * q} := by simpa using refines_singleton ({p, q} : Multiset ℕ)
    simp only [Multiset.insert_eq_cons] at hne hr
    simpa [factorizations_semiprime hp hq, Finset.filter_insert, Finset.filter_singleton, hne, hr, htop] using hrec
  unfold a
  rw [factorizations_semiprime hp hq]
  simp only [Multiset.insert_eq_cons] at hne hpair
  simp [hne.symm, htop, hpair]

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (x : Multiset ℕ)
    (hx : q ∣ x.prod) : ∃ t ∈ x, q ∣ t := by
  induction x using Multiset.induction_on with
  | empty => exact (hq.not_dvd_one (by simpa using hx)).elim
  | cons t s ih =>
    rcases hq.dvd_mul.mp (by simpa using hx) with ht | hs
    · exact ⟨t, by simp, ht⟩
    · obtain ⟨u, hu, hqu⟩ := ih hs
      exact ⟨u, by simp [hu], hqu⟩

theorem simple_prime_split {q m : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m)
    {x : Multiset ℕ} (hx : x ∈ factorizations (q * m)) :
    ∃ d s, x = (q * d) ::ₘ s ∧ d * s.prod = m ∧ ∀ t ∈ s, ¬ q ∣ t := by
  have hprod := factorization_prod hx
  have hd : q ∣ x.prod := by rw [hprod]; exact dvd_mul_right q m
  obtain ⟨t, ht, hqt⟩ := prime_mem_of_dvd_prod hq x hd
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ht
  obtain ⟨d, rfl⟩ := hqt
  have hm : d * s.prod = m := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [mul_assoc] using hprod)
  refine ⟨d, s, rfl, hm, ?_⟩
  intro t ht hqt
  apply hqm
  rw [← hm]
  exact dvd_mul_of_dvd_right (hqt.trans (Multiset.dvd_prod ht)) d

private theorem pure_power_split {p k : ℕ} (hp : p.Prime) {x : Multiset ℕ}
    (hx : ∀ t ∈ x, 2 ≤ t) (hprod : x.prod = p ^ k) :
    ∃ l : Multiset ℕ, x = l.map (fun b => p ^ b) ∧ l.sum = k ∧ ∀ b ∈ l, 0 < b := by
  induction x using Multiset.induction_on generalizing k with
  | empty =>
    have hk : k = 0 := Nat.pow_right_injective hp.two_le (by simpa using hprod.symm)
    subst k
    exact ⟨0, by simp, by simp, by simp⟩
  | cons t s ih =>
    have ht : 2 ≤ t := hx t (by simp)
    have hs : ∀ a ∈ s, 2 ≤ a := fun a ha => hx a (by simp [ha])
    have htd : t ∣ p ^ k := by rw [← hprod]; exact Multiset.dvd_prod (by simp)
    obtain ⟨b, hbk, rfl⟩ := (Nat.dvd_prime_pow hp).mp htd
    have hb : 0 < b := by
      by_contra hh
      have hb0 : b = 0 := by omega
      simp [hb0] at ht
    have hsprod : s.prod = p ^ (k - b) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ b from pow_pos hp.pos b)
      simpa [← pow_add, Nat.add_sub_of_le hbk] using hprod
    obtain ⟨l, rfl, hl, hpos⟩ := ih hs hsprod
    refine ⟨b ::ₘ l, by simp, ?_, ?_⟩
    · simp only [Multiset.sum_cons, hl]; omega
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact hpos a ha

theorem simple_prime_power_normal_form {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {x : Multiset ℕ} (hx : x ∈ factorizations (p ^ k * q)) :
    ∃ u : ℕ, ∃ l : Multiset ℕ, x = (p ^ u * q) ::ₘ l.map (fun b => p ^ b) ∧ u + l.sum = k ∧ ∀ b ∈ l, 0 < b := by
  have hqp : ¬ q ∣ p := by
    intro h
    exact hpq ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
  have hqk : ¬ q ∣ p ^ k := fun h => hqp (hq.dvd_of_dvd_pow h)
  obtain ⟨d, s, he, hm, hqs⟩ := simple_prime_split hq hqk (by simpa [mul_comm] using hx)
  have hdd : d ∣ p ^ k := ⟨s.prod, hm.symm⟩
  obtain ⟨u, huk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdd
  have hsprod : s.prod = p ^ (k - u) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ u from pow_pos hp.pos u)
    simpa [← pow_add, Nat.add_sub_of_le huk] using hm
  have hsf : ∀ t ∈ s, 2 ≤ t := by
    intro t ht
    apply factorization_factors hx t
    rw [he]
    simp [ht]
  obtain ⟨l, hl, hls, hlpos⟩ := pure_power_split hp hsf hsprod
  refine ⟨u, l, ?_, ?_, hlpos⟩
  · simpa [hl, mul_comm] using he
  · omega

theorem refines_marked_iff {q r d : ℕ} (hr : 0 < r) (hqr : q ∣ r)
    {s u : Multiset ℕ} (hu : ∀ t ∈ u, ¬ q ∣ t) :
    Refines (r ::ₘ s) ((r * d) ::ₘ u) ↔ Refines s (d ::ₘ u) := by
  classical
  constructor
  · rintro ⟨b, hb, he⟩
    have hrb : r ∈ b.join := by change r ∈ b.sum; rw [hb]; simp
    obtain ⟨c, hc, hrc⟩ := Multiset.mem_join.mp hrb
    have hqcp : q ∣ c.prod := hqr.trans (Multiset.dvd_prod hrc)
    have hcp : c.prod ∈ (r * d) ::ₘ u := by rw [← he]; exact Multiset.mem_map_of_mem _ hc
    have hcp' : c.prod = r * d := (Multiset.mem_cons.mp hcp).resolve_right (fun h => hu _ h hqcp)
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
    obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hrc
    have hwp : w.prod = d := Nat.eq_of_mul_eq_mul_left hr (by simpa using hcp')
    have hsum : w + v.sum = s := by simpa using hb
    have hmap : v.map Multiset.prod = u := by simpa [hwp] using he
    exact ⟨w ::ₘ v, by simpa using hsum, by simp [hwp, hmap]⟩
  · rintro ⟨b, hb, he⟩
    have hd : d ∈ b.map Multiset.prod := by rw [he]; simp
    obtain ⟨c, hc, hcp⟩ := Multiset.mem_map.mp hd
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
    have hsum : c + v.sum = s := by simpa using hb
    have hmap : v.map Multiset.prod = u := by simpa [hcp] using he
    refine ⟨(r ::ₘ c) ::ₘ v, ?_, ?_⟩
    · simpa using congrArg (fun t => r ::ₘ t) hsum
    · simp [hcp, hmap]

open Classical in
noncomputable def upper (n : ℕ) (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  (factorizations n).filter (Refines x)

theorem upper_sum_zero {n : ℕ} {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) (hne : x ≠ top n) :
    (∑ y ∈ upper n x, mu y) = 0 := by
  classical
  have he : upper n x = insert x ((factorizations n).filter (fun y => x ≠ y ∧ Refines x y)) := by
    ext y
    simp only [upper, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, hxy⟩
      by_cases heq : x = y
      · exact Or.inl heq.symm
      · exact Or.inr ⟨hy, heq, hxy⟩
    · rintro (rfl | ⟨hy, hne, hxy⟩)
      · exact ⟨hx, refines_refl _⟩
      · exact ⟨hy, hxy⟩
  rw [he, Finset.sum_insert (by simp)]
  rw [hm.2 x hx hne]
  omega

theorem upper_cancellation {n : ℕ} {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    {x z : Multiset ℕ} (hx : x ∈ factorizations n) (hz : z ∈ factorizations n)
    (hxt : x ≠ top n) (hzt : z ≠ top n) (hxz : Refines x z) :
    (∑ y ∈ upper n x \ upper n z, mu y) = 0 := by
  classical
  have hs : upper n z ⊆ upper n x := by
    intro y hy
    obtain ⟨hy, hzy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, refines_trans hxz hzy⟩
  have hsum := Finset.sum_sdiff hs (f := mu)
  rw [upper_sum_zero hm hx hxt, upper_sum_zero hm hz hzt] at hsum
  simpa using hsum

private theorem pure_merge_or_small {p k : ℕ} {y : Multiset ℕ}
    (h : Refines (Multiset.replicate (k + 2) p) y) :
    Refines ((p * p) ::ₘ Multiset.replicate k p) y ∨ ∀ t ∈ y, t = 1 ∨ t = p := by
  classical
  by_cases hs : ∀ t ∈ y, t = 1 ∨ t = p
  · exact Or.inr hs
  push Not at hs
  obtain ⟨t, ht, ht1, htp⟩ := hs
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp ht
  have hc_rep : c = Multiset.replicate c.card p := by
    apply Multiset.eq_replicate_of_mem
    intro a ha
    apply Multiset.eq_of_mem_replicate
    rw [← hb]
    exact Multiset.mem_join.mpr ⟨c, hc, ha⟩
  have hc2 : 2 ≤ c.card := by
    by_contra hh
    have hh' : c.card = 0 ∨ c.card = 1 := by omega
    rcases hh' with hh' | hh'
    · have hc0 : c = 0 := Multiset.card_eq_zero.mp hh'
      simp [hc0] at ht1
    · have hc1 : c = {p} := by simpa only [hh', Multiset.replicate_one] using hc_rep
      simp [hc1] at htp
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hc2
  have hc' : c = p ::ₘ p ::ₘ Multiset.replicate l p := by
    rw [hc_rep, hl]
    simp [Nat.add_comm, Multiset.replicate_succ]
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
  rw [hc'] at hb ⊢
  have hsum : Multiset.replicate l p + v.sum = Multiset.replicate k p := by
    simpa [Multiset.replicate_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hb
  left
  refine ⟨((p * p) ::ₘ Multiset.replicate l p) ::ₘ v, ?_, ?_⟩
  · simpa using congrArg (fun w => (p * p) ::ₘ w) hsum
  · simp [mul_assoc]

private theorem refines_prod {x y : Multiset ℕ} (h : Refines x y) : x.prod = y.prod := by
  obtain ⟨b, rfl, rfl⟩ := h
  exact prod_sum b

private theorem refines_marker_dvd {q r t : ℕ} (hqr : q ∣ r)
    {s u : Multiset ℕ} (hu : ∀ a ∈ u, ¬ q ∣ a)
    (h : Refines (r ::ₘ s) (t ::ₘ u)) : r ∣ t := by
  obtain ⟨b, hb, he⟩ := h
  have hrb : r ∈ b.join := by change r ∈ b.sum; rw [hb]; simp
  obtain ⟨c, hc, hrc⟩ := Multiset.mem_join.mp hrb
  have hqcp : q ∣ c.prod := hqr.trans (Multiset.dvd_prod hrc)
  have hcp : c.prod ∈ t ::ₘ u := by rw [← he]; exact Multiset.mem_map_of_mem _ hc
  have hcp' : c.prod = t := (Multiset.mem_cons.mp hcp).resolve_right (fun h => hu _ h hqcp)
  exact hcp' ▸ Multiset.dvd_prod hrc

private theorem marked_survivor {q r p k d : ℕ} (hp : 2 ≤ p) (hr : 0 < r) (hqr : q ∣ r)
    {u : Multiset ℕ} (huq : ∀ t ∈ u, ¬ q ∣ t) (hug : ∀ t ∈ u, 2 ≤ t)
    (hxy : Refines (r ::ₘ Multiset.replicate (k + 2) p) ((r * d) ::ₘ u))
    (hzy : ¬ Refines (r ::ₘ (p * p) ::ₘ Multiset.replicate k p) ((r * d) ::ₘ u)) :
    ((r * d) ::ₘ u) = r ::ₘ Multiset.replicate (k + 2) p ∨
    ((r * d) ::ₘ u) = (r * p) ::ₘ Multiset.replicate (k + 1) p := by
  have hsmall : ∀ t ∈ d ::ₘ u, t = 1 ∨ t = p := by
    rcases pure_merge_or_small ((refines_marked_iff hr hqr huq).mp hxy) with hm | hs
    · exact (hzy ((refines_marked_iff hr hqr huq).mpr hm)).elim
    · exact hs
  have hu : u = Multiset.replicate u.card p := by
    apply Multiset.eq_replicate_of_mem
    intro t ht
    exact (hsmall t (by simp [ht])).resolve_left (by have := hug t ht; omega)
  have he : p ^ (k + 2) = d * p ^ u.card := by
    have he := refines_prod ((refines_marked_iff hr hqr huq).mp hxy)
    rw [Multiset.prod_cons, hu, Multiset.prod_replicate, Multiset.prod_replicate] at he
    exact he
  rcases hsmall d (by simp) with hd | hd
  · subst d
    have hcard : u.card = k + 2 := (Nat.pow_right_injective hp (by simpa using he)).symm
    left
    simp only [mul_one]
    rw [hu, hcard]
  · subst d
    have hcard : u.card = k + 1 := by
      have hh : k + 2 = u.card + 1 := Nat.pow_right_injective hp (by simpa [pow_succ, mul_comm] using he)
      omega
    right
    rw [hu, hcard]

private def marked (p q j k : ℕ) : Multiset ℕ := (q * p ^ j) ::ₘ Multiset.replicate k p
private def paired (p q j k : ℕ) : Multiset ℕ := (q * p ^ j) ::ₘ (p * p) ::ₘ Multiset.replicate k p

private theorem marked_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (j k : ℕ) :
    marked p q j k ∈ factorizations (q * p ^ (j + k)) := by
  apply mem_factorizations_iff.mpr
  constructor
  · simp [marked, pow_add, mul_assoc]
  · intro t ht
    simp only [marked, Multiset.mem_cons] at ht
    rcases ht with rfl | ht
    · have hpos : 0 < p ^ j := pow_pos hp.pos j
      nlinarith [hq.two_le]
    · exact Multiset.eq_of_mem_replicate ht ▸ hp.two_le

private theorem paired_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (j k : ℕ) :
    paired p q j k ∈ factorizations (q * p ^ (j + (k + 2))) := by
  apply mem_factorizations_iff.mpr
  constructor
  · simp [paired, pow_add, pow_two, mul_assoc, mul_comm, mul_left_comm]
  · intro t ht
    simp only [paired, Multiset.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · have hpos : 0 < p ^ j := pow_pos hp.pos j
      nlinarith [hq.two_le]
    · nlinarith [hp.two_le]
    · exact Multiset.eq_of_mem_replicate ht ▸ hp.two_le

private theorem marked_ne_top {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (j k : ℕ)
    (hk : 0 < k) : marked p q j k ≠ top (q * p ^ (j + k)) := by
  have hn : q * p ^ (j + k) ≠ 1 := by
    have : 0 < p ^ (j + k) := pow_pos hp.pos _
    nlinarith [hq.two_le]
  intro he
  have hc := congrArg Multiset.card he
  simp [marked, top, hn] at hc
  omega

private theorem paired_ne_top {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (j k : ℕ) :
    paired p q j k ≠ top (q * p ^ (j + (k + 2))) := by
  have hn : q * p ^ (j + (k + 2)) ≠ 1 := by
    have : 0 < p ^ (j + (k + 2)) := pow_pos hp.pos _
    nlinarith [hq.two_le]
  intro he
  have hc := congrArg Multiset.card he
  simp [paired, top, hn] at hc

private theorem marked_refines_paired (p q j k : ℕ) :
    Refines (marked p q j (k + 2)) (paired p q j k) := by
  refine ⟨{q * p ^ j} ::ₘ ({p, p} : Multiset ℕ) ::ₘ (Multiset.replicate k p).map (fun t => ({t} : Multiset ℕ)), ?_, ?_⟩
  · simp only [Multiset.sum_cons, Multiset.sum_map_singleton, Multiset.singleton_add, Multiset.insert_eq_cons, Multiset.cons_add, marked, Multiset.replicate_succ]
  · simp [paired]

private theorem survivor_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (j k : ℕ) :
    upper (q * p ^ (j + (k + 2))) (marked p q j (k + 2)) \
      upper (q * p ^ (j + (k + 2))) (paired p q j k) =
      {marked p q j (k + 2), marked p q (j + 1) (k + 1)} := by
  classical
  have hqp : ¬ q ∣ p := by
    intro hd
    exact hpq ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one).symm
  have hr : 0 < q * p ^ j := Nat.mul_pos hq.pos (pow_pos hp.pos _)
  have hqr : q ∣ q * p ^ j := dvd_mul_right _ _
  have huq : ∀ t ∈ Multiset.replicate (k + 1) p, ¬ q ∣ t := by
    intro t ht
    simpa only [Multiset.eq_of_mem_replicate ht] using hqp
  have hm : marked p q (j + 1) (k + 1) = (q * p ^ j * p) ::ₘ Multiset.replicate (k + 1) p := by
    simp [marked, pow_succ, mul_assoc]
  have hmem := marked_mem hp hq j (k + 2)
  have hmem' : marked p q (j + 1) (k + 1) ∈ factorizations (q * p ^ (j + (k + 2))) := by
    have he : (j + 1) + (k + 1) = j + (k + 2) := by omega
    simpa only [he] using marked_mem hp hq (j + 1) (k + 1)
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hny⟩
    obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
    have hzy : ¬ Refines (paired p q j k) y := by
      intro hz
      exact hny (Finset.mem_filter.mpr ⟨hy, hz⟩)
    have hnq : ¬ q ∣ p ^ (j + (k + 2)) := fun h => hqp (hq.dvd_of_dvd_pow h)
    obtain ⟨d0, u, rfl, hprod, hu⟩ := simple_prime_split hq hnq hy
    have hd : q * p ^ j ∣ q * d0 := refines_marker_dvd hqr hu hxy
    obtain ⟨d, hd⟩ := hd
    rw [hd] at hxy hzy ⊢
    have hug : ∀ t ∈ u, 2 ≤ t := by
      intro t ht
      apply factorization_factors hy t
      simp [ht]
    have hh := marked_survivor hp.two_le hr hqr hu hug hxy hzy
    simpa only [marked, pow_succ, mul_assoc] using hh
  · rintro (rfl | rfl)
    · refine ⟨Finset.mem_filter.mpr ⟨hmem, refines_refl _⟩, ?_⟩
      intro hz
      have hc := (refines_card hmem (Finset.mem_filter.mp hz).2).1
      simp [marked, paired] at hc
    · have hxy : Refines (marked p q j (k + 2)) (marked p q (j + 1) (k + 1)) := by
        rw [hm]
        apply (refines_marked_iff hr hqr huq).mpr
        simpa [Multiset.replicate_succ, Nat.add_assoc] using refines_refl (Multiset.replicate (k + 2) p)
      refine ⟨Finset.mem_filter.mpr ⟨hmem', hxy⟩, ?_⟩
      intro hz
      have hzy := (Finset.mem_filter.mp hz).2
      rw [hm] at hzy
      have hsmall := (refines_marked_iff hr hqr huq).mp hzy
      have hgood : (p ::ₘ Multiset.replicate (k + 1) p) ∈ factorizations ((p ::ₘ Multiset.replicate (k + 1) p).prod) := by
        apply mem_factorizations_iff.mpr
        exact ⟨rfl, fun t ht => by
          rcases Multiset.mem_cons.mp ht with rfl | ht
          · exact hp.two_le
          · exact Multiset.eq_of_mem_replicate ht ▸ hp.two_le⟩
      have hc := (refines_card hgood hsmall).1
      simp at hc

theorem follows_card_two {n : ℕ} {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) (hc : x.card = 2) : mu x = -1 := by
  classical
  have hn : n ≠ 1 := by
    intro hn
    subst n
    have he := factorization_one hx
    simp [he] at hc
  have hpos : 0 < n := by rw [← factorization_prod hx]; exact good_prod_pos (factorization_factors hx)
  have hxt : x ≠ top n := by intro he; have hec := congrArg Multiset.card he; simp [top, hn, hc] at hec
  have he : (factorizations n).filter (fun y => x ≠ y ∧ Refines x y) = {top n} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hne, hxy⟩
      have hlt := refines_card_lt hy hne hxy
      have hy0 : y.card ≠ 0 := by
        intro hh
        have hyz := Multiset.card_eq_zero.mp hh
        have hprod := factorization_prod hy
        simp [hyz] at hprod
        exact hn hprod.symm
      have hy1 : y.card = 1 := by omega
      obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hy1
      have ht : t = n := by simpa using factorization_prod hy
      simp [top, hn, ht]
    · rintro rfl
      exact ⟨top_mem hpos, hxt, refines_top hx⟩
  rw [hm.2 x hx hxt, he]
  simpa [top] using congrArg Neg.neg hm.1

private theorem marked_recurrence {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (j k : ℕ) :
    moebius (q * p ^ (j + (k + 2))) (marked p q j (k + 2)) =
      -moebius (q * p ^ (j + (k + 2))) (marked p q (j + 1) (k + 1)) := by
  have hh := upper_cancellation (moebius_follows (q * p ^ (j + (k + 2))))
    (marked_mem hp hq j (k + 2)) (paired_mem hp hq j k)
    (marked_ne_top hp hq j (k + 2) (by omega)) (paired_ne_top hp hq j k)
    (marked_refines_paired p q j k)
  rw [survivor_pair hp hq hpq j k] at hh
  have hne : marked p q j (k + 2) ≠ marked p q (j + 1) (k + 1) := by
    intro he
    have hec := congrArg Multiset.card he
    simp [marked] at hec
  classical
  rw [Finset.sum_pair hne] at hh
  omega

theorem moebius_pointed_replicate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (j k : ℕ) : moebius (q * p ^ (j + k)) ((q * p ^ j) ::ₘ Multiset.replicate k p) = (-1 : ℤ) ^ k := by
  change moebius (q * p ^ (j + k)) (marked p q j k) = _
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    rcases k with _ | k
    · simpa [marked, hq.ne_one] using (moebius_follows (q * p ^ (j + 0))).1
    · rcases k with _ | k
      · simpa [marked] using follows_card_two (moebius_follows (q * p ^ (j + 1)))
          (marked_mem hp hq j 1) (by simp [marked])
      · have hh := marked_recurrence hp hq hpq j k
        have hi := ih (k + 1) (by omega) (j + 1)
        have hn : j + (k + 2) = (j + 1) + (k + 1) := by omega
        rw [hn, hi, ← hn] at hh
        simpa [pow_succ, mul_neg_one] using hh

theorem follows_pointed_replicate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (j k : ℕ) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * p ^ (j + k)) mu) : mu ((q * p ^ j) ::ₘ Multiset.replicate k p) = (-1 : ℤ) ^ k := by
  change mu (marked p q j k) = _
  rw [moebius_unique hm (moebius_follows _) _ (marked_mem hp hq j k)]
  exact moebius_pointed_replicate hp hq hpq j k

open Classical in
noncomputable def chainCount (n : ℕ) (x : Multiset ℕ) : ℕ :=
  if x = top n then 1 else
    ∑ y : {y // y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y)}, chainCount n y.val
termination_by x.card
decreasing_by
  exact refines_card_lt (Finset.mem_filter.mp y.property).1
    (Finset.mem_filter.mp y.property).2.1 (Finset.mem_filter.mp y.property).2.2

theorem moebius_natAbs_le_chainCount (n : ℕ) (x : Multiset ℕ) : (moebius n x).natAbs ≤ chainCount n x := by
  classical
  induction hxcard : x.card using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rw [moebius, chainCount]
    by_cases ht : x = top n
    · simp only [if_pos ht, Int.natAbs_one, le_refl]
    · rw [if_neg ht, if_neg ht, Int.natAbs_neg]
      apply (Int.natAbs_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro y hy
      exact ih y.val.card (hxcard ▸ refines_card_lt (Finset.mem_filter.mp y.property).1
        (Finset.mem_filter.mp y.property).2.1 (Finset.mem_filter.mp y.property).2.2) y.val rfl

theorem a_le_chain_mass (n : ℕ) : a n ≤ ∑ x ∈ factorizations n, chainCount n x := by
  apply Finset.sum_le_sum
  intro x hx
  exact moebius_natAbs_le_chainCount n x

open Classical in
noncomputable def pairMerges (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  ((x.powersetCard 2).map (fun s => ({s.prod} : Multiset ℕ) + (x - s))).toFinset

theorem pairMerges_card_le (x : Multiset ℕ) : (pairMerges x).card ≤ x.card.choose 2 := by
  classical
  exact (Multiset.toFinset_card_le _).trans_eq (by simp [Multiset.card_powersetCard])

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

noncomputable def chainMass (n : ℕ) (x : Multiset ℕ) : ℕ := ∑ y ∈ upper n x, chainCount n y

private theorem sum_union_bound {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h : (∑ x ∈ s ∪ t, f x) + (∑ x ∈ s ∩ t, f x) =
      (∑ x ∈ s, f x) + ∑ x ∈ t, f x := Finset.sum_union_inter
  omega

private theorem sum_biUnion_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    (∑ y ∈ s.biUnion t, f y) ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_bound (t a) (s.biUnion t) f).trans (Nat.add_le_add_left ih _)

open Classical in
private theorem upper_eq_insert_strict {n : ℕ} {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    upper n x = insert x ((factorizations n).filter (fun y => x ≠ y ∧ Refines x y)) := by
  classical
  ext y
  simp only [upper, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hxy⟩
    by_cases he : x = y
    · exact Or.inl he.symm
    · exact Or.inr ⟨hy, he, hxy⟩
  · rintro (rfl | ⟨hy, hne, hxy⟩)
    · exact ⟨hx, refines_refl _⟩
    · exact ⟨hy, hxy⟩

open Classical in
private theorem chainMass_eq_twice {n : ℕ} {x : Multiset ℕ} (hx : x ∈ factorizations n)
    (hxt : x ≠ top n) : chainMass n x = 2 * ∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), chainCount n y := by
  classical
  unfold chainMass
  rw [upper_eq_insert_strict hx, Finset.sum_insert (by simp)]
  rw [chainCount, if_neg hxt, Finset.sum_coe_sort]
  omega

private theorem chainMass_top {n : ℕ} (hn : 0 < n) : chainMass n (top n) = 1 := by
  classical
  have he : upper n (top n) = {top n} := by
    ext y
    simp only [upper, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hty⟩
      exact refines_antisymm hy (top_mem hn) (refines_top hy) hty
    · rintro rfl
      exact ⟨top_mem hn, refines_refl _⟩
  unfold chainMass
  rw [he, Finset.sum_singleton, chainCount, if_pos rfl]

private theorem factorization_card_one {n : ℕ} (hn : n ≠ 1) {x : Multiset ℕ}
    (hx : x ∈ factorizations n) (hc : x.card = 1) : x = top n := by
  obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hc
  have ht : t = n := by simpa using factorization_prod hx
  simp [top, hn, ht]

theorem chainMass_factorial_bound {n : ℕ} (hn : n ≠ 1) (x : Multiset ℕ)
    (hx : x ∈ factorizations n) : chainMass n x ≤ x.card.factorial * (x.card - 1).factorial := by
  classical
  have hnpos : 0 < n := by rw [← factorization_prod hx]; exact good_prod_pos (factorization_factors hx)
  induction hk : x.card using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases ht : x = top n
    · subst x
      rw [chainMass_top hnpos]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hk2 : 2 ≤ k := by
      have hk0 : k ≠ 0 := by
        intro he
        have hx0 := Multiset.card_eq_zero.mp (hk.trans he)
        have hp := factorization_prod hx
        simp [hx0] at hp
        exact hn hp.symm
      have hk1 : k ≠ 1 := fun he => ht (factorization_card_one hn hx (hk.trans he))
      omega
    have hsub : (factorizations n).filter (fun y => x ≠ y ∧ Refines x y) ⊆
        (pairMerges x).biUnion (upper n) := by
      intro y hy
      obtain ⟨hy, hne, hxy⟩ := Finset.mem_filter.mp hy
      obtain ⟨z, hz, hzy⟩ := strict_refines_pair hy hne hxy
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hy, hzy⟩⟩
    have hcover : (∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), chainCount n y) ≤
        ∑ z ∈ pairMerges x, chainMass n z :=
      (Finset.sum_le_sum_of_subset hsub).trans (sum_biUnion_bound (pairMerges x) (upper n) (chainCount n))
    have hchild : (∑ z ∈ pairMerges x, chainMass n z) ≤
        (pairMerges x).card * ((k - 1).factorial * (k - 2).factorial) := by
      rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hzmem, hzc, hr⟩ := pair_merge_properties hx hz
      have hzlt : z.card < k := by omega
      have hzcard : z.card = k - 1 := by omega
      have hzcard' : z.card - 1 = k - 2 := by omega
      have hh := ih z.card hzlt z hzmem rfl
      have he : k - 1 - 1 = k - 2 := by omega
      simpa only [hzcard, he] using hh
    calc
      chainMass n x = 2 * ∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), chainCount n y := chainMass_eq_twice hx ht
      _ ≤ 2 * ((pairMerges x).card * ((k - 1).factorial * (k - 2).factorial)) := Nat.mul_le_mul_left 2 (hcover.trans hchild)
      _ ≤ 2 * (k.choose 2 * ((k - 1).factorial * (k - 2).factorial)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        simpa [hk] using pairMerges_card_le x
      _ = k.factorial * (k - 1).factorial := by
        have he := Nat.choose_mul_factorial_mul_factorial hk2
        norm_num only [Nat.factorial] at he
        calc
          _ = (k.choose 2 * 2 * (k - 2).factorial) * (k - 1).factorial := by ring
          _ = _ := by rw [he]

private def primeBottom (n : ℕ) : Multiset ℕ := n.primeFactorsList

private theorem primeBottom_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeBottom (a * b) = primeBottom a + primeBottom b := by
  change ((a * b).primeFactorsList : Multiset ℕ) = ((a.primeFactorsList ++ b.primeFactorsList) : Multiset ℕ)
  exact Multiset.coe_eq_coe.mpr (Nat.perm_primeFactorsList_mul ha hb)

private theorem primeBottom_prod {n : ℕ} (hn : n ≠ 0) : (primeBottom n).prod = n := by
  simpa [primeBottom] using Nat.prod_primeFactorsList hn

private theorem primeBottom_sum {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) :
    (x.map primeBottom).sum = primeBottom x.prod := by
  induction x using Multiset.induction_on with
  | empty => simp [primeBottom]
  | cons a x ih =>
    have ha : 2 ≤ a := hx a (by simp)
    have hx' : ∀ t ∈ x, 2 ≤ t := fun t ht => hx t (by simp [ht])
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    rw [ih hx', primeBottom_mul (by omega) (ne_of_gt (good_prod_pos hx'))]

private theorem primeBottom_mem {n : ℕ} (hn : 0 < n) : primeBottom n ∈ factorizations n := by
  apply mem_factorizations_iff.mpr
  refine ⟨primeBottom_prod (ne_of_gt hn), ?_⟩
  intro t ht
  exact (Nat.prime_of_mem_primeFactorsList (by simpa [primeBottom] using ht)).two_le

private theorem primeBottom_refines {n : ℕ} {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    Refines (primeBottom n) x := by
  refine ⟨x.map primeBottom, ?_, ?_⟩
  · rw [primeBottom_sum (factorization_factors hx), factorization_prod hx]
  · rw [Multiset.map_map]
    calc
      _ = x.map id := Multiset.map_congr rfl (fun t ht => primeBottom_prod (n := t) (by have := factorization_factors hx t ht; omega))
      _ = x := Multiset.map_id x

theorem a_factorial_bound {n : ℕ} (hn : 1 < n) : a n ≤ n.primeFactorsList.length.factorial * (n.primeFactorsList.length - 1).factorial := by
  classical
  have he : upper n (primeBottom n) = factorizations n := by
    ext x
    simp only [upper, Finset.mem_filter, and_iff_left_iff_imp]
    exact primeBottom_refines
  calc
    a n ≤ ∑ x ∈ factorizations n, chainCount n x := a_le_chain_mass n
    _ = chainMass n (primeBottom n) := by rw [chainMass, he]
    _ ≤ (primeBottom n).card.factorial * ((primeBottom n).card - 1).factorial :=
      chainMass_factorial_bound (by omega) _ (primeBottom_mem (by omega))
    _ = _ := by simp [primeBottom]

private theorem twice_primeCounting_le {m : ℕ} (hm : 11 ≤ m) : 2 * Nat.primeCounting m ≤ m := by
  by_cases h18 : 18 ≤ m
  · have hh := Nat.primeCounting'_add_le (a := 6) (k := 7) (by omega) (by omega) (m - 6)
    have ht : Nat.totient 6 = 2 := by decide
    have hc : Nat.primeCounting' 7 = 3 := by decide
    have he : 7 + (m - 6) = m + 1 := by omega
    rw [ht, hc, he] at hh
    change 2 * Nat.primeCounting' (m + 1) ≤ m
    omega
  · interval_cases m <;> decide

private def smallPrimes : Multiset ℕ := {2, 2, 3, 3, 5, 5, 7, 7}

set_option maxRecDepth 10000 in
private theorem small_primes_factorial : ∀ x ∈ smallPrimes.powerset, x.card.factorial ≤ x.prod := by
  decide

private theorem small_prime_multiset_factorial (x : Multiset ℕ)
    (hp : ∀ p ∈ x, p.Prime) (hc : ∀ p, x.count p ≤ 2) (hs : ∀ p ∈ x, p < 11) :
    x.card.factorial ≤ x.prod := by
  apply small_primes_factorial x
  apply Multiset.mem_powerset.mpr
  apply Multiset.le_iff_count.mpr
  intro p
  by_cases hm : p ∈ x
  · have hprime := hp p hm
    have hsmall := hs p hm
    have hcount := hc p
    interval_cases p
    all_goals norm_num at hprime
    all_goals simpa [smallPrimes] using hcount
  · simp [Multiset.count_eq_zero_of_notMem hm]

private theorem card_le_twice_primeCounting (x : Multiset ℕ) (m : ℕ)
    (hp : ∀ p ∈ x, p.Prime) (hc : ∀ p, x.count p ≤ 2) (hm : ∀ p ∈ x, p ≤ m) :
    x.card ≤ 2 * Nat.primeCounting m := by
  classical
  have hsub : x.toFinset ⊆ Nat.primesLE m := by
    intro p hpx
    have hx := Multiset.mem_toFinset.mp hpx
    exact Nat.mem_primesLE.mpr ⟨hm p hx, hp p hx⟩
  calc
    x.card = ∑ p ∈ x.toFinset, x.count p := (Multiset.toFinset_sum_count_eq x).symm
    _ ≤ ∑ p ∈ x.toFinset, 2 := Finset.sum_le_sum (fun p _ => hc p)
    _ = 2 * x.toFinset.card := by simp [Nat.mul_comm]
    _ ≤ 2 * (Nat.primesLE m).card := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
    _ = _ := by rw [Nat.primesLE_card_eq_primeCounting]

theorem factorial_le_prod_of_prime_multiplicity_two (x : Multiset ℕ)
    (hp : ∀ p ∈ x, p.Prime) (hc : ∀ p, x.count p ≤ 2) : x.card.factorial ≤ x.prod := by
  classical
  induction hk : x.card using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hsmall : ∀ p ∈ x, p < 11
    · simpa only [hk] using small_prime_multiset_factorial x hp hc hsmall
    push Not at hsmall
    obtain ⟨p, hpx, hp11⟩ := hsmall
    have hne : x.toFinset.Nonempty := ⟨p, Multiset.mem_toFinset.mpr hpx⟩
    let m := x.toFinset.max' hne
    have hmx : m ∈ x := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hm : ∀ t ∈ x, t ≤ m := fun t ht => Finset.le_max' _ _ (Multiset.mem_toFinset.mpr ht)
    have hm11 : 11 ≤ m := hp11.trans (hm p hpx)
    have hcard : x.card ≤ m := (card_le_twice_primeCounting x m hp hc hm).trans (twice_primeCounting_le hm11)
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmx
    have hle : s ≤ x := by rw [hs]; exact Multiset.le_cons_self _ _
    have hsp : ∀ t ∈ s, t.Prime := fun t ht => hp t (Multiset.mem_of_le hle ht)
    have hsc : ∀ t, s.count t ≤ 2 := fun t => (Multiset.count_le_of_le t hle).trans (hc t)
    have hsize : s.card + 1 = k := by rw [← hk, hs]; simp
    have hi := ih s.card (by omega) s hsp hsc rfl
    have hk' : k = s.card + 1 := hsize.symm
    rw [hk', Nat.factorial_succ, hs, Multiset.prod_cons]
    exact Nat.mul_le_mul (by omega) hi

theorem omega_factorial_le_of_exponents_le_two {n : ℕ} (hn : 0 < n)
    (he : ∀ p, n.factorization p ≤ 2) : n.primeFactorsList.length.factorial ≤ n := by
  have hh := factorial_le_prod_of_prime_multiplicity_two (primeBottom n)
    (fun p hp => Nat.prime_of_mem_primeFactorsList (by simpa [primeBottom] using hp))
    (fun p => by simpa [primeBottom] using he p)
  simpa [primeBottom, Nat.prod_primeFactorsList (ne_of_gt hn)] using hh

theorem a_le_square_of_exponents_le_two {n : ℕ} (hn : 1 < n)
    (he : ∀ p, n.factorization p ≤ 2) : a n ≤ n ^ 2 := by
  have hf := omega_factorial_le_of_exponents_le_two (by omega : 0 < n) he
  have hf' : (n.primeFactorsList.length - 1).factorial ≤ n :=
    (Nat.factorial_le (Nat.sub_le _ _)).trans hf
  exact (a_factorial_bound hn).trans (by nlinarith)

theorem a_one : a 1 = 1 := by
  classical
  have he : factorizations 1 = {0} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · exact factorization_one
    · rintro rfl
      simpa [top] using top_mem (n := 1) (by omega)
  have hm : moebius 1 0 = 1 := by simpa using (moebius_follows 1).1
  simp [a, he, hm]

theorem main_exponents_le_two (n : ℕ) (hn : 0 < n) (he : ∀ p, n.factorization p ≤ 2) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) 2 := by
  refine ⟨moebius n, moebius_follows n, ?_⟩
  have hh : a n ≤ n ^ 2 := by
    by_cases h1 : n = 1
    · subst n
      simp [a_one]
    · exact a_le_square_of_exponents_le_two (by omega) he
  have hr : (a n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hh
  change (∑ x ∈ factorizations n, ((moebius n x).natAbs : ℝ)) ≤ (n : ℝ) ^ (2 : ℝ)
  rw [Real.rpow_two]
  simpa only [a, Nat.cast_sum] using hr

def IntegerPartitions (k : ℕ) := {s : Multiset ℕ // s.sum = k ∧ ∀ b ∈ s, 0 < b}

def Merges (s t : Multiset ℕ) : Prop := ∃ blocks : Multiset (Multiset ℕ), blocks.sum = s ∧ blocks.map Multiset.sum = t

private theorem power_product (p : ℕ) (s : Multiset ℕ) : (s.map (fun b => p ^ b)).prod = p ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

private theorem grouping_lift {α β : Type*} (f : α → β) (c : Multiset (Multiset β))
    (s : Multiset α) (hs : s.map f = c.sum) :
    ∃ b : Multiset (Multiset α), b.sum = s ∧ b.map (Multiset.map f) = c := by
  induction c using Multiset.induction_on generalizing s with
  | empty =>
    have he : s = 0 := by simpa using hs
    subst s
    exact ⟨0, by simp, by simp⟩
  | cons a c ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split f s a c.sum (by simpa using hs)
    obtain ⟨b, hb, he⟩ := ih v hv
    exact ⟨u ::ₘ b, by simp [hb], by simp [hu, he]⟩

theorem power_refines_iff {p : ℕ} (hp : p.Prime) (s t : Multiset ℕ) : Refines (s.map (fun b => p ^ b)) (t.map (fun b => p ^ b)) ↔ Merges s t := by
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨c, hc, hmap⟩ := grouping_lift (fun b => p ^ b) b s hb.symm
    refine ⟨c, hc, ?_⟩
    apply Multiset.map_injective (Nat.pow_right_injective hp.two_le)
    calc
      (c.map Multiset.sum).map (fun b => p ^ b) =
          (c.map (Multiset.map (fun b => p ^ b))).map Multiset.prod := by
        simp [Multiset.map_map, power_product]
      _ = _ := by rw [hmap]; exact he
  · rintro ⟨c, hc, he⟩
    refine ⟨c.map (Multiset.map (fun b => p ^ b)), ?_, ?_⟩
    · rw [← hc]
      exact (Multiset.map_join (fun b => p ^ b) c).symm
    · calc
        _ = (c.map Multiset.sum).map (fun b => p ^ b) := by
          simp [Multiset.map_map, power_product]
        _ = _ := by rw [he]

private theorem partition_power_mem {p k : ℕ} (hp : p.Prime) (s : IntegerPartitions k) :
    s.val.map (fun b => p ^ b) ∈ factorizations (p ^ k) := by
  apply mem_factorizations_iff.mpr
  refine ⟨by rw [power_product, s.property.1], ?_⟩
  intro t ht
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ht
  have hbpos := s.property.2 b hb
  have hpow : p ^ 1 ≤ p ^ b := Nat.pow_le_pow_right hp.pos hbpos
  simpa using hp.two_le.trans (by simpa using hpow)

instance integerPartitionPartialOrder (k : ℕ) : PartialOrder (IntegerPartitions k) where
  le s t := Merges s.val t.val
  lt s t := Merges s.val t.val ∧ ¬ Merges t.val s.val
  le_refl s := by
    refine ⟨s.val.map (fun b => ({b} : Multiset ℕ)), Multiset.sum_map_singleton _, ?_⟩
    simp
  le_trans s t u hst htu := (power_refines_iff Nat.prime_two _ _).mp
    (refines_trans ((power_refines_iff Nat.prime_two _ _).mpr hst)
      ((power_refines_iff Nat.prime_two _ _).mpr htu))
  le_antisymm s t hst hts := by
    apply Subtype.ext
    apply Multiset.map_injective (Nat.pow_right_injective Nat.prime_two.two_le)
    exact refines_antisymm (partition_power_mem Nat.prime_two s) (partition_power_mem Nat.prime_two t)
      ((power_refines_iff Nat.prime_two _ _).mpr hst) ((power_refines_iff Nat.prime_two _ _).mpr hts)

noncomputable def primePowerOrderIso {p : ℕ} (hp : p.Prime) (k : ℕ) : IntegerPartitions k ≃o Factorization (p ^ k) where
  toEquiv := Equiv.ofBijective (fun s => (⟨s.val.map (fun b => p ^ b), partition_power_mem hp s⟩ : Factorization (p ^ k))) (by
    constructor
    · intro s t he
      apply Subtype.ext
      apply Multiset.map_injective (Nat.pow_right_injective hp.two_le)
      exact congrArg Subtype.val he
    · intro x
      obtain ⟨s, hs, hsum, hpos⟩ := pure_power_split hp (factorization_factors x.property) (factorization_prod x.property)
      exact ⟨⟨s, hsum, hpos⟩, Subtype.ext hs.symm⟩)
  map_rel_iff' := by
    intro s t
    exact power_refines_iff hp s.val t.val

theorem primePowerOrderIso_apply {p : ℕ} (hp : p.Prime) (k : ℕ) (s : IntegerPartitions k) : (primePowerOrderIso hp k s).val = s.val.map (fun b => p ^ b) := rfl

private theorem repeated_mem {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    Multiset.replicate k d ∈ factorizations (d ^ k) := by
  apply mem_factorizations_iff.mpr
  refine ⟨by simp, ?_⟩
  intro t ht
  exact Multiset.eq_of_mem_replicate ht ▸ hd

private theorem repeated_mu_zero {d k : ℕ} (hd : 2 ≤ d) (hk : 3 ≤ k)
    {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (d ^ k) mu) : mu (Multiset.replicate k d) = 0 := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  let x := Multiset.replicate (j + 3) d
  let z := (d * d) ::ₘ Multiset.replicate (j + 1) d
  have hn : d ^ (j + 3) ≠ 1 := by
    intro he
    have he' : j + 3 = 0 := Nat.pow_right_injective hd (by simpa using he)
    omega
  have hx : x ∈ factorizations (d ^ (j + 3)) := repeated_mem hd _
  have hz : z ∈ factorizations (d ^ (j + 3)) := by
    apply mem_factorizations_iff.mpr
    constructor
    · simp [z, pow_succ, mul_assoc, mul_comm, mul_left_comm]
    · intro t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · nlinarith
      · exact Multiset.eq_of_mem_replicate ht ▸ hd
  have hxt : x ≠ top (d ^ (j + 3)) := by
    intro he
    have hc := congrArg Multiset.card he
    simp only [x, top, if_neg hn, Multiset.card_replicate, Multiset.card_singleton] at hc
    omega
  have hzt : z ≠ top (d ^ (j + 3)) := by
    intro he
    have hc := congrArg Multiset.card he
    simp only [z, top, if_neg hn, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton] at hc
    omega
  have hxz : Refines x z := by
    refine ⟨({d, d} : Multiset ℕ) ::ₘ (Multiset.replicate (j + 1) d).map (fun t => ({t} : Multiset ℕ)), ?_, ?_⟩
    · simp only [x, Multiset.sum_cons, Multiset.sum_map_singleton, Multiset.insert_eq_cons,
        Multiset.cons_add, Multiset.singleton_add, Multiset.replicate_succ]
    · simp [z]
  have he : upper (d ^ (j + 3)) x \ upper (d ^ (j + 3)) z = {x} := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hny⟩
      obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
      rcases pure_merge_or_small (k := j + 1) hxy with hzy | hs
      · exact (hny (Finset.mem_filter.mpr ⟨hy, hzy⟩)).elim
      · have hyrep : y = Multiset.replicate y.card d := by
          apply Multiset.eq_replicate_of_mem
          intro t ht
          exact (hs t ht).resolve_left (by have := factorization_factors hy t ht; omega)
        have hp := factorization_prod hy
        rw [hyrep, Multiset.prod_replicate] at hp
        have hc := Nat.pow_right_injective hd hp
        simpa only [hc] using hyrep
    · rintro rfl
      refine ⟨Finset.mem_filter.mpr ⟨hx, refines_refl _⟩, ?_⟩
      intro hzx
      have hc := (refines_card hx (Finset.mem_filter.mp hzx).2).1
      simp [x, z] at hc
  have hh := upper_cancellation hm hx hz hxt hzt hxz
  rw [he, Finset.sum_singleton] at hh
  exact hh

theorem follows_repeated_factor {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (d ^ k) mu) : mu (Multiset.replicate k d) = if k = 1 then 1 else if k = 2 then -1 else 0 := by
  split_ifs with h1 h2
  · subst k
    have hd1 : d ≠ 1 := by omega
    simpa [hd1] using hm.1
  · subst k
    exact follows_card_two hm (repeated_mem hd 2) (by simp)
  · exact repeated_mu_zero hd (by omega) hm

noncomputable def partitionMu (k : ℕ) (s : IntegerPartitions k) : ℤ :=
  moebius (2 ^ k) (primePowerOrderIso Nat.prime_two k s).val

def repeatedPartition (s N : ℕ) (hs : 0 < s) : IntegerPartitions (N * s) :=
  ⟨Multiset.replicate N s, by simp, fun t ht => Multiset.eq_of_mem_replicate ht ▸ hs⟩

theorem partition_mu_repeated (s N : ℕ) (hs : 0 < s) (hN : 0 < N) : partitionMu (N * s) (repeatedPartition s N hs) = if N = 1 then 1 else if N = 2 then -1 else 0 := by
  unfold partitionMu
  rw [primePowerOrderIso_apply]
  change moebius (2 ^ (N * s)) ((Multiset.replicate N s).map (fun b => 2 ^ b)) = _
  rw [Multiset.map_replicate]
  have hd : 2 ≤ 2 ^ s := by
    have hh : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    simpa using hh
  have he : (2 ^ s) ^ N = 2 ^ (N * s) := by rw [← pow_mul, Nat.mul_comm]
  simpa only [he] using follows_repeated_factor hd hN (moebius_follows ((2 ^ s) ^ N))

theorem factorization_le_iff {n : ℕ} (x y : Factorization n) : x ≤ y ↔ Refines x.val y.val := Iff.rfl

theorem integerPartition_le_iff {k : ℕ} (s t : IntegerPartitions k) : s ≤ t ↔ Merges s.val t.val := Iff.rfl

#print axioms factorizationPartialOrder
#print axioms factorizationOrderTop
#print axioms factorization_le_iff
#print axioms moebius_exists_unique_on
#print axioms a_well_defined
#print axioms a_semiprime
#print axioms follows_pointed_replicate
#print axioms a_factorial_bound
#print axioms omega_factorial_le_of_exponents_le_two
#print axioms main_exponents_le_two
#print axioms power_refines_iff
#print axioms primePowerOrderIso
#print axioms primePowerOrderIso_apply
#print axioms integerPartition_le_iff
#print axioms follows_repeated_factor
#print axioms partition_mu_repeated
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical
noncomputable def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => {[]} ∪ (Finset.range (k + 1)).biUnion fun j => (words (k - j)).image (List.cons (j + 1))
termination_by k => k
decreasing_by omega

theorem mem_words {k : ℕ} {w : List ℕ} : w ∈ words k ↔ w.sum ≤ k ∧ ∀ t ∈ w, 0 < t := by
  induction k using Nat.strong_induction_on generalizing w with
  | h k ih =>
    cases k with
    | zero =>
      simp only [words, Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hs, hp⟩
        cases w with
        | nil => rfl
        | cons t w => have ht := hp t (by simp); simp only [List.sum_cons] at hs; omega
    | succ k =>
     rw [words]
     cases w with
     | nil => simp
     | cons t w =>
      simp only [Finset.mem_union, Finset.mem_singleton, List.cons_ne_nil, false_or,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, List.cons.injEq]
      constructor
      · rintro ⟨j, hj, v, hv, ht, rfl⟩
        subst t
        obtain ⟨hv, hp⟩ := (ih (k - j) (by omega)).mp hv
        simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, by omega, hp⟩
      · rintro ⟨hs, hp⟩
        have ht := hp t (by simp)
        have hw : w.sum ≤ k + 1 - t := by simp only [List.sum_cons] at hs; omega
        refine ⟨t - 1, ?_, w, ?_, by omega, rfl⟩
        · simp only [List.sum_cons] at hs; omega
        · apply (ih (k - (t - 1)) (by omega)).mpr
          exact ⟨by omega, fun a ha => hp a (by simp [ha])⟩

theorem card_words (k : ℕ) : (words k).card = 2 ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [words]
    | succ k =>
      rw [words, Finset.card_union_of_disjoint]
      · rw [Finset.card_singleton, Finset.card_biUnion]
        · simp_rw [Finset.card_image_of_injective _ List.cons_injective]
          have hi : (∑ j ∈ Finset.range (k + 1), (words (k - j)).card) =
              ∑ j ∈ Finset.range (k + 1), 2 ^ (k - j) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact ih _ (by omega)
          rw [hi]
          have hr := Finset.sum_range_reflect (fun j => 2 ^ j) (k + 1)
          simp only [Nat.add_sub_cancel] at hr
          rw [hr]
          have hg := geom_sum_mul_add (1 : ℕ) (k + 1)
          simpa [Nat.add_comm] using hg
        · intro i hi j hj hij
          apply Finset.disjoint_left.mpr
          intro w hw hw'
          obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp hw
          obtain ⟨v', hv', hvw'⟩ := Finset.mem_image.mp hw'
          have hh := List.cons.inj (hvw.trans hvw'.symm)
          exact hij (by omega)
      · apply Finset.disjoint_left.mpr
        intro w hw hw'
        have hw0 : w = [] := Finset.mem_singleton.mp hw
        subst w
        simp at hw'

def wordToggle (B : ℕ) (w : List ℕ) : List ℕ :=
  if w.sum < B then (B - w.sum) :: w else w.tail

theorem wordToggle_properties {B : ℕ} (hB : 0 < B) {w : List ℕ}
    (hw : w ∈ words B) :
    wordToggle B w ∈ words B ∧ wordToggle B (wordToggle B w) = w ∧
    (-1 : ℤ) ^ w.length + (-1 : ℤ) ^ (wordToggle B w).length = 0 ∧ wordToggle B w ≠ w := by
  obtain ⟨hs, hp⟩ := mem_words.mp hw
  by_cases hlt : w.sum < B
  · have he : (B - w.sum) + w.sum = B := by omega
    have ht : wordToggle B w = (B - w.sum) :: w := by simp [wordToggle, hlt]
    rw [ht]
    refine ⟨mem_words.mpr ?_, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, by omega, hp⟩
    · simp [wordToggle, he]
    · simp [pow_succ]
    · intro heq
      have := congrArg List.length heq
      simp at this
  · have he : w.sum = B := by omega
    cases w with
    | nil => simp at he; omega
    | cons t w =>
      have ht : 0 < t := hp t (by simp)
      have hs' : w.sum < B := by simp only [List.sum_cons] at he; omega
      have hb : B - w.sum = t := by simp only [List.sum_cons] at he; omega
      have heq : wordToggle B (t :: w) = w := by simp only [wordToggle, if_neg hlt, List.tail_cons]
      rw [heq]
      refine ⟨mem_words.mpr ⟨by omega, fun a ha => hp a (by simp [ha])⟩, ?_, ?_, ?_⟩
      · simp [wordToggle, hs', hb]
      · simp [pow_succ]
      · intro heq
        have := congrArg List.length heq
        simp at this

def wordFactor (p q k : ℕ) (w : List ℕ) : Multiset ℕ :=
  (q * p ^ (k - w.sum)) ::ₘ (w : Multiset ℕ).map (fun b => p ^ b)

theorem wordFactor_mem {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    {w : List ℕ} (hw : w ∈ words k) : wordFactor p q k w ∈ factorizations (q * p ^ k) := by
  obtain ⟨hs, hpos⟩ := mem_words.mp hw
  apply mem_factorizations_iff.mpr
  constructor
  · simp only [wordFactor, Multiset.prod_cons, power_product, Multiset.sum_coe]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · have hpow : 0 < p ^ (k - w.sum) := pow_pos hp.pos _
      nlinarith [hq.two_le]
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ht
      have hbpos := hpos b (by simpa using hb)
      exact (hp.two_le).trans (Nat.le_pow hbpos)

private theorem pure_word_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (w : List ℕ) :
    ∀ t ∈ (w : Multiset ℕ).map (fun b => p ^ b), ¬ q ∣ t := by
  intro t ht
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ht
  intro hd
  have hqp := hq.dvd_of_dvd_pow hd
  exact hpq ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one).symm

private theorem refines_cons (r : ℕ) {s t : Multiset ℕ} (h : Refines s t) :
    Refines (r ::ₘ s) (r ::ₘ t) := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨{r} ::ₘ b, by simp [hb], by simp [he]⟩

private theorem refines_absorb (r t : ℕ) (s : Multiset ℕ) :
    Refines (r ::ₘ t ::ₘ s) ((r * t) ::ₘ s) := by
  exact ⟨({r, t} : Multiset ℕ) ::ₘ s.map (fun a => ({a} : Multiset ℕ)), by simp, by simp⟩

private theorem word_upper_sum_le {p q k u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hu : u ≤ k) {s : Multiset ℕ} {w : List ℕ}
    (hw : w ∈ words k) (hr : Refines ((q * p ^ u) ::ₘ s) (wordFactor p q k w)) :
    w.sum ≤ k - u := by
  have hd := refines_marker_dvd (dvd_mul_right q (p ^ u)) (pure_word_not_dvd hp hq hpq w) hr
  have hle := Nat.le_of_dvd (Nat.mul_pos hq.pos (pow_pos hp.pos _)) hd
  have hpows : p ^ u ≤ p ^ (k - w.sum) := by nlinarith [hq.pos]
  have hexp := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpows
  have hs := (mem_words.mp hw).1
  omega

private theorem word_toggle_refines {p q k u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hu : u < k) {s : Multiset ℕ} {w : List ℕ}
    (hw : w ∈ words k) (hr : Refines ((q * p ^ u) ::ₘ s) (wordFactor p q k w)) :
    Refines ((q * p ^ u) ::ₘ s) (wordFactor p q k (wordToggle (k - u) w)) := by
  have hs := word_upper_sum_le hp hq hpq (by omega) hw hr
  by_cases hlt : w.sum < k - u
  · have hexp : u + (k - u - w.sum) = k - w.sum := by omega
    have hsum : (k - u - w.sum) + w.sum = k - u := by omega
    have he : q * p ^ (k - w.sum) = q * p ^ u * p ^ (k - u - w.sum) := by
      rw [← hexp, pow_add, mul_assoc]
    change Refines ((q * p ^ u) ::ₘ s) ((q * p ^ (k - w.sum)) ::ₘ _) at hr
    rw [he] at hr
    have hsmall := (refines_marked_iff (Nat.mul_pos hq.pos (pow_pos hp.pos _))
      (dvd_mul_right q (p ^ u)) (pure_word_not_dvd hp hq hpq w)).mp hr
    have hh := refines_cons (q * p ^ u) hsmall
    simpa [wordToggle, hlt, wordFactor, hsum, Nat.sub_sub_self (show u ≤ k by omega)] using hh
  · have hsum : w.sum = k - u := by omega
    cases w with
    | nil => simp at hsum; omega
    | cons t w =>
      have hexp : k - w.sum = u + t := by
        have hpw := (mem_words.mp hw).1
        simp only [List.sum_cons] at hpw hsum
        omega
      have hmark : k - (t + w.sum) = u := by simp only [List.sum_cons] at hsum; omega
      have hr' : Refines ((q * p ^ u) ::ₘ s)
          ((q * p ^ u) ::ₘ (p ^ t) ::ₘ (w : Multiset ℕ).map (fun b => p ^ b)) := by
        simpa [wordFactor, hmark] using hr
      have hh := refines_trans hr' (refines_absorb (q * p ^ u) (p ^ t) _)
      simp only [wordToggle, if_neg hlt, List.tail_cons]
      simpa [wordFactor, hexp, pow_add, mul_assoc] using hh


noncomputable def wordMu (p q k : ℕ) (x : Multiset ℕ) : ℤ :=
  ∑ w ∈ (words k).filter (fun w => wordFactor p q k w = x), (-1 : ℤ) ^ w.length

private theorem wordFactor_nil {p q k : ℕ} (hq : q.Prime) :
    wordFactor p q k [] = top (q * p ^ k) := by
  simp [wordFactor, top, hq.ne_one]

private theorem wordMu_top {p q k : ℕ} (hq : q.Prime) :
    wordMu p q k (top (q * p ^ k)) = 1 := by
  have hfilter : (words k).filter (fun w => wordFactor p q k w = top (q * p ^ k)) = {[]} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, he⟩
      have hc := congrArg Multiset.card he
      simp [wordFactor, top, hq.ne_one] at hc
      exact hc
    · rintro rfl
      exact ⟨mem_words.mpr (by simp), wordFactor_nil hq⟩
  simp [wordMu, hfilter]

private theorem wordMu_upper_zero {p q k u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hu : u < k) (s : Multiset ℕ) :
    (∑ y ∈ upper (q * p ^ k) ((q * p ^ u) ::ₘ s), wordMu p q k y) = 0 := by
  simp only [wordMu]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  have hfilter : (words k).filter (fun w => wordFactor p q k w ∈ upper (q * p ^ k) ((q * p ^ u) ::ₘ s)) =
      (words k).filter (fun w => Refines ((q * p ^ u) ::ₘ s) (wordFactor p q k w)) := by
    apply Finset.filter_congr
    intro w hw
    simp [upper, wordFactor_mem hp hq hw]
  rw [hfilter]
  let S := (words k).filter (fun w => Refines ((q * p ^ u) ::ₘ s) (wordFactor p q k w))
  have hdata (w : List ℕ) (hw : w ∈ S) :=
    wordToggle_properties (show 0 < k - u by omega)
      (mem_words.mpr ⟨word_upper_sum_le hp hq hpq (by omega)
        (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2,
        (mem_words.mp (Finset.mem_filter.mp hw).1).2⟩)
  apply Finset.sum_involution (fun w _ => wordToggle (k - u) w)
  · intro w hw; exact (hdata w hw).2.2.1
  · intro w hw _; exact (hdata w hw).2.2.2
  · intro w hw
    have ht := mem_words.mp (hdata w hw).1
    exact Finset.mem_filter.mpr ⟨mem_words.mpr ⟨by omega, ht.2⟩,
      word_toggle_refines hp hq hpq hu (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2⟩
  · intro w hw; exact (hdata w hw).2.1

private theorem follows_of_upper_zero {n : ℕ} {mu : Multiset ℕ → ℤ}
    (ht : mu (top n) = 1)
    (hz : ∀ x ∈ factorizations n, x ≠ top n → (∑ y ∈ upper n x, mu y) = 0) :
    FollowsMoebius n mu := by
  refine ⟨ht, ?_⟩
  intro x hx hne
  have he : upper n x = insert x ((factorizations n).filter (fun y => x ≠ y ∧ Refines x y)) := by
    ext y
    simp only [upper, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, hxy⟩
      by_cases heq : x = y
      · exact Or.inl heq.symm
      · exact Or.inr ⟨hy, heq, hxy⟩
    · rintro (rfl | ⟨hy, hne, hxy⟩)
      · exact ⟨hx, refines_refl _⟩
      · exact ⟨hy, hxy⟩
  have hh := hz x hx hne
  rw [he, Finset.sum_insert (by simp)] at hh
  omega

theorem wordMu_follows {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) :
    FollowsMoebius (q * p ^ k) (wordMu p q k) := by
  apply follows_of_upper_zero (wordMu_top hq)
  intro x hx hne
  obtain ⟨u, l, he, hsum, hpos⟩ := simple_prime_power_normal_form hp hq hpq (by simpa [mul_comm] using hx)
  have hu : u < k := by
    have hle : u ≤ k := by omega
    by_contra h
    have hue : u = k := by omega
    have hl : l.sum = 0 := by omega
    have hl0 : l = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro t ht
      have ht0 := (Multiset.sum_eq_zero_iff.mp hl) t ht
      have := hpos t ht
      omega
    apply hne
    simp [he, hue, hl0, top, hq.ne_one, mul_comm]
  rw [he]
  simpa only [mul_comm (p ^ u) q] using wordMu_upper_zero hp hq hpq hu (l.map (fun b => p ^ b))

theorem wordMu_eq_signed_card (p q k : ℕ) (x : Multiset ℕ) :
    wordMu p q k x = (-1 : ℤ) ^ (x.card - 1) *
      (((words k).filter (fun w => wordFactor p q k w = x)).card : ℤ) := by
  unfold wordMu
  calc
    _ = ∑ _w ∈ (words k).filter (fun w => wordFactor p q k w = x), (-1 : ℤ) ^ (x.card - 1) := by
      apply Finset.sum_congr rfl
      intro w hw
      have he := (Finset.mem_filter.mp hw).2
      have hc := congrArg Multiset.card he
      simp only [wordFactor, Multiset.card_cons, Multiset.card_map, Multiset.coe_card] at hc
      have he' : w.length = x.card - 1 := by omega
      rw [he']
    _ = _ := by simp [mul_comm]

theorem follows_simple_prime_power_factorization {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * p ^ k) mu) {x : Multiset ℕ} (hx : x ∈ factorizations (q * p ^ k)) : mu x = (-1 : ℤ) ^ (x.card - 1) * (((words k).filter (fun w => wordFactor p q k w = x)).card : ℤ) := by
  rw [moebius_unique hm (wordMu_follows hp hq hpq k) x hx]
  exact wordMu_eq_signed_card p q k x

theorem a_simple_prime_column {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) : a (q * p ^ k) = 2 ^ k := by
  have habs (x : Multiset ℕ) : (wordMu p q k x).natAbs =
      ((words k).filter (fun w => wordFactor p q k w = x)).card := by
    rw [wordMu_eq_signed_card]
    simp [Int.natAbs_mul, Int.natAbs_pow]
  rw [← a_well_defined (wordMu_follows hp hq hpq k)]
  simp_rw [habs]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hf : (words k).filter (fun w => wordFactor p q k w ∈ factorizations (q * p ^ k)) = words k := by
    apply Finset.filter_eq_self.mpr
    intro w hw
    exact wordFactor_mem hp hq hw
  rw [hf, card_words]

end OMA.S_oeis_a369713
#print axioms OMA.S_oeis_a369713.follows_simple_prime_power_factorization
#print axioms OMA.S_oeis_a369713.a_simple_prime_column

namespace OMA.S_oeis_a369713
open Classical
noncomputable def boundedWords : ℕ → Finset (List ℕ)
  | 0 => ∅
  | n + 1 => {[]} ∪ (Finset.range n).biUnion fun j =>
      (boundedWords ((n + 1) / (j + 2))).image (List.cons (j + 2))
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem mem_boundedWords {n : ℕ} {w : List ℕ} :
    w ∈ boundedWords n ↔ w.prod ≤ n ∧ ∀ t ∈ w, 2 ≤ t := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    have hprod (w : List ℕ) (h : ∀ t ∈ w, 2 ≤ t) : 0 < w.prod :=
      List.prod_pos (fun t ht => by have := h t ht; omega)
    cases n with
    | zero =>
      simp only [boundedWords, Finset.notMem_empty, false_iff, not_and]
      intro hs hp
      have := hprod w hp
      omega
    | succ n =>
      rw [boundedWords]
      cases w with
      | nil => simp
      | cons t w =>
        simp only [Finset.mem_union, Finset.mem_singleton, List.cons_ne_nil, false_or,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, List.cons.injEq]
        constructor
        · rintro ⟨j, hj, v, hv, ht, rfl⟩
          subst t
          obtain ⟨hs, hp⟩ := (ih _ (Nat.div_lt_self (by omega) (by omega))).mp hv
          simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
          exact ⟨by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (show 0 < j + 2 by omega)).mp hs, by omega, hp⟩
        · rintro ⟨hs, hp⟩
          have ht := hp t (by simp)
          have hpw : ∀ a ∈ w, 2 ≤ a := fun a ha => hp a (by simp [ha])
          have hwpos := hprod w hpw
          have htbound : t ≤ n + 1 := by simp only [List.prod_cons] at hs; nlinarith
          refine ⟨t - 2, by omega, w, ?_, by omega, rfl⟩
          apply (ih _ (Nat.div_lt_self (by omega) (by omega))).mpr
          refine ⟨?_, hpw⟩
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          have he : t - 2 + 2 = t := by omega
          simpa [he, Nat.mul_comm] using hs

private theorem floor_square_sum_bound (n : ℕ) :
    (1 : ℝ) + ∑ j ∈ Finset.range n, (((n + 1) / (j + 2) : ℕ) : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
  have hterm (j : ℕ) : (((n + 1) / (j + 2) : ℕ) : ℝ) ^ 2 ≤
      (n + 1 : ℝ) ^ 2 * ((1 : ℝ) / (j + 1) - 1 / (j + 2)) := by
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    have hj2 : (0 : ℝ) < j + 2 := by positivity
    have hd : (((n + 1) / (j + 2) : ℕ) : ℝ) ≤ (n + 1 : ℝ) / (j + 2) := by
      have hh := Nat.div_mul_le_self (n + 1) (j + 2)
      have hh' : (((n + 1) / (j + 2) : ℕ) : ℝ) * (j + 2) ≤ n + 1 := by exact_mod_cast hh
      exact (le_div_iff₀ hj2).mpr hh'
    calc
      _ ≤ ((n + 1 : ℝ) / (j + 2)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hd
      _ ≤ _ := by
        field_simp
        nlinarith [sq_nonneg (n + 1 : ℝ)]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range n) => hterm j)
  rw [← Finset.mul_sum] at hs
  have ht : (∑ j ∈ Finset.range n, ((1 : ℝ) / (j + 1) - 1 / (j + 2))) = 1 - 1 / (n + 1) := by
    have hh := Finset.sum_range_sub' (fun j : ℕ => (1 : ℝ) / (j + 1)) n
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using hh
  rw [ht] at hs
  have hn : (0 : ℝ) < n + 1 := by positivity
  have he : (n + 1 : ℝ) ^ 2 * (1 - 1 / (n + 1)) = (n + 1 : ℝ) ^ 2 - (n + 1) := by
    field_simp
  rw [he] at hs
  nlinarith [show (0 : ℝ) ≤ n by positivity]

theorem card_boundedWords_le_square (n : ℕ) : (boundedWords n).card ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [boundedWords]
    | succ n =>
      have hc : (boundedWords (n + 1)).card ≤ 1 +
          ∑ j ∈ Finset.range n, (boundedWords ((n + 1) / (j + 2))).card := by
        rw [boundedWords]
        calc
          _ ≤ ({[]} : Finset (List ℕ)).card +
              ((Finset.range n).biUnion fun j => (boundedWords ((n + 1) / (j + 2))).image (List.cons (j + 2))).card :=
            Finset.card_union_le _ _
          _ ≤ _ := by
            simp only [Finset.card_singleton]
            apply Nat.add_le_add_left
            exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _ => Finset.card_image_le))
      have hi : (boundedWords (n + 1)).card ≤ 1 + ∑ j ∈ Finset.range n, ((n + 1) / (j + 2)) ^ 2 :=
        hc.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => ih _ (Nat.div_lt_self (by omega) (by omega)))) 1)
      have hb : 1 + ∑ j ∈ Finset.range n, ((n + 1) / (j + 2)) ^ 2 ≤ (n + 1) ^ 2 := by
        exact_mod_cast floor_square_sum_bound n
      exact hi.trans hb

noncomputable def divisorWords (n : ℕ) : Finset (List ℕ) :=
  (boundedWords n).filter (fun w => w.prod ∣ n)

private theorem positive_word_prod {w : List ℕ} (hp : ∀ t ∈ w, 2 ≤ t) : 0 < w.prod :=
  List.prod_pos (fun t ht => by have := hp t ht; omega)

theorem mem_divisorWords {n : ℕ} (hn : 0 < n) {w : List ℕ} :
    w ∈ divisorWords n ↔ w.prod ∣ n ∧ ∀ t ∈ w, 2 ≤ t := by
  simp only [divisorWords, Finset.mem_filter, mem_boundedWords]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Nat.le_of_dvd hn h.1, h.2⟩, h.1⟩⟩

def mulToggle (M : ℕ) (w : List ℕ) : List ℕ :=
  if w.prod < M then (M / w.prod) :: w else w.tail

theorem mulToggle_properties {M : ℕ} (hM : 1 < M) {w : List ℕ}
    (hw : w ∈ divisorWords M) :
    mulToggle M w ∈ divisorWords M ∧ mulToggle M (mulToggle M w) = w ∧
    (-1 : ℤ) ^ w.length + (-1 : ℤ) ^ (mulToggle M w).length = 0 ∧ mulToggle M w ≠ w := by
  obtain ⟨hd, hp⟩ := (mem_divisorWords (by omega)).mp hw
  have hwpos := positive_word_prod hp
  have hle := Nat.le_of_dvd (by omega : 0 < M) hd
  by_cases hlt : w.prod < M
  · have he : M / w.prod * w.prod = M := Nat.div_mul_cancel hd
    have hquot : 2 ≤ M / w.prod := by nlinarith
    have ht : mulToggle M w = (M / w.prod) :: w := by simp [mulToggle, hlt]
    rw [ht]
    refine ⟨(mem_divisorWords (by omega)).mpr ?_, ?_, ?_, ?_⟩
    · simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by rw [he], hquot, hp⟩
    · simp [mulToggle, he]
    · simp [pow_succ]
    · intro heq; have := congrArg List.length heq; simp at this
  · have he : w.prod = M := by omega
    cases w with
    | nil => simp at he; omega
    | cons t w =>
      have ht : 2 ≤ t := hp t (by simp)
      have hpw : ∀ a ∈ w, 2 ≤ a := fun a ha => hp a (by simp [ha])
      have hwpos := positive_word_prod hpw
      have he' : t * w.prod = M := he
      have hsmall : w.prod < M := by nlinarith
      have hquot : M / w.prod = t := by rw [← he']; exact Nat.mul_div_cancel t hwpos
      have heq : mulToggle M (t :: w) = w := by simp only [mulToggle, if_neg hlt, List.tail_cons]
      rw [heq]
      refine ⟨(mem_divisorWords (by omega)).mpr ⟨?_, hpw⟩, ?_, ?_, ?_⟩
      · rw [← he']; exact dvd_mul_left _ _
      · simp [mulToggle, hsmall, hquot]
      · simp [pow_succ]
      · intro heq; have := congrArg List.length heq; simp at this

def multiplicativeFactor (q N : ℕ) (w : List ℕ) : Multiset ℕ :=
  (q * (N / w.prod)) ::ₘ (w : Multiset ℕ)

private theorem multiplicativeFactor_mem {q N : ℕ} (hq : q.Prime) (hN : 0 < N)
    {w : List ℕ} (hw : w ∈ divisorWords N) :
    multiplicativeFactor q N w ∈ factorizations (q * N) := by
  obtain ⟨hd, hp⟩ := (mem_divisorWords hN).mp hw
  have he := Nat.div_mul_cancel hd
  have hquot : 0 < Nat.div N w.prod := Nat.div_pos (Nat.le_of_dvd hN hd) (positive_word_prod hp)
  apply mem_factorizations_iff.mpr
  constructor
  · simpa [multiplicativeFactor, mul_assoc] using congrArg (q * ·) he
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · change Nat.le 2 (q * Nat.div N w.prod)
      exact Nat.le_trans hq.two_le (by simpa using Nat.mul_le_mul_left q (Nat.succ_le_of_lt hquot))
    · exact hp t (by simpa using ht)

private theorem divisor_word_not_dvd {q N : ℕ} (hN : 0 < N) (hqn : ¬ q ∣ N)
    {w : List ℕ} (hw : w ∈ divisorWords N) : ∀ t ∈ (w : Multiset ℕ), ¬ q ∣ t := by
  intro t ht hqt
  exact hqn (hqt.trans ((Multiset.dvd_prod ht).trans ((mem_divisorWords hN).mp hw).1))

private theorem mul_word_upper_dvd {q N d : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) (hd : 0 < d) {s : Multiset ℕ} {w : List ℕ}
    (hw : w ∈ divisorWords N)
    (hr : Refines ((q * d) ::ₘ s) (multiplicativeFactor q N w)) : w.prod ∣ N / d := by
  have hmark := refines_marker_dvd (dvd_mul_right q d) (divisor_word_not_dvd hN hqn hw) hr
  obtain ⟨c, hc⟩ := hmark
  have hc' : N / w.prod = d * c := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [mul_assoc] using hc)
  have hn := Nat.div_mul_cancel ((mem_divisorWords hN).mp hw).1
  have hNe : N = d * (c * w.prod) := by rw [hc'] at hn; nlinarith [hn]
  rw [hNe, Nat.mul_div_cancel_left _ hd]
  exact dvd_mul_left _ _

private theorem mul_word_toggle_refines {q N d : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) (hd : 0 < d) (hdN : d ∣ N) (hM : 1 < N / d)
    {s : Multiset ℕ} {w : List ℕ} (hw : w ∈ divisorWords N)
    (hr : Refines ((q * d) ::ₘ s) (multiplicativeFactor q N w)) :
    Refines ((q * d) ::ₘ s) (multiplicativeFactor q N (mulToggle (N / d) w)) := by
  have hwp := positive_word_prod ((mem_divisorWords hN).mp hw).2
  have hdiv := mul_word_upper_dvd hq hN hqn hd hw hr
  have heN : d * (N / d) = N := Nat.mul_div_cancel' hdN
  by_cases hlt : w.prod < N / d
  · have he : (N / d / w.prod) * w.prod = N / d := Nat.div_mul_cancel hdiv
    have hmark : N / w.prod = d * (N / d / w.prod) := by
      apply Nat.eq_of_mul_eq_mul_right hwp
      rw [Nat.div_mul_cancel ((mem_divisorWords hN).mp hw).1, mul_assoc, he, heN]
    have hr' : Refines ((q * d) ::ₘ s) ((q * d * (N / d / w.prod)) ::ₘ (w : Multiset ℕ)) := by
      simpa [multiplicativeFactor, hmark, mul_assoc] using hr
    have hsmall := (refines_marked_iff (Nat.mul_pos hq.pos hd)
      (dvd_mul_right q d) (divisor_word_not_dvd hN hqn hw)).mp hr'
    have hh := refines_cons (q * d) hsmall
    have hquot : N / (N / d) = d := by
      calc
        _ = (d * (N / d)) / (N / d) := congrArg (fun z => z / (N / d)) heN.symm
        _ = d := Nat.mul_div_cancel d (by omega)
    simpa [mulToggle, hlt, multiplicativeFactor, he, hquot] using hh
  · have he : w.prod = N / d := by have := Nat.le_of_dvd (by omega : 0 < N / d) hdiv; omega
    cases w with
    | nil => simp at he; omega
    | cons t w =>
      have hquot : N / (t * w.prod) = d := by
        rw [show t * w.prod = N / d from he]
        calc
          _ = (d * (N / d)) / (N / d) := congrArg (fun z => z / (N / d)) heN.symm
          _ = d := Nat.mul_div_cancel d (by omega)
      have hpw : 0 < w.prod := positive_word_prod (fun a ha => ((mem_divisorWords hN).mp hw).2 a (by simp [ha]))
      have hnew : N / w.prod = d * t := by
        have he' : N = (d * t) * w.prod := by rw [← heN, ← he]; simp [mul_assoc]
        rw [he']; exact Nat.mul_div_cancel _ hpw
      have hr' : Refines ((q * d) ::ₘ s) ((q * d) ::ₘ t ::ₘ (w : Multiset ℕ)) := by
        simpa [multiplicativeFactor, hquot] using hr
      have hh := refines_trans hr' (refines_absorb (q * d) t _)
      simp only [mulToggle, if_neg hlt, List.tail_cons]
      simpa [multiplicativeFactor, hnew, mul_assoc] using hh

end OMA.S_oeis_a369713
#print axioms OMA.S_oeis_a369713.card_boundedWords_le_square

namespace OMA.S_oeis_a369713
open Classical
noncomputable def multiplicativeMu (q N : ℕ) (x : Multiset ℕ) : ℤ :=
  ∑ w ∈ (divisorWords N).filter (fun w => multiplicativeFactor q N w = x), (-1 : ℤ) ^ w.length

private theorem multiplicativeMu_top {q N : ℕ} (hq : q.Prime) (hN : 0 < N) :
    multiplicativeMu q N (top (q * N)) = 1 := by
  have hfilter : (divisorWords N).filter (fun w => multiplicativeFactor q N w = top (q * N)) = {[]} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, he⟩
      have hc := congrArg Multiset.card he
      simpa [multiplicativeFactor, top, hq.ne_one] using hc
    · rintro rfl
      refine ⟨(mem_divisorWords hN).mpr (by simp), ?_⟩
      simp [multiplicativeFactor, top, hq.ne_one]
  simp [multiplicativeMu, hfilter]

private theorem multiplicativeMu_upper_zero {q N d : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) (hd : 0 < d) (hdN : d ∣ N) (hM : 1 < N / d) (s : Multiset ℕ) :
    (∑ y ∈ upper (q * N) ((q * d) ::ₘ s), multiplicativeMu q N y) = 0 := by
  simp only [multiplicativeMu]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  have hfilter : (divisorWords N).filter (fun w => multiplicativeFactor q N w ∈ upper (q * N) ((q * d) ::ₘ s)) =
      (divisorWords N).filter (fun w => Refines ((q * d) ::ₘ s) (multiplicativeFactor q N w)) := by
    apply Finset.filter_congr
    intro w hw
    simp [upper, multiplicativeFactor_mem hq hN hw]
  rw [hfilter]
  let S := (divisorWords N).filter (fun w => Refines ((q * d) ::ₘ s) (multiplicativeFactor q N w))
  have hdata (w : List ℕ) (hw : w ∈ S) :=
    mulToggle_properties hM ((mem_divisorWords (by omega : 0 < N / d)).mpr
      ⟨mul_word_upper_dvd hq hN hqn hd (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2,
        ((mem_divisorWords hN).mp (Finset.mem_filter.mp hw).1).2⟩)
  apply Finset.sum_involution (fun w _ => mulToggle (N / d) w)
  · intro w hw; exact (hdata w hw).2.2.1
  · intro w hw _; exact (hdata w hw).2.2.2
  · intro w hw
    have ht := (mem_divisorWords (by omega : 0 < N / d)).mp (hdata w hw).1
    exact Finset.mem_filter.mpr ⟨(mem_divisorWords hN).mpr
      ⟨ht.1.trans (Nat.div_dvd_of_dvd hdN), ht.2⟩,
      mul_word_toggle_refines hq hN hqn hd hdN hM (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2⟩
  · intro w hw; exact (hdata w hw).2.1

theorem multiplicativeMu_follows {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) :
    FollowsMoebius (q * N) (multiplicativeMu q N) := by
  apply follows_of_upper_zero (multiplicativeMu_top hq hN)
  intro x hx hne
  obtain ⟨d, s, he, hm, hs⟩ := simple_prime_split hq hqn hx
  have hd : 0 < d := by nlinarith [Nat.zero_le s.prod]
  have hdN : d ∣ N := ⟨s.prod, hm.symm⟩
  have hquot : N / d = s.prod := by rw [← hm]; exact Nat.mul_div_cancel_left _ hd
  have hsp : 0 < s.prod := by nlinarith
  have hM : 1 < N / d := by
    rw [hquot]
    by_contra h
    have hs1 : s.prod = 1 := by omega
    have hs0 : s = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro t ht
      have ht2 : 2 ≤ t := factorization_factors hx t (by rw [he]; simp [ht])
      have htd := Nat.le_of_dvd hsp (Multiset.dvd_prod ht)
      omega
    have hd' : d = N := by simpa [hs0] using hm
    apply hne
    simp [he, hs0, hd', top, hq.ne_one]
  rw [he]
  exact multiplicativeMu_upper_zero hq hN hqn hd hdN hM s

theorem multiplicativeMu_eq_signed_card (q N : ℕ) (x : Multiset ℕ) :
    multiplicativeMu q N x = (-1 : ℤ) ^ (x.card - 1) *
      (((divisorWords N).filter (fun w => multiplicativeFactor q N w = x)).card : ℤ) := by
  unfold multiplicativeMu
  calc
    _ = ∑ _w ∈ (divisorWords N).filter (fun w => multiplicativeFactor q N w = x), (-1 : ℤ) ^ (x.card - 1) := by
      apply Finset.sum_congr rfl
      intro w hw
      have he := (Finset.mem_filter.mp hw).2
      have hc := congrArg Multiset.card he
      simp only [multiplicativeFactor, Multiset.card_cons, Multiset.coe_card] at hc
      have he' : w.length = x.card - 1 := by omega
      rw [he']
    _ = _ := by simp [mul_comm]

theorem a_simple_prime_eq_card {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) :
    a (q * N) = (divisorWords N).card := by
  have habs (x : Multiset ℕ) : (multiplicativeMu q N x).natAbs =
      ((divisorWords N).filter (fun w => multiplicativeFactor q N w = x)).card := by
    rw [multiplicativeMu_eq_signed_card]
    simp [Int.natAbs_mul, Int.natAbs_pow]
  rw [← a_well_defined (multiplicativeMu_follows hq hN hqn)]
  simp_rw [habs]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro w hw
  exact multiplicativeFactor_mem hq hN hw

theorem a_simple_prime_le_square {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) : a (q * N) ≤ N ^ 2 := by
  rw [a_simple_prime_eq_card hq hN hqn]
  exact (Finset.card_filter_le _ _).trans (card_boundedWords_le_square N)

theorem main_simple_prime_factor (n : ℕ) (hn : 0 < n) {q : ℕ} (hq : q.Prime) (hqd : q ∣ n) (hq2 : ¬ q ^ 2 ∣ n) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) 2 := by
  obtain ⟨N, rfl⟩ := hqd
  have hN : 0 < N := by nlinarith
  have hqn : ¬ q ∣ N := by
    rintro ⟨t, rfl⟩
    apply hq2
    exact ⟨t, by ring⟩
  refine ⟨moebius (q * N), moebius_follows _, ?_⟩
  have ha := a_simple_prime_le_square hq hN hqn
  have hle : N ≤ q * N := by nlinarith [hq.two_le]
  have hbound : a (q * N) ≤ (q * N) ^ 2 := ha.trans (Nat.pow_le_pow_left hle 2)
  have hr : (a (q * N) : ℝ) ≤ (q * N : ℕ) ^ 2 := by exact_mod_cast hbound
  change (∑ x ∈ factorizations (q * N), ((moebius (q * N) x).natAbs : ℝ)) ≤ (↑(q * N) : ℝ) ^ (2 : ℝ)
  rw [Real.rpow_two]
  simpa only [a, Nat.cast_sum, Nat.cast_mul] using hr

end OMA.S_oeis_a369713
#print axioms OMA.S_oeis_a369713.a_simple_prime_le_square
#print axioms OMA.S_oeis_a369713.main_simple_prime_factor

namespace OMA.S_oeis_a369713
open Classical
private theorem card_le_multiplicity_times_max (E m : ℕ) (x : Multiset ℕ)
    (hp : ∀ t ∈ x, 0 < t) (hc : ∀ t, x.count t ≤ E) (hm : ∀ t ∈ x, t ≤ m) :
    x.card ≤ E * m := by
  have hsub : x.toFinset ⊆ Finset.Icc 1 m := by
    intro t ht
    have htx := Multiset.mem_toFinset.mp ht
    exact Finset.mem_Icc.mpr ⟨hp t htx, hm t htx⟩
  calc
    x.card = ∑ t ∈ x.toFinset, x.count t := (Multiset.toFinset_sum_count_eq x).symm
    _ ≤ ∑ t ∈ x.toFinset, E := Finset.sum_le_sum (fun t _ => hc t)
    _ = E * x.toFinset.card := by simp [Nat.mul_comm]
    _ ≤ E * (Finset.Icc 1 m).card := Nat.mul_le_mul_left E (Finset.card_le_card hsub)
    _ = E * m := by simp

private theorem self_le_two_pow (E : ℕ) : E ≤ 2 ^ E := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ]
    have hpos : 0 < 2 ^ E := pow_pos (by omega) E
    omega

theorem factorial_le_prod_pow_of_multiplicity (E : ℕ) (x : Multiset ℕ)
    (hp : ∀ t ∈ x, 2 ≤ t) (hc : ∀ t, x.count t ≤ E) :
    x.card.factorial ≤ x.prod ^ (E + 1) := by
  induction hk : x.card using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hx : x = 0
    · subst x; simp at hk; subst k; simp
    have hne : x.toFinset.Nonempty := by
      obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hx
      exact ⟨t, Multiset.mem_toFinset.mpr ht⟩
    let m := x.toFinset.max' hne
    have hmx : m ∈ x := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hm : ∀ t ∈ x, t ≤ m := fun t ht => Finset.le_max' _ _ (Multiset.mem_toFinset.mpr ht)
    have hm2 : 2 ≤ m := hp m hmx
    have hcard : x.card ≤ m ^ (E + 1) := by
      calc
        _ ≤ E * m := card_le_multiplicity_times_max E m x (fun t ht => by have := hp t ht; omega) hc hm
        _ ≤ 2 ^ E * m := Nat.mul_le_mul_right m (self_le_two_pow E)
        _ ≤ m ^ E * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm2 E)
        _ = _ := (pow_succ m E).symm
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmx
    have hle : s ≤ x := by rw [hs]; exact Multiset.le_cons_self _ _
    have hsp : ∀ t ∈ s, 2 ≤ t := fun t ht => hp t (Multiset.mem_of_le hle ht)
    have hsc : ∀ t, s.count t ≤ E := fun t => (Multiset.count_le_of_le t hle).trans (hc t)
    have hsize : s.card + 1 = k := by rw [← hk, hs]; simp
    have hi := ih s.card (by omega) s hsp hsc rfl
    have hk' : k = s.card + 1 := hsize.symm
    rw [hk', Nat.factorial_succ, hs, Multiset.prod_cons, mul_pow]
    exact Nat.mul_le_mul (by omega) hi

theorem omega_factorial_le_of_bounded_exponents {n E : ℕ} (hn : 0 < n)
    (he : ∀ p, n.factorization p ≤ E) : n.primeFactorsList.length.factorial ≤ n ^ (E + 1) := by
  have hh := factorial_le_prod_pow_of_multiplicity E (primeBottom n)
    (fun p hp => (Nat.prime_of_mem_primeFactorsList (by simpa [primeBottom] using hp)).two_le)
    (fun p => by simpa [primeBottom] using he p)
  simpa [primeBottom, Nat.prod_primeFactorsList (ne_of_gt hn)] using hh

theorem a_le_of_bounded_exponents {n E : ℕ} (hn : 0 < n)
    (he : ∀ p, n.factorization p ≤ E) : a n ≤ n ^ (2 * (E + 1)) := by
  by_cases h1 : n = 1
  · simp [h1, a_one]
  have hf := omega_factorial_le_of_bounded_exponents hn he
  have hf' : (n.primeFactorsList.length - 1).factorial ≤ n ^ (E + 1) :=
    (Nat.factorial_le (Nat.sub_le _ _)).trans hf
  calc
    _ ≤ n.primeFactorsList.length.factorial * (n.primeFactorsList.length - 1).factorial :=
      a_factorial_bound (by omega)
    _ ≤ n ^ (E + 1) * n ^ (E + 1) := Nat.mul_le_mul hf hf'
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem main_bounded_exponents_explicit (E n : ℕ) (hn : 0 < n) (he : ∀ p, n.factorization p ≤ E) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) (2 * (E + 1) : ℕ) := by
  refine ⟨moebius n, moebius_follows n, ?_⟩
  have hr : (a n : ℝ) ≤ (n : ℝ) ^ (2 * (E + 1)) := by exact_mod_cast a_le_of_bounded_exponents hn he
  change (∑ x ∈ factorizations n, ((moebius n x).natAbs : ℝ)) ≤ (n : ℝ) ^ ((2 * (E + 1) : ℕ) : ℝ)
  rw [Real.rpow_natCast]
  simpa only [a, Nat.cast_sum] using hr

theorem main_bounded_exponents (E : ℕ) : ∃ c : ℝ, ∀ n : ℕ, 0 < n → (∀ p, n.factorization p ≤ E) → ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) c := by
  exact ⟨(2 * (E + 1) : ℕ), fun n hn he => main_bounded_exponents_explicit E n hn he⟩

end OMA.S_oeis_a369713
#print axioms OMA.S_oeis_a369713.main_bounded_exponents_explicit
#print axioms OMA.S_oeis_a369713.main_bounded_exponents

namespace OMA.S_oeis_a369713
open Classical

theorem two_size_representation_rigid {ι : Type*} [Fintype ι] {r s : ℕ}
    (hr : 0 < r) (hrs : r < s) (u v u' v' : ι → ℕ)
    (hu : ∀ i, u i ≤ 1) (htotal : ∑ i, u i = ∑ i, u' i)
    (hbin : ∀ i, r * u i + s * v i = r * u' i + s * v' i) : u = u' ∧ v = v' := by
  classical
  have hle (i : ι) : u i ≤ u' i := by
    by_contra h
    have hi := hu i
    have h1 : u i = 1 := by omega
    have h0 : u' i = 0 := by omega
    have hb := hbin i
    rw [h1, h0] at hb
    simp only [mul_one, mul_zero, zero_add] at hb
    have hv : v i < v' i := by nlinarith
    have hv' : v i + 1 ≤ v' i := by omega
    nlinarith
  have he (i : ι) : u i = u' i := by
    by_contra h
    have hlt : ∑ j, u j < ∑ j, u' j :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, by have := hle i; omega⟩
    omega
  constructor
  · exact funext he
  · funext i
    have hb := hbin i
    rw [he i] at hb
    have hs : 0 < s := by omega
    nlinarith


private theorem two_size_first_le {r s u v u' v' : ℕ}
    (hr : 0 < r) (hrs : r < s) (hu : u ≤ 1)
    (hb : r * u + s * v = r * u' + s * v') : u ≤ u' := by
  by_contra h
  have h1 : u = 1 := by omega
  have h0 : u' = 0 := by omega
  rw [h1, h0] at hb
  simp only [mul_one, mul_zero, zero_add] at hb
  have hv : v < v' := by nlinarith
  have hv' : v + 1 ≤ v' := by omega
  nlinarith

private theorem two_size_first_sum_le {r s : ℕ} (hr : 0 < r) (hrs : r < s)
    (c d : Multiset (ℕ × ℕ)) (hc : ∀ z ∈ c, z.1 ≤ 1)
    (hm : c.map (fun z => r * z.1 + s * z.2) = d.map (fun z => r * z.1 + s * z.2)) :
    (c.map Prod.fst).sum ≤ (d.map Prod.fst).sum := by
  induction c using Multiset.induction_on generalizing d with
  | empty => simp
  | cons z c ih =>
    have hz : r * z.1 + s * z.2 ∈ d.map (fun z => r * z.1 + s * z.2) := by rw [← hm]; simp
    obtain ⟨z', hz', he⟩ := Multiset.mem_map.mp hz
    obtain ⟨d, rfl⟩ := Multiset.exists_cons_of_mem hz'
    have hm' : c.map (fun z => r * z.1 + s * z.2) = d.map (fun z => r * z.1 + s * z.2) := by
      simpa [he] using hm
    have hi := ih d (fun a ha => hc a (by simp [ha])) hm'
    have hle := two_size_first_le hr hrs (hc z (by simp)) he.symm
    simpa only [Multiset.map_cons, Multiset.sum_cons] using Nat.add_le_add hle hi

theorem two_size_multiset_representation_rigid {r s : ℕ} (hr : 0 < r) (hrs : r < s) (c d : Multiset (ℕ × ℕ)) (hc : ∀ z ∈ c, z.1 ≤ 1) (hm : c.map (fun z => r * z.1 + s * z.2) = d.map (fun z => r * z.1 + s * z.2)) (ht : (c.map Prod.fst).sum = (d.map Prod.fst).sum) : c = d := by
  induction c using Multiset.induction_on generalizing d with
  | empty =>
    have hd : d = 0 := by simpa using hm
    exact hd.symm
  | cons z c ih =>
    have hz : r * z.1 + s * z.2 ∈ d.map (fun z => r * z.1 + s * z.2) := by rw [← hm]; simp
    obtain ⟨z', hz', he⟩ := Multiset.mem_map.mp hz
    obtain ⟨d, rfl⟩ := Multiset.exists_cons_of_mem hz'
    have hm' : c.map (fun z => r * z.1 + s * z.2) = d.map (fun z => r * z.1 + s * z.2) := by
      simpa [he] using hm
    have hle := two_size_first_le hr hrs (hc z (by simp)) he.symm
    have hc' : ∀ a ∈ c, a.1 ≤ 1 := fun a ha => hc a (by simp [ha])
    have hsumle := two_size_first_sum_le hr hrs c d hc' hm'
    simp only [Multiset.map_cons, Multiset.sum_cons] at ht
    have hfst : z.1 = z'.1 := by omega
    have hsnd : z.2 = z'.2 := by rw [← hfst] at he; nlinarith
    have heq : z = z' := Prod.ext hfst hsnd
    subst z'
    have htail : (c.map Prod.fst).sum = (d.map Prod.fst).sum := by omega
    rw [ih d hc' hm' htail]



def twoSize (r s a b : ℕ) : Multiset ℕ := Multiset.replicate a r + Multiset.replicate b s

def BiRepresentation (r s a b : ℕ) (y : Multiset ℕ) : Prop :=
  ∃ c : Multiset (ℕ × ℕ), (c.map Prod.fst).sum = a ∧ (c.map Prod.snd).sum = b ∧
    c.map (fun z => r * z.1 + s * z.2) = y

private theorem two_size_block_sum {r s : ℕ} (hrs : r ≠ s) (c : Multiset ℕ)
    (hc : ∀ t ∈ c, t = r ∨ t = s) : c.sum = r * c.count r + s * c.count s := by
  classical
  induction c using Multiset.induction_on with
  | empty => simp
  | cons t c ih =>
    have ht := hc t (by simp)
    have hh := ih (fun v hv => hc v (by simp [hv]))
    rcases ht with rfl | rfl
    · simp [hh, hrs, hrs.symm]; ring
    · simp [hh, hrs, hrs.symm]; ring

private theorem two_size_blocks_sum (r s : ℕ) (c : Multiset (ℕ × ℕ)) :
    (c.map (fun z => twoSize r s z.1 z.2)).sum =
      twoSize r s (c.map Prod.fst).sum (c.map Prod.snd).sum := by
  induction c using Multiset.induction_on with
  | empty => simp [twoSize]
  | cons z c ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih]
    simp only [twoSize, Multiset.replicate_add]
    ac_rfl

theorem merges_two_size_iff {r s a b : ℕ} (hrs : r ≠ s) (y : Multiset ℕ) : Merges (twoSize r s a b) y ↔ BiRepresentation r s a b y := by
  classical
  constructor
  · rintro ⟨blocks, hb, hy⟩
    have hgood (c : Multiset ℕ) (hc : c ∈ blocks) : ∀ t ∈ c, t = r ∨ t = s := by
      intro t ht
      have hm : t ∈ blocks.sum := by
        change t ∈ blocks.join
        exact Multiset.mem_join.mpr ⟨c, hc, ht⟩
      rw [hb] at hm
      rcases Multiset.mem_add.mp hm with hm | hm
      · exact Or.inl (Multiset.eq_of_mem_replicate hm)
      · exact Or.inr (Multiset.eq_of_mem_replicate hm)
    refine ⟨blocks.map (fun c => (c.count r, c.count s)), ?_, ?_, ?_⟩
    · have hh := congrArg (Multiset.count r) hb
      have hc : blocks.sum.count r = (blocks.map (fun c => c.count r)).sum := by
        simpa using (Multiset.count_sum (m := blocks) (f := id) (a := r))
      simpa [hc, twoSize, Multiset.count_replicate, hrs, hrs.symm, Multiset.map_map, Function.comp_def] using hh
    · have hh := congrArg (Multiset.count s) hb
      have hc : blocks.sum.count s = (blocks.map (fun c => c.count s)).sum := by
        simpa using (Multiset.count_sum (m := blocks) (f := id) (a := s))
      simpa [hc, twoSize, Multiset.count_replicate, hrs, hrs.symm, Multiset.map_map, Function.comp_def] using hh
    · rw [Multiset.map_map, ← hy]
      apply Multiset.map_congr rfl
      intro c hc
      exact (two_size_block_sum hrs c (hgood c hc)).symm
  · rintro ⟨c, ha, hb, hy⟩
    refine ⟨c.map (fun z => twoSize r s z.1 z.2), ?_, ?_⟩
    · rw [two_size_blocks_sum, ha, hb]
    · simpa [Multiset.map_map, Function.comp_def, twoSize, mul_comm] using hy


theorem merges_pair_iff (r : ℕ) (v y : Multiset ℕ) : Merges ((r + r) ::ₘ v) y ↔ ∃ blocks : Multiset (Multiset ℕ), blocks.sum = r ::ₘ r ::ₘ v ∧ blocks.map Multiset.sum = y ∧ ∃ c ∈ blocks, 2 ≤ c.count r := by
  classical
  constructor
  · rintro ⟨blocks, hb, hy⟩
    have hr : r + r ∈ blocks.join := by change r + r ∈ blocks.sum; rw [hb]; simp
    obtain ⟨c, hc, hrc⟩ := Multiset.mem_join.mp hr
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hc
    obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hrc
    have hsum : w + rest.sum = v := by simpa using hb
    refine ⟨(r ::ₘ r ::ₘ w) ::ₘ rest, ?_, ?_, r ::ₘ r ::ₘ w, by simp, ?_⟩
    · simpa [hsum] using congrArg (fun z => r ::ₘ r ::ₘ z) hsum
    · simpa [add_assoc] using hy
    · simp
  · rintro ⟨blocks, hb, hy, c, hc, hcount⟩
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hc
    have hr : r ∈ c := Multiset.count_pos.mp (by omega)
    obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hr
    have hr : r ∈ w := Multiset.count_pos.mp (by simp only [Multiset.count_cons_self] at hcount; omega)
    obtain ⟨z, rfl⟩ := Multiset.exists_cons_of_mem hr
    have hsum : z + rest.sum = v := by simpa using hb
    refine ⟨((r + r) ::ₘ z) ::ₘ rest, ?_, ?_⟩
    · simpa [hsum] using congrArg (fun z => (r + r) ::ₘ z) hsum
    · simpa [add_assoc] using hy

def twoSizePartition (r s a b : ℕ) (hr : 0 < r) (hs : 0 < s)
    (t : Fin (min a b + 1)) : IntegerPartitions (a * r + b * s) := by
  refine ⟨Multiset.replicate (a - t.val) r + Multiset.replicate (b - t.val) s +
    Multiset.replicate t.val (r + s), ?_, ?_⟩
  · have ha : t.val ≤ a := (Nat.le_of_lt_succ t.isLt).trans (min_le_left a b)
    have hb : t.val ≤ b := (Nat.le_of_lt_succ t.isLt).trans (min_le_right a b)
    simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]
    nlinarith [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
  · intro v hv
    rcases Multiset.mem_add.mp hv with hv | hv
    · rcases Multiset.mem_add.mp hv with hv | hv
      · exact Multiset.eq_of_mem_replicate hv ▸ hr
      · exact Multiset.eq_of_mem_replicate hv ▸ hs
    · have he := Multiset.eq_of_mem_replicate hv
      omega

theorem partition_two_size_cancellation_one_one (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : (∑ t : Fin 2, partitionMu (1 * r + 1 * s) (twoSizePartition r s 1 1 hr hs t)) = 0 := by
  have h0 : partitionMu (1 * r + 1 * s) (twoSizePartition r s 1 1 hr hs 0) = -1 := by
    apply follows_card_two (moebius_follows _)
      (partition_power_mem Nat.prime_two (twoSizePartition r s 1 1 hr hs 0))
    simp [twoSizePartition]
  have hn : 2 ^ (1 * r + 1 * s) ≠ 1 := by
    have hk : 0 < 1 * r + 1 * s := by omega
    have hh : 2 ≤ 2 ^ (1 * r + 1 * s) := Nat.le_pow hk
    omega
  have h1 : partitionMu (1 * r + 1 * s) (twoSizePartition r s 1 1 hr hs 1) = 1 := by
    have hh := (moebius_follows (2 ^ (1 * r + 1 * s))).1
    change moebius (2 ^ (1 * r + 1 * s)) ((twoSizePartition r s 1 1 hr hs 1).val.map (fun b => 2 ^ b)) = 1
    change moebius (2 ^ (1 * r + 1 * s)) (top (2 ^ (1 * r + 1 * s))) = 1 at hh
    rw [top, if_neg hn] at hh
    simpa [twoSizePartition] using hh
  rw [Fin.sum_univ_two, h0, h1]
  norm_num

end OMA.S_oeis_a369713
#print axioms OMA.S_oeis_a369713.two_size_multiset_representation_rigid
#print axioms OMA.S_oeis_a369713.merges_two_size_iff
#print axioms OMA.S_oeis_a369713.merges_pair_iff
#print axioms OMA.S_oeis_a369713.partition_two_size_cancellation_one_one

namespace OMA.S_oeis_a369713

/-- A linear encoding with radices supplied by the bounding vector. -/
def radixCode (α β : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => β p + (α p + 1) * radixCode α β ps

lemma radixCode_add (α β γ : ℕ → ℕ) (ps : List ℕ) :
    radixCode α (fun p => β p + γ p) ps = radixCode α β ps + radixCode α γ ps := by
  induction ps with
  | nil => simp [radixCode]
  | cons p ps ih => simp only [radixCode, ih]; ring

lemma radixCode_zero (α : ℕ → ℕ) (ps : List ℕ) : radixCode α (fun _ => 0) ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [radixCode, ih]

lemma radixCode_self (α : ℕ → ℕ) (ps : List ℕ) :
    radixCode α α ps + 1 = (ps.map (fun p => α p + 1)).prod := by
  induction ps with
  | nil => simp [radixCode]
  | cons p ps ih => simp only [radixCode, List.map_cons, List.prod_cons]; nlinarith

lemma radixCode_injective (α β γ : ℕ → ℕ) (ps : List ℕ)
    (hβ : ∀ p ∈ ps, β p ≤ α p) (hγ : ∀ p ∈ ps, γ p ≤ α p)
    (he : radixCode α β ps = radixCode α γ ps) : ∀ p ∈ ps, β p = γ p := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    have hb := hβ q (by simp)
    have hg := hγ q (by simp)
    have hh : β q = γ q := by
      have hm := congrArg (fun t => t % (α q + 1)) he
      simpa [radixCode, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hg)] using hm
    have ht : radixCode α β ps = radixCode α γ ps := by
      simp only [radixCode, hh, Nat.add_left_cancel_iff] at he
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) he
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hh
    · exact ih (fun p hp => hβ p (by simp [hp])) (fun p hp => hγ p (by simp [hp])) ht p hp

noncomputable def divisorCode (n d : ℕ) : ℕ :=
  radixCode n.factorization d.factorization n.primeFactors.toList

lemma divisorCode_one (n : ℕ) : divisorCode n 1 = 0 := by
  have h : (fun p => (1 : ℕ).factorization p) = (fun _ => 0) := by funext p; simp
  change radixCode n.factorization (fun p => (1 : ℕ).factorization p) n.primeFactors.toList = 0
  rw [h]
  exact radixCode_zero _ _

lemma divisorCode_mul (n : ℕ) {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    divisorCode n (u * v) = divisorCode n u + divisorCode n v := by
  simp only [divisorCode, Nat.factorization_mul hu hv]
  exact radixCode_add _ _ _ _

lemma divisorCode_self {n : ℕ} (hn : n ≠ 0) :
    divisorCode n n = n.divisors.card - 1 := by
  have h := radixCode_self n.factorization n.primeFactors.toList
  have hp : (n.primeFactors.toList.map (fun p => n.factorization p + 1)).prod =
      n.primeFactors.prod (fun p => n.factorization p + 1) := by simp
  rw [hp, ← Nat.card_divisors hn] at h
  unfold divisorCode
  omega

lemma divisorCode_injOn {n : ℕ} (hn : n ≠ 0) :
    Set.InjOn (divisorCode n) {d | d ∣ n} := by
  intro u hu v hv he
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero hn hu
  have hv0 : v ≠ 0 := ne_zero_of_dvd_ne_zero hn hv
  have hub := (Nat.factorization_le_iff_dvd hu0 hn).mpr hu
  have hvb := (Nat.factorization_le_iff_dvd hv0 hn).mpr hv
  apply Nat.factorization_inj hu0 hv0
  ext p
  by_cases hp : p ∈ n.primeFactors
  · exact radixCode_injective n.factorization u.factorization v.factorization
      n.primeFactors.toList (fun p _ => hub p) (fun p _ => hvb p) he p
        (Finset.mem_toList.mpr hp)
  · have hz : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    have hb := hub p
    have hc := hvb p
    omega

#print axioms divisorCode_injOn
#print axioms divisorCode_self
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

/-- A multiplicative map which separates all divisors of the source. -/
structure DivisorEmbedding (n m : ℕ) where
  toFun : ℕ → ℕ
  map_one : toFun 1 = 1
  map_mul : ∀ u v, u ≠ 0 → v ≠ 0 → toFun (u * v) = toFun u * toFun v
  pos : ∀ u, u ≠ 0 → 0 < toFun u
  inj : Set.InjOn toFun {d | d ∣ n}
  map_total : toFun n = m

private lemma map_eq_of_injOn {f : ℕ → ℕ} {n : ℕ}
    (hf : Set.InjOn f {d | d ∣ n}) {x y : Multiset ℕ}
    (hx : ∀ d ∈ x, d ∣ n) (hy : ∀ d ∈ y, d ∣ n)
    (he : x.map f = y.map f) : x = y := by
  induction x using Multiset.induction_on generalizing y with
  | empty =>
    have hy0 : y = 0 := by simpa using he
    exact hy0.symm
  | cons a x ih =>
    have ha : f a ∈ y.map f := by rw [← he]; simp
    obtain ⟨b, hb, hab⟩ := Multiset.mem_map.mp ha
    have hba : b = a := hf (hy b hb) (hx a (by simp)) hab
    subst b
    obtain ⟨z, rfl⟩ := Multiset.exists_cons_of_mem hb
    have hrest : x.map f = z.map f := by simpa using he
    rw [ih (fun d hd => hx d (by simp [hd])) (fun d hd => hy d (by simp [hd])) hrest]

private lemma factor_dvd {n : ℕ} {x : Multiset ℕ} (hx : x ∈ factorizations n)
    {d : ℕ} (hd : d ∈ x) : d ∣ n := by
  simpa [factorization_prod hx] using Multiset.dvd_prod hd

lemma DivisorEmbedding.map_prod {n m : ℕ} (e : DivisorEmbedding n m)
    (x : Multiset ℕ) (hx : ∀ d ∈ x, d ≠ 0) :
    e.toFun x.prod = (x.map e.toFun).prod := by
  induction x using Multiset.induction_on with
  | empty => simpa using e.map_one
  | cons d x ih =>
    have hd := hx d (by simp)
    have hxs : ∀ t ∈ x, t ≠ 0 := fun t ht => hx t (by simp [ht])
    have hp : x.prod ≠ 0 := (Multiset.prod_pos (fun t ht => Nat.pos_of_ne_zero (hxs t ht))).ne'
    simpa only [Multiset.prod_cons, Multiset.map_cons, e.map_mul d x.prod hd hp, ih hxs]

lemma DivisorEmbedding.map_mem {n m : ℕ} (e : DivisorEmbedding n m)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) : x.map e.toFun ∈ factorizations m := by
  apply mem_factorizations_iff.mpr
  constructor
  · rw [← e.map_prod x (fun d hd => by have := factorization_factors hx d hd; omega),
      factorization_prod hx, e.map_total]
  · intro t ht
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp ht
    have hd2 := factorization_factors hx d hd
    have hp := e.pos d (by omega)
    have hne : e.toFun d ≠ 1 := by
      intro he
      have heq := e.inj (factor_dvd hx hd) (one_dvd n) (he.trans e.map_one.symm)
      omega
    omega

lemma DivisorEmbedding.map_inj {n m : ℕ} (e : DivisorEmbedding n m)
    {x y : Multiset ℕ} (hx : x ∈ factorizations n) (hy : y ∈ factorizations n)
    (he : x.map e.toFun = y.map e.toFun) : x = y :=
  map_eq_of_injOn e.inj (fun _ hd => factor_dvd hx hd) (fun _ hd => factor_dvd hy hd) he

lemma DivisorEmbedding.map_refines {n m : ℕ} (e : DivisorEmbedding n m)
    {x y : Multiset ℕ} (hx : x ∈ factorizations n) (hxy : Refines x y) :
    Refines (x.map e.toFun) (y.map e.toFun) := by
  obtain ⟨b, hb, rfl⟩ := hxy
  refine ⟨b.map (Multiset.map e.toFun), ?_, ?_⟩
  · rw [← hb]
    exact (Multiset.map_join e.toFun b).symm
  · simp only [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c hc
    exact (e.map_prod c (fun d hd => by
      have hm : d ∈ x := by rw [← hb]; exact Multiset.mem_join.mpr ⟨c, hc, hd⟩
      have := factorization_factors hx d hm
      omega)).symm

/-- All coarsenings of an image factorization are again in the image. -/
lemma DivisorEmbedding.upper_lift {n m : ℕ} (e : DivisorEmbedding n m)
    {x y : Multiset ℕ} (hx : x ∈ factorizations n) (hy : y ∈ factorizations m)
    (hxy : Refines (x.map e.toFun) y) :
    ∃ z ∈ factorizations n, Refines x z ∧ z.map e.toFun = y := by
  obtain ⟨b, hb, he⟩ := hxy
  obtain ⟨c, hc, hm⟩ := grouping_lift e.toFun b x hb.symm
  have hcgood : ∀ v ∈ c, ∀ d ∈ v, 2 ≤ d := by
    intro v hv d hd
    apply factorization_factors hx d
    rw [← hc]
    exact Multiset.mem_join.mpr ⟨v, hv, hd⟩
  have hmap : (c.map Multiset.prod).map e.toFun = y := by
    rw [← he, ← hm]
    simp only [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro v hv
    exact e.map_prod v (fun d hd => by have := hcgood v hv d hd; omega)
  have hz : c.map Multiset.prod ∈ factorizations n := by
    apply mem_factorizations_iff.mpr
    constructor
    · rw [← prod_sum, hc, factorization_prod hx]
    · intro t ht
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp ht
      have hp := good_prod_pos (hcgood v hv)
      have hne : v.prod ≠ 1 := by
        intro hh
        have hf : e.toFun v.prod ∈ y := by rw [← hmap]; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hv)
        have := factorization_factors hy _ hf
        rw [hh, e.map_one] at this
        omega
      omega
  exact ⟨c.map Multiset.prod, hz, ⟨c, hc, rfl⟩, hmap⟩

lemma DivisorEmbedding.refines_iff {n m : ℕ} (e : DivisorEmbedding n m)
    {x y : Multiset ℕ} (hx : x ∈ factorizations n) (hy : y ∈ factorizations n) :
    Refines (x.map e.toFun) (y.map e.toFun) ↔ Refines x y := by
  constructor
  · intro h
    obtain ⟨z, hz, hxz, he⟩ := e.upper_lift hx (e.map_mem hy) h
    exact e.map_inj hz hy he ▸ hxz
  · exact e.map_refines hx

lemma DivisorEmbedding.map_top {n m : ℕ} (e : DivisorEmbedding n m) :
    (top n).map e.toFun = top m := by
  by_cases hn : n = 1
  · have hm : m = 1 := e.map_total.symm.trans ((congrArg e.toFun hn).trans e.map_one)
    simp [top, hn, hm]
  · have hm : m ≠ 1 := by
      intro hm
      exact hn (e.inj (dvd_refl n) (one_dvd n) (e.map_total.trans (hm.trans e.map_one.symm)))
    simp [top, hn, hm, e.map_total]

lemma DivisorEmbedding.strict_upper_image {n m : ℕ} (e : DivisorEmbedding n m)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    (factorizations m).filter (fun y => x.map e.toFun ≠ y ∧ Refines (x.map e.toFun) y) =
      ((factorizations n).filter (fun y => x ≠ y ∧ Refines x y)).image (Multiset.map e.toFun) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hy, hne, hxy⟩ := Finset.mem_filter.mp hy
    obtain ⟨z, hz, hxz, hzy⟩ := e.upper_lift hx hy hxy
    apply Finset.mem_image.mpr
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, (fun he => hne (he ▸ hzy)), hxz⟩, hzy⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hz, hne, hxz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨e.map_mem hz, (fun he => hne (e.map_inj hx hz he)), e.map_refines hx hxz⟩

lemma DivisorEmbedding.moebius_follows {n m : ℕ} (e : DivisorEmbedding n m) (hn : 0 < n) :
    FollowsMoebius n (fun x => moebius m (x.map e.toFun)) := by
  constructor
  · change moebius m ((top n).map e.toFun) = 1
    rw [e.map_top]
    exact (OMA.S_oeis_a369713.moebius_follows m).1
  · intro x hx hne
    change x ≠ top n at hne
    have hnet : x.map e.toFun ≠ top m := by
      intro he
      exact hne (e.map_inj hx (top_mem hn) (he.trans e.map_top.symm))
    dsimp only
    rw [(OMA.S_oeis_a369713.moebius_follows m).2 _ (e.map_mem hx) hnet, e.strict_upper_image hx]
    congr 1
    apply Finset.sum_image
    intro u hu v hv he
    exact e.map_inj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 he

lemma DivisorEmbedding.moebius_eq {n m : ℕ} (e : DivisorEmbedding n m) (hn : 0 < n)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    moebius n x = moebius m (x.map e.toFun) :=
  moebius_unique (OMA.S_oeis_a369713.moebius_follows n) (e.moebius_follows hn) x hx

theorem DivisorEmbedding.mass_le {n m : ℕ} (e : DivisorEmbedding n m) (hn : 0 < n) : a n ≤ a m := by
  unfold a
  calc
    _ = ∑ x ∈ factorizations n, (moebius m (x.map e.toFun)).natAbs := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [e.moebius_eq hn hx]
    _ = ∑ y ∈ (factorizations n).image (Multiset.map e.toFun), (moebius m y).natAbs := by
      symm
      apply Finset.sum_image
      intro u hu v hv he
      exact e.map_inj hu hv he
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact e.map_mem hx)

noncomputable def binaryDivisorEmbedding {n : ℕ} (hn : 0 < n) :
    DivisorEmbedding n (2 ^ (n.divisors.card - 1)) where
  toFun d := 2 ^ divisorCode n d
  map_one := by rw [divisorCode_one, pow_zero]
  map_mul u v hu hv := by rw [divisorCode_mul n hu hv, pow_add]
  pos d _ := pow_pos (by omega) _
  inj := by
    intro u hu v hv he
    exact divisorCode_injOn hn.ne' hu hv ((Nat.pow_right_injective (by omega : 2 ≤ 2)) he)
  map_total := by rw [divisorCode_self hn.ne']

noncomputable instance factorizationsFintype (n : ℕ) : Fintype (Factorization n) := by
  classical
  unfold Factorization
  infer_instance

noncomputable instance integerPartitionsFintype (k : ℕ) : Fintype (IntegerPartitions k) :=
  Fintype.ofEquiv (Factorization (2 ^ k)) (primePowerOrderIso Nat.prime_two k).symm.toEquiv

noncomputable def partitionMass (k : ℕ) : ℕ := ∑ s : IntegerPartitions k, (partitionMu k s).natAbs

lemma partitionMass_eq (k : ℕ) : partitionMass k = a (2 ^ k) := by
  unfold partitionMass a partitionMu
  calc
    _ = ∑ x : Factorization (2 ^ k), (moebius (2 ^ k) x.val).natAbs :=
      Fintype.sum_equiv (primePowerOrderIso Nat.prime_two k).toEquiv _ _ (fun _ => rfl)
    _ = _ := by
      exact Finset.sum_coe_sort (factorizations (2 ^ k)) (fun x => (moebius (2 ^ k) x).natAbs)

/-- The unconditional reduction to scalar integer partitions. -/
theorem a_le_partitionMass (n : ℕ) (hn : 0 < n) : a n ≤ partitionMass (n.divisors.card - 1) := by
  rw [partitionMass_eq]
  exact (binaryDivisorEmbedding hn).mass_le hn

#print axioms DivisorEmbedding.mass_le
#print axioms partitionMass_eq
#print axioms a_le_partitionMass
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

lemma merges_refl (x : Multiset ℕ) : Merges x x := by
  refine ⟨x.map (fun a => ({a} : Multiset ℕ)), ?_, ?_⟩ <;> simp [Multiset.map_map]

lemma merges_trans {x y z : Multiset ℕ} (hxy : Merges x y) (hyz : Merges y z) :
    Merges x z := by
  exact (power_refines_iff Nat.prime_two x z).mp
    (refines_trans ((power_refines_iff Nat.prime_two x y).mpr hxy)
      ((power_refines_iff Nat.prime_two y z).mpr hyz))

lemma merges_pair_step (r : ℕ) (v : Multiset ℕ) :
    Merges (r ::ₘ r ::ₘ v) ((r + r) ::ₘ v) := by
  refine ⟨({r, r} : Multiset ℕ) ::ₘ v.map (fun a => ({a} : Multiset ℕ)), ?_, ?_⟩ <;>
    simp [Multiset.map_map]

/-- In a two-size grouping, absence of a pair of the smaller size makes the representation unique. -/
theorem two_size_blocks_rigid {r s : ℕ} (hr : 0 < r) (hrs : r < s)
    {x y : Multiset (Multiset ℕ)}
    (hx : ∀ c ∈ x, ∀ t ∈ c, t = r ∨ t = s)
    (hy : ∀ c ∈ y, ∀ t ∈ c, t = r ∨ t = s)
    (hc : ∀ c ∈ x, c.count r ≤ 1)
    (hsum : x.sum = y.sum) (hmap : x.map Multiset.sum = y.map Multiset.sum) :
    x.map (fun c => (c.count r, c.count s)) =
      y.map (fun c => (c.count r, c.count s)) := by
  apply two_size_multiset_representation_rigid hr hrs
  · intro z hz
    obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.mp hz
    exact hc c hc'
  · simp only [Multiset.map_map, Function.comp_def]
    calc
      _ = x.map Multiset.sum := Multiset.map_congr rfl (fun c h =>
        (two_size_block_sum (Nat.ne_of_lt hrs) c (hx c h)).symm)
      _ = y.map Multiset.sum := hmap
      _ = _ := Multiset.map_congr rfl (fun c h =>
        two_size_block_sum (Nat.ne_of_lt hrs) c (hy c h))
  · have h := congrArg (Multiset.count r) hsum
    have hxcount : x.sum.count r = (x.map (fun c => c.count r)).sum := by
      simpa using (Multiset.count_sum (m := x) (f := id) (a := r))
    have hycount : y.sum.count r = (y.map (fun c => c.count r)).sum := by
      simpa using (Multiset.count_sum (m := y) (f := id) (a := r))
    simpa only [hxcount, hycount, Multiset.map_map, Function.comp_def] using h

private lemma block_two_size_members {r s a b : ℕ} {blocks : Multiset (Multiset ℕ)}
    (h : blocks.sum = twoSize r s a b) : ∀ c ∈ blocks, ∀ t ∈ c, t = r ∨ t = s := by
  intro c hc t ht
  have hmem : t ∈ blocks.sum := Multiset.mem_join.mpr ⟨c, hc, ht⟩
  rw [h, twoSize] at hmem
  rcases Multiset.mem_add.mp hmem with hmem | hmem
  · exact Or.inl (Multiset.eq_of_mem_replicate hmem)
  · exact Or.inr (Multiset.eq_of_mem_replicate hmem)

/-- A pair of the smaller size, once possible, occurs in every representation. -/
theorem two_size_pair_unavoidable {r s a b : ℕ} (hr : 0 < r) (hrs : r < s)
    {x y : Multiset (Multiset ℕ)} (hx : x.sum = twoSize r s a b)
    (hy : y.sum = twoSize r s a b)
    (hmap : x.map Multiset.sum = y.map Multiset.sum)
    (hpair : ∃ c ∈ y, 2 ≤ c.count r) : ∃ c ∈ x, 2 ≤ c.count r := by
  by_contra h
  have hc : ∀ c ∈ x, c.count r ≤ 1 := by
    intro c hc
    by_contra hh
    exact h ⟨c, hc, by omega⟩
  have he := two_size_blocks_rigid hr hrs (block_two_size_members hx)
    (block_two_size_members hy) hc (hx.trans hy.symm) hmap
  obtain ⟨c, hc', hcr⟩ := hpair
  have hz : (c.count r, c.count s) ∈ x.map (fun c => (c.count r, c.count s)) := by
    rw [he]
    exact Multiset.mem_map_of_mem _ hc'
  obtain ⟨d, hd, heq⟩ := Multiset.mem_map.mp hz
  have hh := congrArg Prod.fst heq
  have := hc d hd
  omega

private lemma collapse_large_pair {r s : ℕ} (hrs : r < s) {v y : Multiset ℕ}
    {blocks : Multiset (Multiset ℕ)} (hb : blocks.sum = s ::ₘ s ::ₘ v)
    (hy : blocks.map Multiset.sum = y)
    (hsmall : ∃ c ∈ blocks, 2 ≤ c.count r)
    (hlarge : ∃ c ∈ blocks, 2 ≤ c.count s) :
    ∃ blocks' : Multiset (Multiset ℕ), blocks'.sum = (s + s) ::ₘ v ∧
      blocks'.map Multiset.sum = y ∧ ∃ c ∈ blocks', 2 ≤ c.count r := by
  obtain ⟨c, hc, hcs⟩ := hlarge
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hc
  have hs : s ∈ c := Multiset.count_pos.mp (by omega)
  obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hs
  have hs : s ∈ w := Multiset.count_pos.mp (by
    simp only [Multiset.count_cons_self] at hcs
    omega)
  obtain ⟨z, rfl⟩ := Multiset.exists_cons_of_mem hs
  have hv : z + rest.sum = v := by simpa using hb
  refine ⟨((s + s) ::ₘ z) ::ₘ rest, ?_, ?_, ?_⟩
  · simpa [hv] using congrArg (fun z => (s + s) ::ₘ z) hv
  · simpa [add_assoc] using hy
  · obtain ⟨d, hd, hdr⟩ := hsmall
    rcases Multiset.mem_cons.mp hd with rfl | hd
    · refine ⟨(s + s) ::ₘ z, by simp, ?_⟩
      have hsr : s ≠ r := by omega
      have hssr : s + s ≠ r := by omega
      simpa [Multiset.count_cons, hsr, hssr, hsr.symm, hssr.symm] using hdr
    · exact ⟨d, by simp [hd], hdr⟩

/-- The simultaneous monochromatic-merge intersection, with multiplicities at least two. -/
theorem merges_two_size_pair_intersection (r s a b : ℕ) (hr : 0 < r) (hrs : r < s)
    (y : Multiset ℕ) :
    (Merges ((r + r) ::ₘ twoSize r s a (b + 2)) y ∧
      Merges ((s + s) ::ₘ twoSize r s (a + 2) b) y) ↔
    Merges ((r + r) ::ₘ (s + s) ::ₘ twoSize r s a b) y := by
  have hA : r ::ₘ r ::ₘ twoSize r s a (b + 2) = twoSize r s (a + 2) (b + 2) := by
    simp [twoSize, Multiset.replicate_add, Multiset.cons_add, add_assoc, Multiset.cons_swap]
  have hB : s ::ₘ s ::ₘ twoSize r s (a + 2) b = twoSize r s (a + 2) (b + 2) := by
    simp [twoSize, Multiset.replicate_add, Multiset.add_cons, add_assoc, Multiset.cons_swap]
  have hV : twoSize r s (a + 2) b = r ::ₘ r ::ₘ twoSize r s a b := by
    simp [twoSize, Multiset.replicate_add, Multiset.cons_add, add_assoc, Multiset.cons_swap]
  constructor
  · rintro ⟨hAy, hBy⟩
    obtain ⟨A, hAs, hAm, hAr⟩ := (merges_pair_iff r _ y).mp hAy
    obtain ⟨B, hBs, hBm, hBsPair⟩ := (merges_pair_iff s _ y).mp hBy
    have hBr := two_size_pair_unavoidable hr hrs (hBs.trans hB) (hAs.trans hA)
      (hBm.trans hAm.symm) hAr
    obtain ⟨C, hCs, hCm, hCr⟩ := collapse_large_pair hrs hBs hBm hBr hBsPair
    apply (merges_pair_iff r ((s + s) ::ₘ twoSize r s a b) y).mpr
    refine ⟨C, ?_, hCm, hCr⟩
    rw [hCs, hV]
    simp [Multiset.cons_swap]
  · intro h
    constructor
    · apply merges_trans ?_ h
      have hv : (r + r) ::ₘ twoSize r s a (b + 2) =
          s ::ₘ s ::ₘ ((r + r) ::ₘ twoSize r s a b) := by
        simp [twoSize, Multiset.replicate_add, Multiset.add_cons, Multiset.cons_add, Multiset.cons_swap]
      rw [hv]
      convert merges_pair_step s ((r + r) ::ₘ twoSize r s a b) using 1 <;> simp [Multiset.cons_swap]
    · apply merges_trans ?_ h
      rw [hV]
      have he : (s + s) ::ₘ r ::ₘ r ::ₘ twoSize r s a b =
          r ::ₘ r ::ₘ ((s + s) ::ₘ twoSize r s a b) := by simp [Multiset.cons_swap]
      rw [he]
      exact merges_pair_step r ((s + s) ::ₘ twoSize r s a b)

#print axioms two_size_pair_unavoidable
#print axioms merges_two_size_pair_intersection
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

private lemma unit_pairs_decompose (c : Multiset (ℕ × ℕ))
    (hc : ∀ z ∈ c, z = (1, 0) ∨ z = (0, 1) ∨ z = (1, 1)) :
    c = Multiset.replicate (c.count (1, 0)) (1, 0) +
      Multiset.replicate (c.count (0, 1)) (0, 1) +
      Multiset.replicate (c.count (1, 1)) (1, 1) := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons z c ih =>
    have hi := ih (fun z hz => hc z (by simp [hz]))
    rcases hc z (by simp) with rfl | rfl | rfl
    · simpa [Multiset.count_cons, Multiset.replicate_succ, Multiset.cons_add,
        Multiset.add_cons, Multiset.cons_swap] using congrArg (Multiset.cons (1, 0)) hi
    · simpa [Multiset.count_cons, Multiset.replicate_succ, Multiset.cons_add,
        Multiset.add_cons, Multiset.cons_swap] using congrArg (Multiset.cons (0, 1)) hi
    · simpa [Multiset.count_cons, Multiset.replicate_succ, Multiset.cons_add,
        Multiset.add_cons, Multiset.cons_swap] using congrArg (Multiset.cons (1, 1)) hi

/-- Groupings with no repeated color have exactly the claimed survivor shapes. -/
theorem unit_birepresentation_classify {r s a b : ℕ} {c : Multiset (ℕ × ℕ)}
    (ha : (c.map Prod.fst).sum = a) (hb : (c.map Prod.snd).sum = b)
    (hc : ∀ z ∈ c, z.1 ≤ 1 ∧ z.2 ≤ 1 ∧ 0 < r * z.1 + s * z.2) :
    ∃ t : ℕ, t ≤ min a b ∧
      c.map (fun z => r * z.1 + s * z.2) =
        Multiset.replicate (a - t) r + Multiset.replicate (b - t) s +
          Multiset.replicate t (r + s) := by
  have hs : ∀ z ∈ c, z = (1, 0) ∨ z = (0, 1) ∨ z = (1, 1) := by
    intro z hz
    have h := hc z hz
    rcases z with ⟨u, v⟩
    dsimp at h
    have hu : u = 0 ∨ u = 1 := by omega
    have hv : v = 0 ∨ v = 1 := by omega
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  have he := unit_pairs_decompose c hs
  have ha' : c.count (1, 0) + c.count (1, 1) = a := by
    conv at ha => lhs; rw [he]
    simpa using ha
  have hb' : c.count (0, 1) + c.count (1, 1) = b := by
    conv at hb => lhs; rw [he]
    simpa using hb
  refine ⟨c.count (1, 1), by omega, ?_⟩
  have h1 : a - c.count (1, 1) = c.count (1, 0) := by omega
  have h2 : b - c.count (1, 1) = c.count (0, 1) := by omega
  rw [h1, h2]
  conv => lhs; rw [he]
  simp

#print axioms unit_birepresentation_classify
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

noncomputable def partitionUpper (k : ℕ) (x : Multiset ℕ) : Finset (IntegerPartitions k) :=
  Finset.univ.filter (fun y => Merges x y.val)

lemma partitionUpper_sum_eq (k : ℕ) (x : Multiset ℕ) :
    (∑ y ∈ partitionUpper k x, partitionMu k y) =
      ∑ y ∈ upper (2 ^ k) (x.map (fun b => 2 ^ b)), moebius (2 ^ k) y := by
  apply Finset.sum_bij (fun y _ => (primePowerOrderIso Nat.prime_two k y).val)
  · intro y hy
    apply Finset.mem_filter.mpr
    refine ⟨(primePowerOrderIso Nat.prime_two k y).property, ?_⟩
    exact (power_refines_iff Nat.prime_two x y.val).mpr (Finset.mem_filter.mp hy).2
  · intro y hy z hz he
    apply (primePowerOrderIso Nat.prime_two k).injective
    exact Subtype.ext he
  · intro y hy
    let z := (primePowerOrderIso Nat.prime_two k).symm ⟨y, (Finset.mem_filter.mp hy).1⟩
    refine ⟨z, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply (power_refines_iff Nat.prime_two x z.val).mp
      have he : (primePowerOrderIso Nat.prime_two k z).val = y := by
        exact congrArg Subtype.val ((primePowerOrderIso Nat.prime_two k).apply_symm_apply _)
      change Refines (x.map (fun b => 2 ^ b)) (primePowerOrderIso Nat.prime_two k z).val
      rw [he]
      exact (Finset.mem_filter.mp hy).2
    · exact congrArg Subtype.val ((primePowerOrderIso Nat.prime_two k).apply_symm_apply _)
  · intro y hy
    rfl

theorem partitionUpper_sum_zero {k : ℕ} (x : IntegerPartitions k) (hx : 2 ≤ x.val.card) :
    (∑ y ∈ partitionUpper k x.val, partitionMu k y) = 0 := by
  rw [partitionUpper_sum_eq]
  apply upper_sum_zero (moebius_follows _)
    (partition_power_mem Nat.prime_two x)
  intro he
  have hcard := congrArg Multiset.card he
  have htop : (top (2 ^ k)).card ≤ 1 := by
    unfold top
    split_ifs <;> simp
  rw [← hcard, Multiset.card_map] at htop
  omega

lemma partitionUpper_subset {k : ℕ} {x z : Multiset ℕ} (hxz : Merges x z) :
    partitionUpper k z ⊆ partitionUpper k x := by
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, merges_trans hxz (Finset.mem_filter.mp hy).2⟩

lemma partitionUpper_inclusion_exclusion {k : ℕ} {x A B C : Multiset ℕ}
    (hxA : Merges x A) (hxB : Merges x B)
    (hinter : ∀ y : IntegerPartitions k, (Merges A y.val ∧ Merges B y.val) ↔ Merges C y.val)
    (hx : (∑ y ∈ partitionUpper k x, partitionMu k y) = 0)
    (hA : (∑ y ∈ partitionUpper k A, partitionMu k y) = 0)
    (hB : (∑ y ∈ partitionUpper k B, partitionMu k y) = 0)
    (hC : (∑ y ∈ partitionUpper k C, partitionMu k y) = 0) :
    (∑ y ∈ partitionUpper k x \ (partitionUpper k A ∪ partitionUpper k B),
      partitionMu k y) = 0 := by
  have he : partitionUpper k A ∩ partitionUpper k B = partitionUpper k C := by
    ext y
    simp only [partitionUpper, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hinter y
  have hu := Finset.sum_union_inter (s₁ := partitionUpper k A) (s₂ := partitionUpper k B) (f := partitionMu k)
  rw [he, hA, hB, hC] at hu
  have hsub : partitionUpper k A ∪ partitionUpper k B ⊆ partitionUpper k x :=
    Finset.union_subset (partitionUpper_subset hxA) (partitionUpper_subset hxB)
  have hd := Finset.sum_sdiff hsub (f := partitionMu k)
  rw [hx] at hd
  omega

#print axioms partitionUpper_sum_zero
#print axioms partitionUpper_inclusion_exclusion
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

def HasMonoPair (r : ℕ) (x y : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.sum = x ∧ blocks.map Multiset.sum = y ∧
    ∃ c ∈ blocks, 2 ≤ c.count r

lemma hasMonoPair_iff (r : ℕ) (v y : Multiset ℕ) :
    HasMonoPair r (r ::ₘ r ::ₘ v) y ↔ Merges ((r + r) ::ₘ v) y :=
  (merges_pair_iff r v y).symm

lemma hasMonoPair_count {r : ℕ} {x y : Multiset ℕ} (h : HasMonoPair r x y) : 2 ≤ x.count r := by
  obtain ⟨blocks, hb, hy, c, hc, hcr⟩ := h
  have hle : c ≤ blocks.sum := Multiset.le_sum_of_mem hc
  rw [hb] at hle
  exact hcr.trans (Multiset.count_le_of_le _ hle)

lemma twoSize_count_left {r s : ℕ} (hrs : r ≠ s) (a b : ℕ) :
    (twoSize r s a b).count r = a := by simp [twoSize, Multiset.count_replicate, hrs, hrs.symm]

lemma twoSize_count_right {r s : ℕ} (hrs : r ≠ s) (a b : ℕ) :
    (twoSize r s a b).count s = b := by simp [twoSize, Multiset.count_replicate, hrs, hrs.symm]

/-- Exact classification with all alternative representations excluded. -/
theorem two_size_survivor_iff (r s a b : ℕ) (hr : 0 < r) (hrs : r < s)
    (y : Multiset ℕ) (hy : ∀ z ∈ y, 0 < z) :
    (Merges (twoSize r s a b) y ∧ ¬ HasMonoPair r (twoSize r s a b) y ∧
      ¬ HasMonoPair s (twoSize r s a b) y) ↔
    ∃ t : Fin (min a b + 1), (twoSizePartition r s a b hr (by omega) t).val = y := by
  have hne : r ≠ s := Nat.ne_of_lt hrs
  constructor
  · rintro ⟨⟨blocks, hb, hm⟩, hnr, hns⟩
    have hc : ∀ c ∈ blocks, c.count r ≤ 1 ∧ c.count s ≤ 1 := by
      intro c hc
      constructor
      · by_contra h
        exact hnr ⟨blocks, hb, hm, c, hc, by omega⟩
      · by_contra h
        exact hns ⟨blocks, hb, hm, c, hc, by omega⟩
    let pairs := blocks.map (fun c => (c.count r, c.count s))
    have hfst : (pairs.map Prod.fst).sum = a := by
      have he : blocks.sum.count r = (blocks.map (fun c => c.count r)).sum := by
        simpa using (Multiset.count_sum (m := blocks) (f := id) (a := r))
      rw [hb, twoSize_count_left hne] at he
      simpa [pairs, Multiset.map_map, Function.comp_def] using he.symm
    have hsnd : (pairs.map Prod.snd).sum = b := by
      have he : blocks.sum.count s = (blocks.map (fun c => c.count s)).sum := by
        simpa using (Multiset.count_sum (m := blocks) (f := id) (a := s))
      rw [hb, twoSize_count_right hne] at he
      simpa [pairs, Multiset.map_map, Function.comp_def] using he.symm
    have hlinear : pairs.map (fun z => r * z.1 + s * z.2) = y := by
      rw [← hm]
      simp only [pairs, Multiset.map_map, Function.comp_def]
      exact Multiset.map_congr rfl (fun c hc =>
        (two_size_block_sum hne c (block_two_size_members hb c hc)).symm)
    have hp : ∀ z ∈ pairs, z.1 ≤ 1 ∧ z.2 ≤ 1 ∧ 0 < r * z.1 + s * z.2 := by
      intro z hz
      have hzy : r * z.1 + s * z.2 ∈ y := by
        rw [← hlinear]
        exact Multiset.mem_map_of_mem _ hz
      obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.mp hz
      exact ⟨(hc c hc').1, (hc c hc').2, hy _ hzy⟩
    obtain ⟨t, ht, he⟩ := unit_birepresentation_classify hfst hsnd hp
    exact ⟨⟨t, by omega⟩, he.symm.trans hlinear⟩
  · rintro ⟨t, rfl⟩
    let blocks : Multiset (Multiset ℕ) :=
      Multiset.replicate (a - t.val) {r} + Multiset.replicate (b - t.val) {s} +
        Multiset.replicate t.val {r, s}
    have ha : t.val ≤ a := (Nat.le_of_lt_succ t.isLt).trans (min_le_left a b)
    have hb : t.val ≤ b := (Nat.le_of_lt_succ t.isLt).trans (min_le_right a b)
    have hsum : blocks.sum = twoSize r s a b := by
      simp only [blocks, Multiset.sum_add, Multiset.sum_replicate]
      change (a - t.val) • ({r} : Multiset ℕ) + (b - t.val) • ({s} : Multiset ℕ) +
        t.val • ({r} + {s} : Multiset ℕ) = _
      rw [nsmul_add]
      have he : (a - t.val) • ({r} : Multiset ℕ) + (b - t.val) • ({s} : Multiset ℕ) +
          (t.val • ({r} : Multiset ℕ) + t.val • ({s} : Multiset ℕ)) =
          ((a - t.val) • ({r} : Multiset ℕ) + t.val • ({r} : Multiset ℕ)) +
          ((b - t.val) • ({s} : Multiset ℕ) + t.val • ({s} : Multiset ℕ)) := by ac_rfl
      rw [he, ← add_nsmul, ← add_nsmul, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
      simp [twoSize, Multiset.nsmul_singleton]
    have hmap : blocks.map Multiset.sum = (twoSizePartition r s a b hr (by omega) t).val := by
      simp [blocks, twoSizePartition]
    have hcounts : ∀ c ∈ blocks, c.count r ≤ 1 ∧ c.count s ≤ 1 := by
      intro c hc
      simp only [blocks, Multiset.mem_add, Multiset.mem_replicate] at hc
      rcases hc with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp [hne, hne.symm]
    have hno (q : ℕ) (hq : q = r ∨ q = s) :
        ¬ HasMonoPair q (twoSize r s a b) (twoSizePartition r s a b hr (by omega) t).val := by
      rintro ⟨other, ho, hm, c, hc, hcr⟩
      have he := two_size_blocks_rigid hr hrs (block_two_size_members hsum)
        (block_two_size_members ho) (fun c hc => (hcounts c hc).1)
        (hsum.trans ho.symm) (hmap.trans hm.symm)
      have hmem : (c.count r, c.count s) ∈ blocks.map (fun c => (c.count r, c.count s)) := by
        rw [he]
        exact Multiset.mem_map_of_mem _ hc
      obtain ⟨d, hd, heq⟩ := Multiset.mem_map.mp hmem
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      have hh := hcounts d hd
      rcases hq with rfl | rfl <;> dsimp at hf hs <;> omega
    exact ⟨⟨blocks, hsum, hmap⟩, hno r (Or.inl rfl), hno s (Or.inr rfl)⟩

#print axioms two_size_survivor_iff
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

noncomputable def monoUpper (k r : ℕ) (x : Multiset ℕ) : Finset (IntegerPartitions k) :=
  Finset.univ.filter (fun y => HasMonoPair r x y.val)

lemma monoUpper_pair (k r : ℕ) (v : Multiset ℕ) :
    monoUpper k r (r ::ₘ r ::ₘ v) = partitionUpper k ((r + r) ::ₘ v) := by
  ext y
  simp [monoUpper, partitionUpper, hasMonoPair_iff]

lemma monoUpper_empty {k r : ℕ} {x : Multiset ℕ} (hx : x.count r < 2) :
    monoUpper k r x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have := hasMonoPair_count (Finset.mem_filter.mp hy).2
  omega

lemma monoUpper_subset (k r : ℕ) (x : Multiset ℕ) :
    monoUpper k r x ⊆ partitionUpper k x := by
  intro y hy
  obtain ⟨blocks, hb, hm, _⟩ := (Finset.mem_filter.mp hy).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, blocks, hb, hm⟩

/-- A prohibited monochromatic pair has zero total mass if another size is present. -/
theorem monoUpper_sum_zero {k r : ℕ} (x : IntegerPartitions k)
    (hother : ∃ s ∈ x.val, s ≠ r) :
    (∑ y ∈ monoUpper k r x.val, partitionMu k y) = 0 := by
  by_cases hc : x.val.count r < 2
  · rw [monoUpper_empty hc]
    simp
  have hrmem : r ∈ x.val := Multiset.count_pos.mp (by omega)
  have hr := x.property.2 r hrmem
  obtain ⟨v, hv⟩ := Multiset.exists_cons_of_mem hrmem
  have hrmem' : r ∈ v := Multiset.count_pos.mp (by rw [hv, Multiset.count_cons_self] at hc; omega)
  obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hrmem'
  have hx : x.val = r ::ₘ r ::ₘ w := by rw [hv, hw]
  have hwpos : ∀ s ∈ w, 0 < s := by
    intro s hs
    exact x.property.2 s (by rw [hx]; simp [hs])
  have hwcard : 1 ≤ w.card := by
    obtain ⟨s, hs, hsr⟩ := hother
    rw [hx] at hs
    have hs' : s ∈ w := by simpa [hsr] using hs
    apply Multiset.card_pos.mpr
    intro hw0
    simpa [hw0] using hs'
  let z : IntegerPartitions k := ⟨(r + r) ::ₘ w, by
    have h := x.property.1
    rw [hx] at h
    simpa [add_assoc] using h, by
    intro s hs
    rcases Multiset.mem_cons.mp hs with rfl | hs
    · omega
    · exact hwpos s hs⟩
  rw [hx, monoUpper_pair]
  exact partitionUpper_sum_zero z (by simpa [z] using Nat.add_le_add_right hwcard 1)

private def basicTwoSizePartition (r s a b : ℕ) (hr : 0 < r) (hs : 0 < s) :
    IntegerPartitions (a * r + b * s) :=
  ⟨twoSize r s a b, by simp [twoSize], by
    intro t ht
    rcases Multiset.mem_add.mp ht with ht | ht
    · exact Multiset.eq_of_mem_replicate ht ▸ hr
    · exact Multiset.eq_of_mem_replicate ht ▸ hs⟩

lemma monoUpper_two_size_inter_eq (r s a b : ℕ) (hr : 0 < r) (hrs : r < s) (k : ℕ) :
    monoUpper k r (twoSize r s (a + 2) (b + 2)) ∩
      monoUpper k s (twoSize r s (a + 2) (b + 2)) =
    partitionUpper k ((r + r) ::ₘ (s + s) ::ₘ twoSize r s a b) := by
  have he1 : twoSize r s (a + 2) (b + 2) = r ::ₘ r ::ₘ twoSize r s a (b + 2) := by
    simp [twoSize, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
  have he2 : twoSize r s (a + 2) (b + 2) = s ::ₘ s ::ₘ twoSize r s (a + 2) b := by
    simp [twoSize, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
  ext y
  simp only [Finset.mem_inter, monoUpper, partitionUpper, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [he1, hasMonoPair_iff]
  rw [← he1, he2, hasMonoPair_iff]
  exact merges_two_size_pair_intersection r s a b hr hrs y.val

lemma monoUpper_two_size_inter_sum_zero (r s a b : ℕ) (hr : 0 < r) (hrs : r < s) :
    (∑ y ∈ monoUpper (a * r + b * s) r (twoSize r s a b) ∩
      monoUpper (a * r + b * s) s (twoSize r s a b), partitionMu (a * r + b * s) y) = 0 := by
  by_cases ha : a < 2
  · rw [monoUpper_empty (by simpa [twoSize_count_left (Nat.ne_of_lt hrs)] using ha)]
    simp
  by_cases hb : b < 2
  · rw [monoUpper_empty (r := s) (by simpa [twoSize_count_right (Nat.ne_of_lt hrs)] using hb)]
    simp
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  rw [monoUpper_two_size_inter_eq r s a b hr hrs]
  let z : IntegerPartitions ((a + 2) * r + (b + 2) * s) :=
    ⟨(r + r) ::ₘ (s + s) ::ₘ twoSize r s a b, by simp [twoSize]; ring, by
      intro t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · omega
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · omega
      exact (basicTwoSizePartition r s a b hr (by omega)).property.2 t ht⟩
  exact partitionUpper_sum_zero z (by simp [z])

lemma two_size_survivor_sum_zero (r s a b : ℕ) (hr : 0 < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) :
    (∑ y ∈ partitionUpper (a * r + b * s) (twoSize r s a b) \
      (monoUpper (a * r + b * s) r (twoSize r s a b) ∪
        monoUpper (a * r + b * s) s (twoSize r s a b)),
      partitionMu (a * r + b * s) y) = 0 := by
  let k := a * r + b * s
  let x := basicTwoSizePartition r s a b hr (by omega)
  have hzero := partitionUpper_sum_zero x (by simp [x, basicTwoSizePartition, twoSize]; omega)
  have hR := monoUpper_sum_zero (r := r) x ⟨s, by
    simp [x, basicTwoSizePartition, twoSize, Multiset.mem_replicate, hb.ne'], by omega⟩
  have hS := monoUpper_sum_zero (r := s) x ⟨r, by
    simp [x, basicTwoSizePartition, twoSize, Multiset.mem_replicate, ha.ne'], by omega⟩
  have hi := monoUpper_two_size_inter_sum_zero r s a b hr hrs
  have hu := Finset.sum_union_inter
    (s₁ := monoUpper k r x.val) (s₂ := monoUpper k s x.val) (f := partitionMu k)
  have hd := Finset.sum_sdiff
    (Finset.union_subset (monoUpper_subset k r x.val) (monoUpper_subset k s x.val))
    (f := partitionMu k)
  change (∑ y ∈ monoUpper k r x.val ∩ monoUpper k s x.val, partitionMu k y) = 0 at hi
  rw [hR, hS, hi] at hu
  rw [hzero] at hd
  change (∑ y ∈ partitionUpper k x.val \ (monoUpper k r x.val ∪ monoUpper k s x.val),
    partitionMu k y) = 0
  omega

#print axioms monoUpper_sum_zero
#print axioms two_size_survivor_sum_zero
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

lemma twoSizePartition_injective (r s a b : ℕ) (hr : 0 < r) (hs : 0 < s) :
    Function.Injective (twoSizePartition r s a b hr hs) := by
  intro t u he
  have hc := congrArg (fun z : IntegerPartitions (a * r + b * s) => z.val.count (r + s)) he
  have h1 : r + s ≠ r := by omega
  have h2 : r + s ≠ s := by omega
  simp only [twoSizePartition, Multiset.count_add, Multiset.count_replicate,
    if_neg h1.symm, if_neg h2.symm, if_pos rfl, zero_add] at hc
  exact Fin.ext hc

lemma partition_two_size_cancellation_lt (r s a b : ℕ) (hr : 0 < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) :
    (∑ t : Fin (min a b + 1), partitionMu (a * r + b * s)
      (twoSizePartition r s a b hr (by omega) t)) = 0 := by
  have he : (∑ t : Fin (min a b + 1), partitionMu (a * r + b * s)
      (twoSizePartition r s a b hr (by omega) t)) =
      ∑ y ∈ partitionUpper (a * r + b * s) (twoSize r s a b) \
        (monoUpper (a * r + b * s) r (twoSize r s a b) ∪
          monoUpper (a * r + b * s) s (twoSize r s a b)),
        partitionMu (a * r + b * s) y := by
    apply Finset.sum_bij (fun t _ => twoSizePartition r s a b hr (by omega) t)
    · intro t ht
      have h := (two_size_survivor_iff r s a b hr hrs
        (twoSizePartition r s a b hr (by omega) t).val
        (twoSizePartition r s a b hr (by omega) t).property.2).mpr ⟨t, rfl⟩
      simpa only [Finset.mem_sdiff, Finset.mem_union, partitionUpper, monoUpper,
        Finset.mem_filter, Finset.mem_univ, true_and, not_or] using h
    · intro t ht u hu he
      exact twoSizePartition_injective r s a b hr (by omega) he
    · intro y hy
      have h : Merges (twoSize r s a b) y.val ∧
          ¬ HasMonoPair r (twoSize r s a b) y.val ∧
          ¬ HasMonoPair s (twoSize r s a b) y.val := by
        simpa only [Finset.mem_sdiff, Finset.mem_union, partitionUpper, monoUpper,
          Finset.mem_filter, Finset.mem_univ, true_and, not_or] using hy
      obtain ⟨t, ht⟩ := (two_size_survivor_iff r s a b hr hrs y.val y.property.2).mp h
      exact ⟨t, Finset.mem_univ _, Subtype.ext ht⟩
    · intro t ht
      rfl
  rw [he]
  exact two_size_survivor_sum_zero r s a b hr hrs ha hb

lemma partitionMu_transport {k l : ℕ} (x : IntegerPartitions k) (y : IntegerPartitions l)
    (hkl : k = l) (hxy : x.val = y.val) : partitionMu k x = partitionMu l y := by
  subst l
  have h : x = y := Subtype.ext hxy
  rw [h]

theorem partition_two_size_cancellation (r s a b : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≠ s) (ha : 0 < a) (hb : 0 < b) :
    (∑ t : Fin (min a b + 1), partitionMu (a * r + b * s)
      (twoSizePartition r s a b hr hs t)) = 0 := by
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · exact partition_two_size_cancellation_lt r s a b hr hlt ha hb
  · have he : (∑ t : Fin (min a b + 1), partitionMu (a * r + b * s)
        (twoSizePartition r s a b hr hs t)) =
        ∑ t : Fin (min b a + 1), partitionMu (b * s + a * r)
          (twoSizePartition s r b a hs hr t) := by
      apply Finset.sum_bij (fun t _ => (⟨t.val, by simpa [min_comm] using t.isLt⟩ : Fin (min b a + 1)))
      · intro t ht
        exact Finset.mem_univ _
      · intro t ht u hu he
        exact Fin.ext (congrArg (fun z : Fin (min b a + 1) => z.val) he)
      · intro t ht
        exact ⟨⟨t.val, by simpa [min_comm] using t.isLt⟩, Finset.mem_univ _, by apply Fin.ext; rfl⟩
      · intro t ht
        apply partitionMu_transport _ _ (by omega)
        simp only [twoSizePartition]
        rw [Nat.add_comm s r]
        ac_rfl
    rw [he]
    exact partition_two_size_cancellation_lt s r b a hs hgt hb ha

end OMA.S_oeis_a369713
#print axioms OMA.S_oeis_a369713.partition_two_size_cancellation

namespace OMA.S_oeis_a369713
open Classical

/-- The same top-column value, with the total supplied by the multiset itself. -/
noncomputable def multisetMu (x : Multiset ℕ) : ℤ :=
  moebius (2 ^ x.sum) (x.map (fun b => 2 ^ b))

lemma partitionMu_eq_multisetMu {k : ℕ} (x : IntegerPartitions k) :
    partitionMu k x = multisetMu x.val := by
  unfold multisetMu partitionMu
  rw [x.property.1]
  rfl

lemma multisetMu_singleton (r : ℕ) (hr : 0 < r) : multisetMu {r} = 1 := by
  have h := (moebius_follows (2 ^ r)).1
  change moebius (2 ^ r) (top (2 ^ r)) = 1 at h
  have hne : 2 ^ r ≠ 1 := by have := Nat.le_pow (a := 2) hr; omega
  simpa [multisetMu, top, hne, hr.ne'] using h

lemma multisetMu_pair (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : multisetMu {p, q} = -1 := by
  unfold multisetMu
  apply follows_card_two (moebius_follows _)
  · exact partition_power_mem Nat.prime_two ⟨{p, q}, rfl, by
      intro t ht
      change t ∈ ({p, q} : Multiset ℕ) at ht
      simp at ht
      rcases ht with rfl | rfl
      · exact hp
      · exact hq⟩
  · simp

lemma multisetMu_one_exception_step (r s n : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    multisetMu (r ::ₘ Multiset.replicate (n + 1) s) =
      -multisetMu ((r + s) ::ₘ Multiset.replicate n s) := by
  have h := partition_two_size_cancellation r s 1 (n + 1) hr hs hrs (by omega) (by omega)
  have hm : min 1 (n + 1) = 1 := by omega
  simp_rw [partitionMu_eq_multisetMu] at h
  simp only [twoSizePartition] at h
  rw [Fin.sum_univ_eq_sum_range (fun t => multisetMu (Multiset.replicate (1 - t) r +
    Multiset.replicate (n + 1 - t) s + Multiset.replicate t (r + s))) (min 1 (n + 1) + 1), hm] at h
  norm_num [Finset.sum_range_succ] at h
  have hadd : Multiset.replicate n s + {r + s} = (r + s) ::ₘ Multiset.replicate n s := by
    rw [add_comm, Multiset.singleton_add]
  rw [hadd] at h
  simp only [Multiset.replicate_succ, Multiset.cons_swap] at h ⊢
  omega

theorem multisetMu_one_exception (r s n : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    multisetMu (r ::ₘ Multiset.replicate n s) = (-1 : ℤ) ^ n := by
  induction n generalizing r with
  | zero => simpa using multisetMu_singleton r hr
  | succ n ih =>
    rw [multisetMu_one_exception_step r s n hr hs hrs, ih (r + s) (by omega) (by omega)]
    ring

/-- The equal-pair recurrence supplied directly by the general cancellation identity. -/
theorem multisetMu_two_equal_step (r s n : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    multisetMu (r ::ₘ r ::ₘ Multiset.replicate (n + 2) s) =
      -multisetMu (r ::ₘ (r + s) ::ₘ Multiset.replicate (n + 1) s) -
        multisetMu ((r + s) ::ₘ (r + s) ::ₘ Multiset.replicate n s) := by
  have h := partition_two_size_cancellation r s 2 (n + 2) hr hs hrs (by omega) (by omega)
  have hm : min 2 (n + 2) = 2 := by omega
  simp_rw [partitionMu_eq_multisetMu] at h
  simp only [twoSizePartition] at h
  rw [Fin.sum_univ_eq_sum_range (fun t => multisetMu (Multiset.replicate (2 - t) r +
    Multiset.replicate (n + 2 - t) s + Multiset.replicate t (r + s))) (min 2 (n + 2) + 1), hm] at h
  norm_num [Finset.sum_range_succ, Multiset.cons_swap] at h
  have hadd : Multiset.replicate n s + {r + s} = (r + s) ::ₘ Multiset.replicate n s := by
    rw [add_comm, Multiset.singleton_add]
  rw [hadd] at h
  simp only [Multiset.replicate_succ, Multiset.cons_swap] at h ⊢
  omega

#print axioms multisetMu_one_exception
#print axioms multisetMu_two_equal_step
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

private lemma split_grouped_cons (p : ℕ) {v : Multiset ℕ} {blocks : Multiset (Multiset ℕ)}
    (hb : blocks.sum = p ::ₘ v) :
    ∃ w rest, blocks = (p ::ₘ w) ::ₘ rest ∧ w + rest.sum = v := by
  have hp : p ∈ blocks.sum := by rw [hb]; simp
  obtain ⟨c, hc, hpc⟩ := Multiset.mem_join.mp hp
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hc
  obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hpc
  exact ⟨w, rest, rfl, by simpa using hb⟩

lemma grouping_two_marked_cases (p q : ℕ) (v : Multiset ℕ) (blocks : Multiset (Multiset ℕ))
    (hb : blocks.sum = p ::ₘ q ::ₘ v) :
    (∃ w rest, blocks = (p ::ₘ q ::ₘ w) ::ₘ rest ∧ w + rest.sum = v) ∨
    (∃ u w rest, blocks = (p ::ₘ u) ::ₘ (q ::ₘ w) ::ₘ rest ∧ u + w + rest.sum = v) := by
  obtain ⟨u, rest, rfl, hu⟩ := split_grouped_cons p hb
  have hq : q ∈ u + rest.sum := by rw [hu]; simp
  rcases Multiset.mem_add.mp hq with hq | hq
  · obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hq
    exact Or.inl ⟨w, rest, rfl, by simpa using hu⟩
  · obtain ⟨c, hc, hqc⟩ := Multiset.mem_join.mp hq
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hc
    obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hqc
    exact Or.inr ⟨u, w, rest, rfl, by simpa [add_assoc] using hu⟩

private lemma pure_submultiset {s m : ℕ} {u v : Multiset ℕ}
    (h : u + v = Multiset.replicate m s) : u = Multiset.replicate u.card s := by
  apply Multiset.eq_replicate_of_mem
  intro t ht
  apply Multiset.eq_of_mem_replicate
  rw [← h]
  exact Multiset.mem_add.mpr (Or.inl ht)

private lemma pure_singleton_blocks {s : ℕ} {rest : Multiset (Multiset ℕ)}
    (hpure : ∀ c ∈ rest, ∀ t ∈ c, t = s)
    (hcount : ∀ c ∈ rest, c.count s ≤ 1)
    (hpos : ∀ c ∈ rest, 0 < c.sum) : rest = Multiset.replicate rest.card {s} := by
  apply Multiset.eq_replicate_of_mem
  intro c hc
  have he : c = Multiset.replicate c.card s := Multiset.eq_replicate_of_mem (hpure c hc)
  have hn := hcount c hc
  have hz := hpos c hc
  rw [he] at hn hz
  simp only [Multiset.count_replicate_self] at hn
  have hcard : c.card = 1 := by
    by_contra h
    have hzero : c.card = 0 := by omega
    simp [hzero] at hz
  simpa [hcard] using he

/-- Every surviving two-exception grouping is one of the six elementary shapes.
This is the forward classification only; alternative groupings can exclude candidates. -/
theorem two_exception_survivor_candidates (p q s m : ℕ) (y : Multiset ℕ)
    (hpos : ∀ t ∈ y, 0 < t)
    (hmerge : Merges (p ::ₘ q ::ₘ Multiset.replicate (m + 2) s) y)
    (hno : ¬ HasMonoPair s (p ::ₘ q ::ₘ Multiset.replicate (m + 2) s) y) :
    y = p ::ₘ q ::ₘ Multiset.replicate (m + 2) s ∨
    y = (p + s) ::ₘ q ::ₘ Multiset.replicate (m + 1) s ∨
    y = p ::ₘ (q + s) ::ₘ Multiset.replicate (m + 1) s ∨
    y = (p + s) ::ₘ (q + s) ::ₘ Multiset.replicate m s ∨
    y = (p + q) ::ₘ Multiset.replicate (m + 2) s ∨
    y = (p + q + s) ::ₘ Multiset.replicate (m + 1) s := by
  obtain ⟨blocks, hb, hm⟩ := hmerge
  have hc : ∀ c ∈ blocks, c.count s ≤ 1 := by
    intro c hc
    by_contra hn
    exact hno ⟨blocks, hb, hm, c, hc, by omega⟩
  have hp : ∀ c ∈ blocks, 0 < c.sum := fun c hc => hpos c.sum (by rw [← hm]; exact Multiset.mem_map_of_mem _ hc)
  rcases grouping_two_marked_cases p q (Multiset.replicate (m + 2) s) blocks hb with h | h
  · obtain ⟨w, rest, rfl, hw⟩ := h
    have hwrep := pure_submultiset hw
    have hrest : rest = Multiset.replicate rest.card {s} := by
      apply pure_singleton_blocks
      · intro c hc t ht
        apply Multiset.eq_of_mem_replicate
        rw [← hw]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_join.mpr ⟨c, hc, ht⟩))
      · intro c hcr
        exact hc c (by simp [hcr])
      · intro c hcr
        exact hp c (by simp [hcr])
    have hn : w.card ≤ 1 := by
      have h := hc (p ::ₘ q ::ₘ w) (by simp)
      rw [hwrep] at h
      simp only [Multiset.count_cons, Multiset.count_replicate_self] at h
      omega
    have htotal : w.card + rest.card = m + 2 := by
      have h := congrArg Multiset.card hw
      conv at h => lhs; rw [hwrep, hrest]
      simpa [Multiset.nsmul_singleton] using h
    have he : y = (p + q + w.card * s) ::ₘ Multiset.replicate rest.card s := by
      rw [← hm]
      conv => lhs; rw [hwrep, hrest]
      simp [add_assoc]
    have hcases : w.card = 0 ∨ w.card = 1 := by omega
    rcases hcases with hz | ho
    · have hn : rest.card = m + 2 := by omega
      simp only [hz, zero_mul, add_zero, hn] at he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
    · have hn : rest.card = m + 1 := by omega
      simp only [ho, one_mul, hn] at he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))
  · obtain ⟨u, w, rest, rfl, hw⟩ := h
    have hurep : u = Multiset.replicate u.card s := pure_submultiset (s := s) (m := m + 2) (v := w + rest.sum) (by simpa only [add_assoc] using hw)
    have hwrep : w = Multiset.replicate w.card s := pure_submultiset (s := s) (m := m + 2) (v := u + rest.sum) (by
      simpa only [add_assoc, add_comm, add_left_comm] using hw)
    have hrest : rest = Multiset.replicate rest.card {s} := by
      apply pure_singleton_blocks
      · intro c hc t ht
        apply Multiset.eq_of_mem_replicate
        rw [← hw]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_join.mpr ⟨c, hc, ht⟩))
      · intro c hcr
        exact hc c (by simp [hcr])
      · intro c hcr
        exact hp c (by simp [hcr])
    have hu : u.card ≤ 1 := by
      have h := hc (p ::ₘ u) (by simp)
      rw [hurep] at h
      simp only [Multiset.count_cons, Multiset.count_replicate_self] at h
      omega
    have hwc : w.card ≤ 1 := by
      have h := hc (q ::ₘ w) (by simp)
      rw [hwrep] at h
      simp only [Multiset.count_cons, Multiset.count_replicate_self] at h
      omega
    have htotal : u.card + w.card + rest.card = m + 2 := by
      have h := congrArg Multiset.card hw
      conv at h => lhs; rw [hurep, hwrep, hrest]
      simpa [Multiset.nsmul_singleton] using h
    have he : y = (p + u.card * s) ::ₘ (q + w.card * s) ::ₘ Multiset.replicate rest.card s := by
      rw [← hm]
      conv => lhs; rw [hurep, hwrep, hrest]
      simp
    have hu' : u.card = 0 ∨ u.card = 1 := by omega
    have hw' : w.card = 0 ∨ w.card = 1 := by omega
    rcases hu' with hu' | hu' <;> rcases hw' with hw' | hw'
    · have hn : rest.card = m + 2 := by omega
      simp only [hu', hw', zero_mul, add_zero, hn] at he
      exact Or.inl he
    · have hn : rest.card = m + 1 := by omega
      simp only [hu', hw', zero_mul, one_mul, add_zero, hn] at he
      exact Or.inr (Or.inr (Or.inl he))
    · have hn : rest.card = m + 1 := by omega
      simp only [hu', hw', zero_mul, one_mul, add_zero, hn] at he
      exact Or.inr (Or.inl he)
    · have hn : rest.card = m := by omega
      simp only [hu', hw', one_mul, hn] at he
      exact Or.inr (Or.inr (Or.inr (Or.inl he)))

#print axioms two_exception_survivor_candidates
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

lemma marked_bump_ne_base {p s i : ℕ} (hp : 0 < p) (hs : 0 < s) (hps : p ≠ s) :
    p + i * s ≠ s := by
  by_cases hi : i = 0
  · simpa [hi] using hps
  · have : 1 ≤ i := by omega
    nlinarith

private lemma two_nonbase_match {s x y X Y m : ℕ} {z : Multiset ℕ}
    (hx : x ≠ s) (hy : y ≠ s)
    (he : x ::ₘ y ::ₘ z = X ::ₘ Y ::ₘ Multiset.replicate m s) :
    ((x = X ∧ y = Y) ∨ (x = Y ∧ y = X)) ∧ z = Multiset.replicate m s := by
  have hm : x = X ∨ x = Y := by
    have hh : x ∈ X ::ₘ Y ::ₘ Multiset.replicate m s := by rw [← he]; simp
    simpa [Multiset.mem_replicate, hx] using hh
  rcases hm with rfl | rfl
  · have he' : y ::ₘ z = Y ::ₘ Multiset.replicate m s := by simpa using he
    have hyY : y = Y := by
      have hh : y ∈ Y ::ₘ Multiset.replicate m s := by rw [← he']; simp
      simpa [Multiset.mem_replicate, hy] using hh
    subst Y
    exact ⟨Or.inl ⟨rfl, rfl⟩, by simpa using he'⟩
  · have he' : y ::ₘ z = X ::ₘ Multiset.replicate m s := by
      rw [Multiset.cons_swap X x] at he
      simpa using he
    have hyX : y = X := by
      have hh : y ∈ X ::ₘ Multiset.replicate m s := by rw [← he']; simp
      simpa [Multiset.mem_replicate, hy] using hh
    subst X
    exact ⟨Or.inr ⟨rfl, rfl⟩, by simpa using he'⟩

private lemma pure_rest_dvd {s N : ℕ} {w : Multiset ℕ} {rest : Multiset (Multiset ℕ)}
    (hw : w + rest.sum = Multiset.replicate N s) : ∀ z ∈ rest.map Multiset.sum, s ∣ z := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hz
  have he : c = Multiset.replicate c.card s := by
    apply Multiset.eq_replicate_of_mem
    intro t ht
    apply Multiset.eq_of_mem_replicate
    rw [← hw]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_join.mpr ⟨c, hc, ht⟩))
  rw [he, Multiset.sum_replicate, nsmul_eq_mul]
  exact dvd_mul_left s _

lemma no_merged_marked_bumps (p q s b c m N : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hps : p ≠ s) (hqs : q ≠ s)
    (hb : b ≤ 1) (hc : c ≤ 1) (w : Multiset ℕ) (rest : Multiset (Multiset ℕ))
    (hw : w + rest.sum = Multiset.replicate N s) :
    ((p ::ₘ q ::ₘ w) ::ₘ rest).map Multiset.sum ≠
      (p + b * s) ::ₘ (q + c * s) ::ₘ Multiset.replicate m s := by
  intro he
  have hwr := pure_submultiset hw
  have hdvd := pure_rest_dvd hw
  have hpne := marked_bump_ne_base (i := b) hp hs hps
  have hqne := marked_bump_ne_base (i := c) hq hs hqs
  have he' : (p + q + w.card * s) ::ₘ rest.map Multiset.sum =
      (p + b * s) ::ₘ (q + c * s) ::ₘ Multiset.replicate m s := by
    have hwSum : w.sum = w.card * s := by
      conv => lhs; rw [hwr]
      simp
    simpa only [Multiset.map_cons, Multiset.sum_cons, hwSum, add_assoc] using he
  have hmem : p + q + w.card * s = p + b * s ∨
      p + q + w.card * s = q + c * s ∨ p + q + w.card * s = s := by
    have hh : p + q + w.card * s ∈
        (p + b * s) ::ₘ (q + c * s) ::ₘ Multiset.replicate m s := by rw [← he']; simp
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hh
    tauto
  rcases hmem with heq | heq | heq
  · have hrest : rest.map Multiset.sum = (q + c * s) ::ₘ Multiset.replicate m s := by
      simpa only [heq, Multiset.cons_inj_right] using he'
    have hqdiv : s ∣ q + c * s := hdvd _ (by rw [hrest]; simp)
    have hqdiv' : s ∣ q := (Nat.dvd_add_iff_left (dvd_mul_left s c)).mpr hqdiv
    have hsq := Nat.le_of_dvd hq hqdiv'
    have hbs : b * s ≤ s := by nlinarith
    have hqs_le : q ≤ s := by omega
    exact hqs (Nat.le_antisymm hqs_le hsq)
  · have hrest : rest.map Multiset.sum = (p + b * s) ::ₘ Multiset.replicate m s := by
      rw [heq, Multiset.cons_swap (p + b * s) (q + c * s)] at he'
      simpa only [Multiset.cons_inj_right] using he'
    have hpdiv : s ∣ p + b * s := hdvd _ (by rw [hrest]; simp)
    have hpdiv' : s ∣ p := (Nat.dvd_add_iff_left (dvd_mul_left s b)).mpr hpdiv
    have hsp := Nat.le_of_dvd hp hpdiv'
    have hcs : c * s ≤ s := by nlinarith
    have hps_le : p ≤ s := by omega
    exact hps (Nat.le_antisymm hps_le hsp)
  · have hp_mem : p + b * s ∈ rest.map Multiset.sum := by
      have hh : p + b * s ∈ (p + q + w.card * s) ::ₘ rest.map Multiset.sum := by
        rw [he']; simp
      simpa [heq, hpne] using hh
    have hpdiv : s ∣ p := (Nat.dvd_add_iff_left (dvd_mul_left s b)).mpr (hdvd _ hp_mem)
    have hsp := Nat.le_of_dvd hp hpdiv
    nlinarith

#print axioms no_merged_marked_bumps
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

lemma two_marked_bump_assignments (p q s b c m N : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hps : p ≠ s) (hqs : q ≠ s)
    (hb : b ≤ 1) (hc : c ≤ 1) (blocks : Multiset (Multiset ℕ))
    (hbs : blocks.sum = p ::ₘ q ::ₘ Multiset.replicate N s)
    (hbm : blocks.map Multiset.sum =
      (p + b * s) ::ₘ (q + c * s) ::ₘ Multiset.replicate m s) :
    ∃ i j : ℕ, blocks = (p ::ₘ Multiset.replicate i s) ::ₘ
      (q ::ₘ Multiset.replicate j s) ::ₘ Multiset.replicate m {s} ∧
      ((p + i * s = p + b * s ∧ q + j * s = q + c * s) ∨
        (p + i * s = q + c * s ∧ q + j * s = p + b * s)) := by
  rcases grouping_two_marked_cases p q (Multiset.replicate N s) blocks hbs with h | h
  · obtain ⟨w, rest, he, hw⟩ := h
    rw [he] at hbm
    exact False.elim (no_merged_marked_bumps p q s b c m N hp hq hs hps hqs hb hc w rest hw hbm)
  · obtain ⟨u, w, rest, rfl, hw⟩ := h
    have hurep : u = Multiset.replicate u.card s := pure_submultiset
      (s := s) (m := N) (v := w + rest.sum) (by simpa only [add_assoc] using hw)
    have hwrep : w = Multiset.replicate w.card s := pure_submultiset
      (s := s) (m := N) (v := u + rest.sum) (by simpa only [add_assoc, add_comm, add_left_comm] using hw)
    have he : (p + u.card * s) ::ₘ (q + w.card * s) ::ₘ rest.map Multiset.sum =
        (p + b * s) ::ₘ (q + c * s) ::ₘ Multiset.replicate m s := by
      have huSum : u.sum = u.card * s := by
        conv => lhs; rw [hurep]
        simp
      have hwSum : w.sum = w.card * s := by
        conv => lhs; rw [hwrep]
        simp
      simpa only [Multiset.map_cons, Multiset.sum_cons, huSum, hwSum] using hbm
    obtain ⟨hmatch, hrest⟩ := two_nonbase_match
      (marked_bump_ne_base hp hs hps) (marked_bump_ne_base hq hs hqs) he
    have hcard : rest.card = m := by
      have h := congrArg Multiset.card hrest
      simpa using h
    have hr : rest = Multiset.replicate m {s} := by
      rw [← hcard]
      apply Multiset.eq_replicate_of_mem
      intro z hz
      have hzpure : z = Multiset.replicate z.card s := by
        apply Multiset.eq_replicate_of_mem
        intro t ht
        apply Multiset.eq_of_mem_replicate
        rw [← hw]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_join.mpr ⟨z, hz, ht⟩))
      have hzsum : z.sum = s := by
        apply Multiset.eq_of_mem_replicate
        rw [← hrest]
        exact Multiset.mem_map_of_mem _ hz
      have hzcard : z.card = 1 := by
        rw [hzpure] at hzsum
        simp only [Multiset.sum_replicate, nsmul_eq_mul] at hzsum
        nlinarith
      simpa [hzcard] using hzpure
    exact ⟨u.card, w.card, by conv => lhs; rw [hurep, hwrep, hr], hmatch⟩

/-- The arithmetic collision test for single and double unit bumps. -/
theorem hasMonoPair_unit_bumps_iff (p q s b c m : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hps : p ≠ s) (hqs : q ≠ s)
    (hb : b ≤ 1) (hc : c ≤ 1) :
    HasMonoPair s (p ::ₘ q ::ₘ Multiset.replicate (m + b + c) s)
      ((p + b * s) ::ₘ (q + c * s) ::ₘ Multiset.replicate m s) ↔
      b = 1 ∧ c = 1 ∧ (p = q + s ∨ q = p + s) := by
  constructor
  · rintro ⟨blocks, hbs, hbm, z, hz, hzc⟩
    obtain ⟨i, j, he, hmatch⟩ := two_marked_bump_assignments p q s b c m (m + b + c)
      hp hq hs hps hqs hb hc blocks hbs hbm
    rw [he] at hz
    have hij : 2 ≤ i ∨ 2 ≤ j := by
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at hz
      rcases hz with rfl | rfl | ⟨_, rfl⟩
      · left
        simpa [Multiset.count_cons, hps.symm] using hzc
      · right
        simpa [Multiset.count_cons, hqs.symm] using hzc
      · simp at hzc
    rcases hmatch with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hib : i = b := by nlinarith
      have hjc : j = c := by nlinarith
      omega
    · have htotal : i + j = b + c := by nlinarith
      have hb1 : b = 1 := by omega
      have hc1 : c = 1 := by omega
      refine ⟨hb1, hc1, ?_⟩
      rcases hij with hi2 | hj2
      · have hi' : i = 2 := by omega
        have hj' : j = 0 := by omega
        right
        simp only [hj', hc1, hb1, zero_mul, add_zero, one_mul] at hj
        exact hj
      · have hi' : i = 0 := by omega
        have hj' : j = 2 := by omega
        left
        simpa [hi', hc1] using hi
  · rintro ⟨rfl, rfl, hgap⟩
    rcases hgap with hgap | hgap
    · let blocks : Multiset (Multiset ℕ) :=
        ({p} : Multiset ℕ) ::ₘ ({q, s, s} : Multiset ℕ) ::ₘ Multiset.replicate m {s}
      refine ⟨blocks, ?_, ?_, {q, s, s}, by simp [blocks], ?_⟩
      · simp [blocks, Multiset.nsmul_singleton, Multiset.cons_swap]
      · simp [blocks, hgap, add_assoc, Multiset.cons_swap]
      · simp [Multiset.count_cons]
    · let blocks : Multiset (Multiset ℕ) :=
        ({p, s, s} : Multiset ℕ) ::ₘ ({q} : Multiset ℕ) ::ₘ Multiset.replicate m {s}
      refine ⟨blocks, ?_, ?_, {p, s, s}, by simp [blocks], ?_⟩
      · simp [blocks, Multiset.nsmul_singleton, Multiset.cons_swap]
      · simp [blocks, hgap, add_assoc, Multiset.cons_swap]
      · simp [Multiset.count_cons]

#print axioms hasMonoPair_unit_bumps_iff
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

lemma unit_bump_merges (p q s b c m : ℕ) :
    Merges (p ::ₘ q ::ₘ Multiset.replicate (m + b + c) s)
      ((p + b * s) ::ₘ (q + c * s) ::ₘ Multiset.replicate m s) := by
  refine ⟨(p ::ₘ Multiset.replicate b s) ::ₘ (q ::ₘ Multiset.replicate c s) ::ₘ
    Multiset.replicate m {s}, ?_, ?_⟩
  · simp only [Multiset.sum_cons, Multiset.sum_replicate, Multiset.nsmul_singleton,
      Multiset.cons_add, Multiset.add_cons, ← Multiset.replicate_add]
    simp [add_assoc, add_comm, add_left_comm, Multiset.cons_swap]
  · simp

lemma merged_bump_merges (p q s b m : ℕ) :
    Merges (p ::ₘ q ::ₘ Multiset.replicate (m + b) s)
      ((p + q + b * s) ::ₘ Multiset.replicate m s) := by
  refine ⟨(p ::ₘ q ::ₘ Multiset.replicate b s) ::ₘ Multiset.replicate m {s}, ?_, ?_⟩
  · simp only [Multiset.sum_cons, Multiset.sum_replicate, Multiset.nsmul_singleton,
      Multiset.cons_add, ← Multiset.replicate_add]
    rw [Nat.add_comm b m]
  · simp [add_assoc]

lemma no_mono_merged_bump (p q s b m : ℕ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hps : p ≠ s) (hqs : q ≠ s) (hpqs : p + q ≠ s) (hb : b ≤ 1) :
    ¬ HasMonoPair s (p ::ₘ q ::ₘ Multiset.replicate (m + b) s)
      ((p + q + b * s) ::ₘ Multiset.replicate m s) := by
  rintro ⟨blocks, hbs, hbm, z, hz, hzc⟩
  rcases grouping_two_marked_cases p q (Multiset.replicate (m + b) s) blocks hbs with h | h
  · obtain ⟨w, rest, rfl, hw⟩ := h
    have hwr := pure_submultiset hw
    have hwSum : w.sum = w.card * s := by
      conv => lhs; rw [hwr]
      simp
    have he : (p + q + w.card * s) ::ₘ rest.map Multiset.sum =
        (p + q + b * s) ::ₘ Multiset.replicate m s := by
      simpa only [Multiset.map_cons, Multiset.sum_cons, hwSum, add_assoc] using hbm
    have hne := marked_bump_ne_base (i := w.card) (by omega : 0 < p + q) hs hpqs
    have hval : p + q + w.card * s = p + q + b * s := by
      have hh : p + q + w.card * s ∈ (p + q + b * s) ::ₘ Multiset.replicate m s := by rw [← he]; simp
      simpa [Multiset.mem_replicate, hne] using hh
    have hwcard : w.card = b := by nlinarith
    have hrest : rest.map Multiset.sum = Multiset.replicate m s := by
      rw [hval] at he
      simpa using he
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · rw [hwr] at hzc
      simp [Multiset.count_cons, hps.symm, hqs.symm, hwcard] at hzc
      omega
    · have hzp : z = Multiset.replicate z.card s := by
        apply Multiset.eq_replicate_of_mem
        intro t ht
        apply Multiset.eq_of_mem_replicate
        rw [← hw]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_join.mpr ⟨z, hz, ht⟩))
      have hzsum : z.sum = s := by
        apply Multiset.eq_of_mem_replicate
        rw [← hrest]
        exact Multiset.mem_map_of_mem _ hz
      rw [hzp] at hzc hzsum
      simp only [Multiset.count_replicate_self, Multiset.sum_replicate, nsmul_eq_mul] at hzc hzsum
      nlinarith
  · obtain ⟨u, w, rest, rfl, hw⟩ := h
    have hur := pure_submultiset (s := s) (m := m + b) (v := w + rest.sum) (by simpa only [add_assoc] using hw)
    have hwr := pure_submultiset (s := s) (m := m + b) (u := w) (v := u + rest.sum)
      (by simpa only [add_assoc, add_comm, add_left_comm] using hw)
    have huSum : u.sum = u.card * s := by conv => lhs; rw [hur]; simp
    have hwSum : w.sum = w.card * s := by conv => lhs; rw [hwr]; simp
    have he : (p + u.card * s) ::ₘ (q + w.card * s) ::ₘ rest.map Multiset.sum =
        (p + q + b * s) ::ₘ Multiset.replicate m s := by
      simpa only [Multiset.map_cons, Multiset.sum_cons, huSum, hwSum] using hbm
    have hpne := marked_bump_ne_base (i := u.card) hp hs hps
    have hqne := marked_bump_ne_base (i := w.card) hq hs hqs
    have hval : p + u.card * s = p + q + b * s := by
      have hh : p + u.card * s ∈ (p + q + b * s) ::ₘ Multiset.replicate m s := by rw [← he]; simp
      simpa [Multiset.mem_replicate, hpne] using hh
    rw [hval] at he
    have he' : (q + w.card * s) ::ₘ rest.map Multiset.sum = Multiset.replicate m s := by simpa using he
    have hqmem : q + w.card * s ∈ Multiset.replicate m s := by rw [← he']; simp
    exact hqne (Multiset.eq_of_mem_replicate hqmem)

lemma mono_merged_bump_collision (p q s m : ℕ) (hpqs : p + q = s) :
    HasMonoPair s (p ::ₘ q ::ₘ Multiset.replicate (m + 2) s)
      ((p + q + s) ::ₘ Multiset.replicate (m + 1) s) := by
  refine ⟨({p, q} : Multiset ℕ) ::ₘ ({s, s} : Multiset ℕ) ::ₘ Multiset.replicate m {s},
    ?_, ?_, {s, s}, by simp, by simp⟩
  · simp [Multiset.nsmul_singleton, Multiset.cons_swap]
  · simp [hpqs, Multiset.cons_swap]

lemma multisetMu_repeated_zero (s n : ℕ) (hs : 0 < s) (hn : 3 ≤ n) :
    multisetMu (Multiset.replicate n s) = 0 := by
  have h := partition_mu_repeated s n hs (by omega)
  rw [partitionMu_eq_multisetMu] at h
  simpa [repeatedPartition, show n ≠ 1 by omega, show n ≠ 2 by omega] using h

#print axioms no_mono_merged_bump
#print axioms mono_merged_bump_collision
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

noncomputable def partitionSurvivors (k s : ℕ) (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  (partitionUpper k x \ monoUpper k s x).image (fun y : IntegerPartitions k => y.val)

lemma mem_partitionSurvivors {k s : ℕ} {x y : Multiset ℕ} :
    y ∈ partitionSurvivors k s x ↔ y.sum = k ∧ (∀ t ∈ y, 0 < t) ∧
      Merges x y ∧ ¬ HasMonoPair s x y := by
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
    exact ⟨z.property.1, z.property.2, (Finset.mem_filter.mp hz1).2,
      fun h => hz2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  · rintro ⟨hsum, hpos, hmerge, hno⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨y, hsum, hpos⟩, ?_, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmerge⟩,
      fun h => hno (Finset.mem_filter.mp h).2⟩

theorem partitionSurvivors_sum_zero {k s : ℕ} (x : IntegerPartitions k)
    (hcard : 2 ≤ x.val.card) (hother : ∃ r ∈ x.val, r ≠ s) :
    (∑ y ∈ partitionSurvivors k s x.val, multisetMu y) = 0 := by
  have he : (∑ y ∈ partitionSurvivors k s x.val, multisetMu y) =
      ∑ y ∈ partitionUpper k x.val \ monoUpper k s x.val, multisetMu y.val := by
    exact Finset.sum_image (fun y _ z _ h => Subtype.ext h)
  rw [he]
  have h := Finset.sum_sdiff (monoUpper_subset k s x.val) (f := partitionMu k)
  rw [partitionUpper_sum_zero x hcard, monoUpper_sum_zero x hother] at h
  simp_rw [partitionMu_eq_multisetMu] at h
  simpa using h

def twoExceptionCandidates (p q s m : ℕ) : Finset (Multiset ℕ) :=
  {p ::ₘ q ::ₘ Multiset.replicate (m + 2) s,
   (p + s) ::ₘ q ::ₘ Multiset.replicate (m + 1) s,
   p ::ₘ (q + s) ::ₘ Multiset.replicate (m + 1) s,
   (p + s) ::ₘ (q + s) ::ₘ Multiset.replicate m s,
   (p + q) ::ₘ Multiset.replicate (m + 2) s,
   (p + q + s) ::ₘ Multiset.replicate (m + 1) s}

lemma twoExceptionCandidates_sum {p q s m : ℕ} {y : Multiset ℕ}
    (hy : y ∈ twoExceptionCandidates p q s m) : y.sum = p + q + (m + 2) * s := by
  simp only [twoExceptionCandidates, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp; ring

lemma twoExceptionCandidates_pos {p q s m : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    {y : Multiset ℕ} (hy : y ∈ twoExceptionCandidates p q s m) : ∀ t ∈ y, 0 < t := by
  simp only [twoExceptionCandidates, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro t ht; simp only [Multiset.mem_cons, Multiset.mem_replicate] at ht
  all_goals rcases ht with rfl | ht
  all_goals try omega
  all_goals first | (rcases ht with rfl | ⟨_, rfl⟩ <;> omega) | (obtain ⟨_, rfl⟩ := ht; omega)

lemma twoExceptionCandidates_merges {p q s m : ℕ} {y : Multiset ℕ}
    (hy : y ∈ twoExceptionCandidates p q s m) :
    Merges (p ::ₘ q ::ₘ Multiset.replicate (m + 2) s) y := by
  simp only [twoExceptionCandidates, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact merges_refl _
  · simpa [add_assoc] using unit_bump_merges p q s 1 0 (m + 1)
  · simpa [add_assoc] using unit_bump_merges p q s 0 1 (m + 1)
  · simpa [add_assoc] using unit_bump_merges p q s 1 1 m
  · simpa using merged_bump_merges p q s 0 (m + 2)
  · simpa [add_assoc] using merged_bump_merges p q s 1 (m + 1)

theorem two_exception_finite_cancellation (p q s m : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hps : p ≠ s) :
    (∑ y ∈ (twoExceptionCandidates p q s m).filter
      (fun y => ¬ HasMonoPair s (p ::ₘ q ::ₘ Multiset.replicate (m + 2) s) y), multisetMu y) = 0 := by
  let x : IntegerPartitions (p + q + (m + 2) * s) :=
    ⟨p ::ₘ q ::ₘ Multiset.replicate (m + 2) s, by simp [add_assoc]; ring, by
      intro t ht
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at ht
      rcases ht with rfl | rfl | ⟨_, rfl⟩ <;> assumption⟩
  have he : (twoExceptionCandidates p q s m).filter
      (fun y => ¬ HasMonoPair s x.val y) = partitionSurvivors (p + q + (m + 2) * s) s x.val := by
    ext y
    rw [Finset.mem_filter, mem_partitionSurvivors]
    constructor
    · rintro ⟨hy, hno⟩
      exact ⟨twoExceptionCandidates_sum hy, twoExceptionCandidates_pos hp hq hs hy,
        twoExceptionCandidates_merges hy, hno⟩
    · rintro ⟨_, hpos, hmerge, hno⟩
      refine ⟨?_, hno⟩
      exact (show y ∈ twoExceptionCandidates p q s m from by
        simpa only [twoExceptionCandidates, Finset.mem_insert, Finset.mem_singleton] using
          two_exception_survivor_candidates p q s m y hpos hmerge hno)
  change (∑ y ∈ (twoExceptionCandidates p q s m).filter (fun y => ¬ HasMonoPair s x.val y), multisetMu y) = 0
  rw [he]
  exact partitionSurvivors_sum_zero x (by simp [x]) ⟨p, by simp [x], hps⟩

#print axioms two_exception_finite_cancellation
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

theorem two_exception_recurrence (p q s m : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hps : p ≠ s) (hqs : q ≠ s) :
    multisetMu (p ::ₘ q ::ₘ Multiset.replicate (m + 2) s) =
      -multisetMu ((p + s) ::ₘ q ::ₘ Multiset.replicate (m + 1) s) -
      (if p = q then 0 else multisetMu (p ::ₘ (q + s) ::ₘ Multiset.replicate (m + 1) s)) -
      (if p = q + s ∨ q = p + s then 0 else
        multisetMu ((p + s) ::ₘ (q + s) ::ₘ Multiset.replicate m s)) := by
  let x0 := p ::ₘ q ::ₘ Multiset.replicate (m + 2) s
  let x1 := (p + s) ::ₘ q ::ₘ Multiset.replicate (m + 1) s
  let x2 := p ::ₘ (q + s) ::ₘ Multiset.replicate (m + 1) s
  let x3 := (p + s) ::ₘ (q + s) ::ₘ Multiset.replicate m s
  let x4 := (p + q) ::ₘ Multiset.replicate (m + 2) s
  let x5 := (p + q + s) ::ₘ Multiset.replicate (m + 1) s
  let f := fun y => if ¬ HasMonoPair s x0 y then multisetMu y else 0
  have hpSne : p + s ≠ s := by omega
  have hqSne : q + s ≠ s := by omega
  have hf0 : f x0 = multisetMu x0 := by
    have hn : ¬ HasMonoPair s x0 x0 := by
      simpa [x0] using hasMonoPair_unit_bumps_iff p q s 0 0 (m + 2) hp hq hs hps hqs (by omega) (by omega)
    exact if_pos hn
  have hf1 : f x1 = multisetMu x1 := by
    have hn : ¬ HasMonoPair s x0 x1 := by
      simpa [x0, x1, add_assoc] using hasMonoPair_unit_bumps_iff p q s 1 0 (m + 1) hp hq hs hps hqs (by omega) (by omega)
    exact if_pos hn
  have hf2 : f x2 = multisetMu x2 := by
    have hn : ¬ HasMonoPair s x0 x2 := by
      simpa [x0, x2, add_assoc] using hasMonoPair_unit_bumps_iff p q s 0 1 (m + 1) hp hq hs hps hqs (by omega) (by omega)
    exact if_pos hn
  have hf3 : f x3 = if p = q + s ∨ q = p + s then 0 else multisetMu x3 := by
    have ht : HasMonoPair s x0 x3 ↔ p = q + s ∨ q = p + s := by
      simpa [x0, x3, add_assoc] using hasMonoPair_unit_bumps_iff p q s 1 1 m hp hq hs hps hqs (by omega) (by omega)
    dsimp [f]
    rw [ht]
    split_ifs <;> simp_all
  have hmerged : f x4 + f x5 = 0 := by
    by_cases hsum : p + q = s
    · have hz : multisetMu x4 = 0 := by
        simpa [x4, hsum, Multiset.replicate_succ] using multisetMu_repeated_zero s (m + 3) hs (by omega)
      have hn : HasMonoPair s x0 x5 := mono_merged_bump_collision p q s m hsum
      simp [f, hn, hz]
    · have hn4 : ¬ HasMonoPair s x0 x4 := by
        simpa [x0, x4] using no_mono_merged_bump p q s 0 (m + 2) hp hq hs hps hqs hsum (by omega)
      have hn5 : ¬ HasMonoPair s x0 x5 := by
        simpa [x0, x5, add_assoc] using no_mono_merged_bump p q s 1 (m + 1) hp hq hs hps hqs hsum (by omega)
      have hv4 : multisetMu x4 = (-1 : ℤ) ^ (m + 2) :=
        multisetMu_one_exception (p + q) s (m + 2) (by omega) hs hsum
      have hv5 : multisetMu x5 = (-1 : ℤ) ^ (m + 1) :=
        multisetMu_one_exception (p + q + s) s (m + 1) (by omega) hs (by omega)
      simp only [f, if_pos hn4, if_pos hn5, hv4, hv5]
      ring
  have h12 : x1 = x2 ↔ p = q := by
    constructor
    · intro he
      have hh : p + s ∈ x2 := by rw [← he]; simp [x1]
      simp only [x2, Multiset.mem_cons, Multiset.mem_replicate] at hh
      omega
    · intro he
      simp [x1, x2, he, Multiset.cons_swap]
  have h01 : x0 ≠ x1 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h02 : x0 ≠ x2 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h03 : x0 ≠ x3 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h04 : x0 ≠ x4 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h05 : x0 ≠ x5 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h13 : x1 ≠ x3 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h14 : x1 ≠ x4 := by
    intro he
    have hl : x1.count s = m + 1 := by
      simp only [x1, Multiset.count_cons, Multiset.count_replicate_self,
        if_neg hps.symm, if_neg hqs.symm, if_neg hpSne.symm, if_neg hqSne.symm, Nat.add_zero]
    have hr : m + 1 + 1 ≤ x4.count s := by
      simp only [x4, Multiset.count_cons, Multiset.count_replicate_self]
      omega
    have hh := congrArg (fun z : Multiset ℕ => z.count s) he
    rw [hl] at hh
    omega
  have h15 : x1 ≠ x5 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h23 : x2 ≠ x3 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h24 : x2 ≠ x4 := by
    intro he
    have hl : x2.count s = m + 1 := by
      simp only [x2, Multiset.count_cons, Multiset.count_replicate_self,
        if_neg hps.symm, if_neg hqs.symm, if_neg hpSne.symm, if_neg hqSne.symm, Nat.add_zero]
    have hr : m + 1 + 1 ≤ x4.count s := by
      simp only [x4, Multiset.count_cons, Multiset.count_replicate_self]
      omega
    have hh := congrArg (fun z : Multiset ℕ => z.count s) he
    rw [hl] at hh
    omega
  have h25 : x2 ≠ x5 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h34 : x3 ≠ x4 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have h35 : x3 ≠ x5 := by
    intro he
    have hl : x3.count s = m := by
      simp only [x3, Multiset.count_cons, Multiset.count_replicate_self,
        if_neg hps.symm, if_neg hqs.symm, if_neg hpSne.symm, if_neg hqSne.symm, Nat.add_zero]
    have hr : m + 1 ≤ x5.count s := by
      simp only [x5, Multiset.count_cons, Multiset.count_replicate_self]
      omega
    have hh := congrArg (fun z : Multiset ℕ => z.count s) he
    rw [hl] at hh
    omega
  have h45 : x4 ≠ x5 := by
    intro he
    have hC := congrArg Multiset.card he
    have hS := congrArg (fun z : Multiset ℕ => z.count s) he
    simp [x0, x1, x2, x3, x4, x5, Multiset.count_cons, hps.symm, hqs.symm,
      hpSne.symm, hqSne.symm] at hC hS <;> omega
  have he : (∑ y ∈ twoExceptionCandidates p q s m, f y) =
      f x0 + f x1 + (if p = q then 0 else f x2) + f x3 + f x4 + f x5 := by
    change (∑ y ∈ {x0, x1, x2, x3, x4, x5}, f y) = _
    by_cases hpq : p = q
    · have he12 := h12.mpr hpq
      simp [he12, hpq, h01, h02, h03, h04, h05, h13, h14, h15, h23, h24, h25, h34, h35, h45]
      ring
    · have he12 : x1 ≠ x2 := fun h => hpq (h12.mp h)
      simp [Finset.sum_insert, he12, hpq, h01, h02, h03, h04, h05, h13, h14, h15, h23, h24, h25, h34, h35, h45]
      ring
  have h := two_exception_finite_cancellation p q s m hp hq hs hps
  rw [Finset.sum_filter] at h
  change (∑ y ∈ twoExceptionCandidates p q s m, f y) = 0 at h
  rw [he, hf0, hf1, hf2, hf3] at h
  change multisetMu x0 = -multisetMu x1 - (if p = q then 0 else multisetMu x2) -
    (if p = q + s ∨ q = p + s then 0 else multisetMu x3)
  linear_combination h - hmerged

#print axioms two_exception_recurrence
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

/-- Every surviving two-exception grouping is one of the six elementary shapes.
This is the forward classification only; alternative groupings can exclude candidates. -/
theorem three_part_candidates (p q s : ℕ) (y : Multiset ℕ)
    (hpos : ∀ t ∈ y, 0 < t)
    (hmerge : Merges (p ::ₘ q ::ₘ Multiset.replicate 1 s) y)
    (hno : ¬ HasMonoPair s (p ::ₘ q ::ₘ Multiset.replicate 1 s) y) :
    y = p ::ₘ q ::ₘ Multiset.replicate 1 s ∨
    y = (p + s) ::ₘ q ::ₘ Multiset.replicate 0 s ∨
    y = p ::ₘ (q + s) ::ₘ Multiset.replicate 0 s ∨
    y = (p + q) ::ₘ Multiset.replicate 1 s ∨
    y = (p + q + s) ::ₘ Multiset.replicate 0 s := by
  obtain ⟨blocks, hb, hm⟩ := hmerge
  have hc : ∀ c ∈ blocks, c.count s ≤ 1 := by
    intro c hc
    by_contra hn
    exact hno ⟨blocks, hb, hm, c, hc, by omega⟩
  have hp : ∀ c ∈ blocks, 0 < c.sum := fun c hc => hpos c.sum (by rw [← hm]; exact Multiset.mem_map_of_mem _ hc)
  rcases grouping_two_marked_cases p q (Multiset.replicate 1 s) blocks hb with h | h
  · obtain ⟨w, rest, rfl, hw⟩ := h
    have hwrep := pure_submultiset hw
    have hrest : rest = Multiset.replicate rest.card {s} := by
      apply pure_singleton_blocks
      · intro c hc t ht
        apply Multiset.eq_of_mem_replicate
        rw [← hw]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_join.mpr ⟨c, hc, ht⟩))
      · intro c hcr
        exact hc c (by simp [hcr])
      · intro c hcr
        exact hp c (by simp [hcr])
    have hn : w.card ≤ 1 := by
      have h := hc (p ::ₘ q ::ₘ w) (by simp)
      rw [hwrep] at h
      simp only [Multiset.count_cons, Multiset.count_replicate_self] at h
      omega
    have htotal : w.card + rest.card = 1 := by
      have h := congrArg Multiset.card hw
      conv at h => lhs; rw [hwrep, hrest]
      simpa [Multiset.nsmul_singleton] using h
    have he : y = (p + q + w.card * s) ::ₘ Multiset.replicate rest.card s := by
      rw [← hm]
      conv => lhs; rw [hwrep, hrest]
      simp [add_assoc]
    have hcases : w.card = 0 ∨ w.card = 1 := by omega
    rcases hcases with hz | ho
    · have hn : rest.card = 1 := by omega
      simp only [hz, zero_mul, add_zero, hn] at he
      exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · have hn : rest.card = 0 := by omega
      simp only [ho, one_mul, hn] at he
      exact Or.inr (Or.inr (Or.inr (Or.inr he)))
  · obtain ⟨u, w, rest, rfl, hw⟩ := h
    have hurep : u = Multiset.replicate u.card s := pure_submultiset (s := s) (m := 1) (v := w + rest.sum) (by simpa only [add_assoc] using hw)
    have hwrep : w = Multiset.replicate w.card s := pure_submultiset (s := s) (m := 1) (v := u + rest.sum) (by
      simpa only [add_assoc, add_comm, add_left_comm] using hw)
    have hrest : rest = Multiset.replicate rest.card {s} := by
      apply pure_singleton_blocks
      · intro c hc t ht
        apply Multiset.eq_of_mem_replicate
        rw [← hw]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_join.mpr ⟨c, hc, ht⟩))
      · intro c hcr
        exact hc c (by simp [hcr])
      · intro c hcr
        exact hp c (by simp [hcr])
    have hu : u.card ≤ 1 := by
      have h := hc (p ::ₘ u) (by simp)
      rw [hurep] at h
      simp only [Multiset.count_cons, Multiset.count_replicate_self] at h
      omega
    have hwc : w.card ≤ 1 := by
      have h := hc (q ::ₘ w) (by simp)
      rw [hwrep] at h
      simp only [Multiset.count_cons, Multiset.count_replicate_self] at h
      omega
    have htotal : u.card + w.card + rest.card = 1 := by
      have h := congrArg Multiset.card hw
      conv at h => lhs; rw [hurep, hwrep, hrest]
      simpa [Multiset.nsmul_singleton] using h
    have he : y = (p + u.card * s) ::ₘ (q + w.card * s) ::ₘ Multiset.replicate rest.card s := by
      rw [← hm]
      conv => lhs; rw [hurep, hwrep, hrest]
      simp
    have hu' : u.card = 0 ∨ u.card = 1 := by omega
    have hw' : w.card = 0 ∨ w.card = 1 := by omega
    rcases hu' with hu' | hu' <;> rcases hw' with hw' | hw'
    · have hn : rest.card = 1 := by omega
      simp only [hu', hw', zero_mul, add_zero, hn] at he
      exact Or.inl he
    · have hn : rest.card = 0 := by omega
      simp only [hu', hw', zero_mul, one_mul, add_zero, hn] at he
      exact Or.inr (Or.inr (Or.inl he))
    · have hn : rest.card = 0 := by omega
      simp only [hu', hw', zero_mul, one_mul, add_zero, hn] at he
      exact Or.inr (Or.inl he)
    · omega


def threePartCandidates (p q s : ℕ) : Finset (Multiset ℕ) :=
  {{p, q, s}, {p + s, q}, {p, q + s}, {p + q, s}, {p + q + s}}

lemma threePartCandidates_sum {p q s : ℕ} {y : Multiset ℕ}
    (hy : y ∈ threePartCandidates p q s) : y.sum = p + q + s := by
  simp only [threePartCandidates, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

lemma threePartCandidates_pos {p q s : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    {y : Multiset ℕ} (hy : y ∈ threePartCandidates p q s) : ∀ t ∈ y, 0 < t := by
  simp only [threePartCandidates, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals intro t ht; simp at ht; omega

lemma threePartCandidates_merges {p q s : ℕ} {y : Multiset ℕ}
    (hy : y ∈ threePartCandidates p q s) : Merges {p, q, s} y := by
  simp only [threePartCandidates, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact merges_refl _
  · simpa using unit_bump_merges p q s 1 0 0
  · simpa using unit_bump_merges p q s 0 1 0
  · simpa using merged_bump_merges p q s 0 1
  · simpa using merged_bump_merges p q s 1 0

lemma threePartCandidates_sum_zero (p q s : ℕ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hps : p ≠ s) (hqs : q ≠ s) :
    (∑ y ∈ threePartCandidates p q s, multisetMu y) = 0 := by
  let x : IntegerPartitions (p + q + s) := ⟨{p, q, s}, by simp; omega, by
    intro t ht
    simp at ht
    omega⟩
  have hno (y : Multiset ℕ) : ¬ HasMonoPair s x.val y := by
    intro h
    have hh := hasMonoPair_count h
    simp [x, Multiset.count_cons, hps.symm, hqs.symm] at hh
  have he : threePartCandidates p q s = partitionSurvivors (p + q + s) s x.val := by
    ext y
    rw [mem_partitionSurvivors]
    constructor
    · intro hy
      exact ⟨threePartCandidates_sum hy, threePartCandidates_pos hp hq hs hy,
        threePartCandidates_merges hy, hno y⟩
    · rintro ⟨_, hpos, hmerge, hn⟩
      have hh := three_part_candidates p q s y hpos hmerge hn
      simpa [threePartCandidates] using hh
  rw [he]
  exact partitionSurvivors_sum_zero x (by simp [x]) ⟨p, by simp [x], hps⟩

theorem multisetMu_three (p q s : ℕ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hps : p ≠ s) (hqs : q ≠ s) : multisetMu {p, q, s} = if p = q then 1 else 2 := by
  by_cases hpq : p = q
  · subst q
    rw [if_pos rfl]
    have h := multisetMu_one_exception s p 2 hs hp hps.symm
    simpa only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.cons_swap, pow_two, neg_mul_neg, one_mul, if_pos rfl] using h
  · have h := threePartCandidates_sum_zero p q s hp hq hs hps hqs
    have hxA : ({p, q, s} : Multiset ℕ) ≠ {p + s, q} := by intro he; have := congrArg Multiset.card he; simp at this
    have hxB : ({p, q, s} : Multiset ℕ) ≠ {p, q + s} := by intro he; have := congrArg Multiset.card he; simp at this
    have hxC : ({p, q, s} : Multiset ℕ) ≠ {p + q, s} := by intro he; have := congrArg Multiset.card he; simp at this
    have hxT : ({p, q, s} : Multiset ℕ) ≠ {p + q + s} := by intro he; have := congrArg Multiset.card he; simp at this
    have hAT : ({p + s, q} : Multiset ℕ) ≠ {p + q + s} := by intro he; have := congrArg Multiset.card he; simp at this
    have hBT : ({p, q + s} : Multiset ℕ) ≠ {p + q + s} := by intro he; have := congrArg Multiset.card he; simp at this
    have hCT : ({p + q, s} : Multiset ℕ) ≠ {p + q + s} := by intro he; have := congrArg Multiset.card he; simp at this
    have hAB : ({p + s, q} : Multiset ℕ) ≠ {p, q + s} := by
      intro he
      have hh : p + s ∈ ({p, q + s} : Multiset ℕ) := by rw [← he]; simp
      simp at hh
      omega
    have hAC : ({p + s, q} : Multiset ℕ) ≠ {p + q, s} := by
      intro he
      have hh : s ∈ ({p + s, q} : Multiset ℕ) := by rw [he]; simp
      simp at hh
      omega
    have hBC : ({p, q + s} : Multiset ℕ) ≠ {p + q, s} := by
      intro he
      have hh : s ∈ ({p, q + s} : Multiset ℕ) := by rw [he]; simp
      simp at hh
      omega
    simp only [threePartCandidates, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, hxA, hxB, hxC, hxT, hAT, hBT, hCT, hAB, hAC, hBC,
      or_self, not_false_eq_true, Finset.sum_singleton] at h
    rw [multisetMu_pair (p + s) q (by omega) hq,
      multisetMu_pair p (q + s) hp (by omega),
      multisetMu_pair (p + q) s (by omega) hs,
      multisetMu_singleton (p + q + s) (by omega)] at h
    simp only [if_neg hpq]
    omega

#print axioms multisetMu_three
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- Sign-normalized gap recurrence, indexed first by repeated multiplicity. -/
def gapValue : ℕ → ℕ → ℤ
  | 0, _ => 1
  | 1, d => if d = 0 then 1 else 2
  | m + 2, d => gapValue (m + 1) (d + 1) +
      (if d = 0 then 0 else gapValue (m + 1) (d - 1)) -
      (if d = 1 then 0 else gapValue m d)
termination_by m d => m

lemma gapValue_step (m d : ℕ) : gapValue (m + 2) d = gapValue (m + 1) (d + 1) +
    (if d = 0 then 0 else gapValue (m + 1) (d - 1)) -
    (if d = 1 then 0 else gapValue m d) := by rw [gapValue]

lemma gapValue_shift (m d : ℕ) : gapValue (m + 1) (d + 2) = gapValue m (d + 1) + 1 := by
  induction m generalizing d with
  | zero => simp [gapValue]
  | succ m ih =>
    change gapValue (m + 2) (d + 2) = gapValue (m + 1) (d + 1) + 1
    rw [gapValue_step]
    simp only [show d + 2 ≠ 0 by omega, show d + 2 ≠ 1 by omega, if_false,
      show d + 2 - 1 = d + 1 by omega, show d + 2 + 1 = (d + 1) + 2 by omega]
    rw [ih (d + 1)]
    ring

theorem gapValue_zero_step_four (m : ℕ) :
    gapValue (m + 4) 0 = gapValue (m + 2) 0 + gapValue m 0 + 1 := by
  have h0 : gapValue (m + 4) 0 = gapValue (m + 3) 1 - gapValue (m + 2) 0 := by
    simpa [add_assoc] using gapValue_step (m + 2) 0
  have h1 : gapValue (m + 3) 1 = gapValue (m + 2) 2 + gapValue (m + 2) 0 := by
    simpa [add_assoc] using gapValue_step (m + 1) 1
  have h2 : gapValue (m + 2) 0 = gapValue (m + 1) 1 - gapValue m 0 := by
    simpa using gapValue_step m 0
  have h3 : gapValue (m + 2) 2 = gapValue (m + 1) 1 + 1 := by
    simpa [add_assoc] using gapValue_shift (m + 1) 0
  omega

theorem gapValue_zero_even (j : ℕ) : gapValue (2 * j) 0 = 2 * (Nat.fib (j + 1) : ℤ) - 1 := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [gapValue]
  | one => norm_num [gapValue]
  | more j h0 h1 =>
    rw [show 2 * (j + 2) = 2 * j + 4 by omega, gapValue_zero_step_four]
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, h0, h1]
    rw [show j + 2 + 1 = (j + 1) + 2 by omega, Nat.fib_add_two (n := j + 1)]
    push_cast
    ring

theorem gapValue_zero_odd (j : ℕ) : gapValue (2 * j + 1) 0 = (Nat.fib (j + 3) : ℤ) - 1 := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [gapValue]
  | one => norm_num [gapValue]
  | more j h0 h1 =>
    rw [show 2 * (j + 2) + 1 = (2 * j + 1) + 4 by omega, gapValue_zero_step_four]
    rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, h0, h1]
    rw [show j + 2 + 3 = (j + 3) + 2 by omega, Nat.fib_add_two (n := j + 3)]
    push_cast
    ring

#print axioms gapValue_zero_even
#print axioms gapValue_zero_odd
end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713
open Classical

theorem multisetMu_gap (r s d m : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    multisetMu ((r + d * s) ::ₘ r ::ₘ Multiset.replicate m s) =
      (-1 : ℤ) ^ (m + 1) * gapValue m d := by
  induction m using Nat.strong_induction_on generalizing r d with
  | h m ih =>
    have hp : 0 < r + d * s := by omega
    have hps : r + d * s ≠ s := marked_bump_ne_base hr hs hrs
    have heq : r + d * s = r ↔ d = 0 := by
      constructor
      · intro h
        nlinarith
      · rintro rfl
        simp
    cases m with
    | zero =>
      simpa [gapValue] using multisetMu_pair (r + d * s) r hp hr
    | succ n =>
      cases n with
      | zero =>
        simpa [gapValue, heq, hs.ne'] using multisetMu_three (r + d * s) r s hp hr hs hps hrs
      | succ m =>
        change multisetMu ((r + d * s) ::ₘ r ::ₘ Multiset.replicate (m + 2) s) =
          (-1 : ℤ) ^ (m + 2 + 1) * gapValue (m + 2) d
        have hgap : (r + d * s = r + s ∨ r = r + d * s + s) ↔ d = 1 := by
          constructor
          · rintro (h | h) <;> nlinarith
          · rintro rfl
            simp
        have hfirst : multisetMu ((r + d * s + s) ::ₘ r ::ₘ Multiset.replicate (m + 1) s) =
            (-1 : ℤ) ^ (m + 2) * gapValue (m + 1) (d + 1) := by
          rw [show r + d * s + s = r + (d + 1) * s by ring]
          exact ih (m + 1) (by omega) r (d + 1) hr hrs
        have hthird : multisetMu ((r + d * s + s) ::ₘ (r + s) ::ₘ Multiset.replicate m s) =
            (-1 : ℤ) ^ (m + 1) * gapValue m d := by
          rw [show r + d * s + s = (r + s) + d * s by ring]
          exact ih m (by omega) (r + s) d (by omega) (by omega)
        have hsecond : (if r + d * s = r then 0 else
            multisetMu ((r + d * s) ::ₘ (r + s) ::ₘ Multiset.replicate (m + 1) s)) =
            (if d = 0 then 0 else (-1 : ℤ) ^ (m + 2) * gapValue (m + 1) (d - 1)) := by
          simp only [heq]
          split_ifs with hd
          · rfl
          · have hd' : d - 1 + 1 = d := by omega
            have he : r + d * s = (r + s) + (d - 1) * s := by
              nlinarith
            rw [he]
            exact ih (m + 1) (by omega) (r + s) (d - 1) (by omega) (by omega)
        have hrec := two_exception_recurrence (r + d * s) r s m hp hr hs hps hrs
        rw [hfirst, hsecond, hthird] at hrec
        simp only [hgap] at hrec
        rw [hrec, gapValue_step]
        by_cases h0 : d = 0 <;> by_cases h1 : d = 1
        all_goals simp [h0, h1] <;> ring

def twoEqualPartition (r s m : ℕ) (hr : 0 < r) (hs : 0 < s) :
    IntegerPartitions (2 * r + m * s) :=
  ⟨r ::ₘ r ::ₘ Multiset.replicate m s, by simp; ring, by
    intro t ht
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at ht
    rcases ht with rfl | rfl | ⟨_, rfl⟩ <;> assumption⟩

theorem partition_mu_two_equal_even (r s j : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    partitionMu (2 * r + (2 * j) * s) (twoEqualPartition r s (2 * j) hr hs) =
      1 - 2 * (Nat.fib (j + 1) : ℤ) := by
  rw [partitionMu_eq_multisetMu]
  change multisetMu (r ::ₘ r ::ₘ Multiset.replicate (2 * j) s) = _
  have h := multisetMu_gap r s 0 (2 * j) hr hs hrs
  simp only [zero_mul, add_zero, gapValue_zero_even] at h
  rw [h]
  simp [pow_add, pow_mul] <;> ring

theorem partition_mu_two_equal_odd (r s j : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    partitionMu (2 * r + (2 * j + 1) * s) (twoEqualPartition r s (2 * j + 1) hr hs) =
      (Nat.fib (j + 3) : ℤ) - 1 := by
  rw [partitionMu_eq_multisetMu]
  change multisetMu (r ::ₘ r ::ₘ Multiset.replicate (2 * j + 1) s) = _
  have h := multisetMu_gap r s 0 (2 * j + 1) hr hs hrs
  simp only [zero_mul, add_zero, gapValue_zero_odd] at h
  rw [h]
  simp [pow_add, pow_mul]

end OMA.S_oeis_a369713
#print axioms OMA.S_oeis_a369713.partition_mu_two_equal_even
#print axioms OMA.S_oeis_a369713.partition_mu_two_equal_odd

namespace OMA.S_oeis_a369713.Walk
open Classical

/-- A step lists the selected part values in decreasing order, retaining multiplicities. -/
def Allowed (e : List ℕ) : Prop := ∀ a ∈ e, ∀ b ∈ e, a + 1 ≠ b

def GoodStep (e : List ℕ) : Prop := e ≠ [] ∧ e.Pairwise (fun a b => b ≤ a) ∧ Allowed e

def Good (w : List (List ℕ)) : Prop := ∀ e ∈ w, GoodStep e

def CanMerge (a : ℕ) (e : List ℕ) : Prop := (∀ b ∈ e, b ≤ a) ∧ Allowed (a :: e)

noncomputable def toggle : List (List ℕ) → List (List ℕ)
  | [] => []
  | [] :: w => [] :: toggle w
  | (a :: b :: e) :: w => [a] :: (b :: e) :: w
  | [a] :: [] => [[a]]
  | [a] :: e :: w => if CanMerge a e then (a :: e) :: w else [a] :: toggle (e :: w)

lemma allowed_sublist {e f : List ℕ} (h : Allowed e) (hf : f.Sublist e) : Allowed f := by
  intro a ha b hb
  exact h a (hf.subset ha) b (hf.subset hb)

lemma good_tail {e : List ℕ} {w : List (List ℕ)} (h : Good (e :: w)) : Good w :=
  fun f hf => h f (by simp [hf])

lemma allowed_singleton (a : ℕ) : Allowed [a] := by
  intro b hb c hc
  simp only [List.mem_singleton] at hb hc
  subst b
  subst c
  omega

lemma good_singleton (a : ℕ) : GoodStep [a] := ⟨by simp, by simp, allowed_singleton a⟩

lemma canMerge_of_good {a : ℕ} {e : List ℕ} (h : GoodStep (a :: e)) : CanMerge a e :=
  ⟨(List.pairwise_cons.mp h.2.1).1, h.2.2⟩

lemma good_of_canMerge {a : ℕ} {e : List ℕ} (h : GoodStep e) (hm : CanMerge a e) :
    GoodStep (a :: e) := ⟨by simp, List.pairwise_cons.mpr ⟨hm.1, h.2.1⟩, hm.2⟩

/-- The interference lemma: testing the largest selected value suffices. -/
lemma canMerge_of_head {a b : ℕ} {e : List ℕ} (h : GoodStep (b :: e))
    (hm : CanMerge a [b]) : CanMerge a (b :: e) := by
  have hb : b ≤ a := hm.1 b (by simp)
  have hba : b + 1 ≠ a := hm.2 b (by simp) a (by simp)
  have htop : ∀ c ∈ b :: e, c ≤ b := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · exact (List.pairwise_cons.mp h.2.1).1 c hc
  refine ⟨fun c hc => (htop c hc).trans hb, ?_⟩
  intro u hu v hv
  rcases List.mem_cons.mp hu with hua | hu
  · have hvle : v ≤ a := by
      rcases List.mem_cons.mp hv with hva | hv
      · omega
      · exact (htop v hv).trans hb
    omega
  · rcases List.mem_cons.mp hv with hva | hv
    · intro he
      have hub := htop u hu
      have hubne : u + 1 ≠ b := h.2.2 u hu b (by simp)
      omega
    · exact h.2.2 u hu v hv

lemma canMerge_head {a b : ℕ} {e : List ℕ} (hm : CanMerge a (b :: e)) : CanMerge a [b] := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have he : c = b := by simpa using hc
    exact he ▸ hm.1 b (by simp)
  · exact allowed_sublist hm.2 (by simp)

lemma toggle_good (w : List (List ℕ)) (h : Good w) : Good (toggle w) := by
  induction w using toggle.induct with
  | case1 => simp [toggle, Good]
  | case2 w ih => exact False.elim ((h [] (by simp)).1 rfl)
  | case3 a b e w =>
    have he := h (a :: b :: e) (by simp)
    have ht : GoodStep (b :: e) := ⟨by simp, (List.pairwise_cons.mp he.2.1).2,
      allowed_sublist he.2.2 (List.sublist_cons_self _ _)⟩
    intro f hf
    simp only [toggle, List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact good_singleton a
    · exact ht
    · exact h f (by simp [hf])
  | case4 a => simpa only [toggle] using h
  | case5 a e w hm =>
    have he := h e (by simp)
    intro f hf
    simp only [toggle, if_pos hm, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact good_of_canMerge he hm
    · exact h f (by simp [hf])
  | case6 a e w hm ih =>
    have hh := ih (good_tail h)
    intro f hf
    simp only [toggle, if_neg hm, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact good_singleton a
    · exact hh f hf

/-- A forbidden join at the preceding step stays forbidden after toggling the suffix. -/
lemma toggle_barrier (a : ℕ) (e : List ℕ) (w : List (List ℕ))
    (h : Good (e :: w)) (hn : ¬ CanMerge a e) :
    ∃ f v, toggle (e :: w) = f :: v ∧ ¬ CanMerge a f := by
  cases e with
  | nil => exact False.elim ((h [] (by simp)).1 rfl)
  | cons b e =>
    cases e with
    | nil =>
      cases w with
      | nil => exact ⟨[b], [], rfl, hn⟩
      | cons f w =>
        by_cases hm : CanMerge b f
        · refine ⟨b :: f, w, ?_, fun hh => hn (canMerge_head hh)⟩
          simp [toggle, hm]
        · refine ⟨[b], toggle (f :: w), ?_, hn⟩
          simp [toggle, hm]
    | cons c e =>
      refine ⟨[b], (c :: e) :: w, rfl, ?_⟩
      intro hm
      exact hn (canMerge_of_head (h _ (by simp)) hm)

theorem toggle_involutive (w : List (List ℕ)) (h : Good w) : toggle (toggle w) = w := by
  induction w using toggle.induct with
  | case1 => rfl
  | case2 w ih => exact False.elim ((h [] (by simp)).1 rfl)
  | case3 a b e w =>
    have hm := canMerge_of_good (h (a :: b :: e) (by simp))
    simp [toggle, hm]
  | case4 a => rfl
  | case5 a e w hm =>
    cases e with
    | nil => exact False.elim ((h [] (by simp)).1 rfl)
    | cons b e => simp [toggle, hm]
  | case6 a e w hm ih =>
    have ht := good_tail h
    obtain ⟨f, v, he, hn⟩ := toggle_barrier a e w ht hm
    have hi := ih ht
    rw [toggle, if_neg hm, he]
    rw [toggle, if_neg hn, ← he, hi]

lemma toggle_length (w : List (List ℕ)) (h : Good w) :
    toggle w = w ∨ (toggle w).length + 1 = w.length ∨ w.length + 1 = (toggle w).length := by
  induction w using toggle.induct with
  | case1 => exact Or.inl rfl
  | case2 w ih => exact False.elim ((h [] (by simp)).1 rfl)
  | case3 a b e w => right; right; simp [toggle]
  | case4 a => exact Or.inl rfl
  | case5 a e w hm => right; left; simp [toggle, hm]
  | case6 a e w hm ih =>
    rcases ih (good_tail h) with he | he | he
    · left; simp [toggle, hm, he]
    · right; left
      simp only [toggle, if_neg hm, List.length_cons]
      simp only [List.length_cons] at he
      omega
    · right; right
      simp only [toggle, if_neg hm, List.length_cons]
      simp only [List.length_cons] at he
      omega

theorem toggle_sign_reversing (w : List (List ℕ)) (h : Good w) (hne : toggle w ≠ w) :
    (-1 : ℤ) ^ (toggle w).length = -((-1 : ℤ) ^ w.length) := by
  rcases toggle_length w h with he | he | he
  · exact False.elim (hne he)
  · rw [← he, pow_succ]
    ring
  · rw [← he, pow_succ]
    ring

#print axioms toggle_involutive
#print axioms toggle_sign_reversing
end OMA.S_oeis_a369713.Walk

namespace OMA.S_oeis_a369713.Walk
open Classical

/-- Apply one simultaneous unit bump to a multiset of natural parts. -/
def bump (y : Multiset ℕ) (e : List ℕ) : Multiset ℕ :=
  y - (e : Multiset ℕ) + (e : Multiset ℕ).map Nat.succ

def Valid : Multiset ℕ → List (List ℕ) → Prop
  | _, [] => True
  | y, e :: w => (e : Multiset ℕ) ≤ y ∧ GoodStep e ∧ Valid (bump y e) w

def finish : Multiset ℕ → List (List ℕ) → Multiset ℕ
  | y, [] => y
  | y, e :: w => finish (bump y e) w

lemma valid_good {y : Multiset ℕ} {w : List (List ℕ)} (h : Valid y w) : Good w := by
  induction w generalizing y with
  | nil => simp [Good]
  | cons e w ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.2.1
    · exact ih h.2.2 f hf

lemma split_valid {y : Multiset ℕ} (a : ℕ) (e : List ℕ)
    (h : ((a :: e : List ℕ) : Multiset ℕ) ≤ y) :
    ([a] : Multiset ℕ) ≤ y ∧ (e : Multiset ℕ) ≤ bump y [a] ∧
      bump (bump y [a]) e = bump y (a :: e) := by
  obtain ⟨z, rfl⟩ := exists_add_of_le h
  have hy : ((a :: e : List ℕ) : Multiset ℕ) + z = {a} + ((e : Multiset ℕ) + z) := by
    simp [← Multiset.cons_coe, Multiset.singleton_add]
  rw [hy]
  simp only [bump, ← Multiset.cons_coe, Multiset.coe_singleton, Multiset.coe_nil, Multiset.cons_zero,
    add_tsub_cancel_left, Multiset.map_singleton]
  constructor
  · exact le_add_right le_rfl
  constructor
  · exact le_add_right (le_add_right le_rfl)
  · change (((e : Multiset ℕ) + z + {a + 1}) - (e : Multiset ℕ)) +
        (e : Multiset ℕ).map Nat.succ =
        ({a} + ((e : Multiset ℕ) + z) - ({a} + (e : Multiset ℕ))) +
          ({a + 1} + (e : Multiset ℕ).map Nat.succ)
    have hL : ((e : Multiset ℕ) + z + {a + 1}) - (e : Multiset ℕ) = z + {a + 1} := by
      rw [add_assoc, add_tsub_cancel_left]
    have hR : ({a} + ((e : Multiset ℕ) + z) - ({a} + (e : Multiset ℕ))) = z := by
      rw [← add_assoc, add_tsub_cancel_left]
    rw [hL, hR]
    ac_rfl

lemma merge_valid {y : Multiset ℕ} (a : ℕ) (e : List ℕ)
    (ha : ([a] : Multiset ℕ) ≤ y) (he : (e : Multiset ℕ) ≤ bump y [a])
    (hm : CanMerge a e) : ((a :: e : List ℕ) : Multiset ℕ) ≤ y ∧
      bump y (a :: e) = bump (bump y [a]) e := by
  have hamem : a ∈ y := Multiset.mem_of_le ha (by simp)
  obtain ⟨z, rfl⟩ := Multiset.exists_cons_of_mem hamem
  have he' : (e : Multiset ℕ) ≤ z := by
    apply Multiset.le_iff_count.mpr
    intro b
    by_cases hb : b = a + 1
    · have hnot : b ∉ e := by intro hh; have := hm.1 b hh; omega
      simp [hnot]
    · have hh := Multiset.count_le_of_le b he
      simpa [bump, Multiset.count_cons, hb, Ne.symm hb] using hh
  have hcombined : ((a :: e : List ℕ) : Multiset ℕ) ≤ a ::ₘ z := Multiset.cons_le_cons a he'
  exact ⟨hcombined, (split_valid a e hcombined).2.2.symm⟩

theorem toggle_valid_finish (w : List (List ℕ)) (y : Multiset ℕ) (h : Valid y w) :
    Valid y (toggle w) ∧ finish y (toggle w) = finish y w := by
  induction w using toggle.induct generalizing y with
  | case1 => exact ⟨trivial, rfl⟩
  | case2 w ih => exact False.elim (h.2.1.1 rfl)
  | case3 a b e w =>
    have hs := split_valid a (b :: e) h.1
    have hg := h.2.1
    have ht : GoodStep (b :: e) := ⟨by simp, (List.pairwise_cons.mp hg.2.1).2,
      allowed_sublist hg.2.2 (List.sublist_cons_self _ _)⟩
    constructor
    · change ([a] : Multiset ℕ) ≤ y ∧ GoodStep [a] ∧
        (b :: e : Multiset ℕ) ≤ bump y [a] ∧ GoodStep (b :: e) ∧ Valid (bump (bump y [a]) (b :: e)) w
      exact ⟨hs.1, good_singleton a, hs.2.1, ht, hs.2.2.symm ▸ h.2.2⟩
    · change finish (bump (bump y [a]) (b :: e)) w = finish (bump y (a :: b :: e)) w
      rw [hs.2.2]
  | case4 a => exact ⟨h, rfl⟩
  | case5 a e w hm =>
    have hs := merge_valid a e h.1 h.2.2.1 hm
    constructor
    · rw [toggle, if_pos hm]
      exact ⟨hs.1, good_of_canMerge h.2.2.2.1 hm, hs.2.symm ▸ h.2.2.2.2⟩
    · rw [toggle, if_pos hm]
      change finish (bump y (a :: e)) w = finish (bump (bump y [a]) e) w
      rw [hs.2]
  | case6 a e w hm ih =>
    obtain ⟨hv, hf⟩ := ih (bump y [a]) h.2.2
    rw [toggle, if_neg hm]
    exact ⟨⟨h.1, h.2.1, hv⟩, hf⟩

theorem valid_walk_involution (y : Multiset ℕ) (w : List (List ℕ)) (h : Valid y w) :
    Valid y (toggle w) ∧ finish y (toggle w) = finish y w ∧ toggle (toggle w) = w ∧
    (toggle w ≠ w → (-1 : ℤ) ^ (toggle w).length = -((-1 : ℤ) ^ w.length)) := by
  have ht := toggle_valid_finish w y h
  exact ⟨ht.1, ht.2, toggle_involutive w (valid_good h), toggle_sign_reversing w (valid_good h)⟩

#print axioms valid_walk_involution
end OMA.S_oeis_a369713.Walk

namespace OMA.S_oeis_a369713.Walk
open Classical

def Next (last : Option ℕ) (v : ℕ) : Prop :=
  match last with
  | none => True
  | some a => a < v ∨ v + 1 = a

noncomputable def moves (y : Multiset ℕ) (last : Option ℕ) : Finset ℕ :=
  y.toFinset.filter (Next last)

noncomputable def upperValues (y : Multiset ℕ) (last : Option ℕ) : Finset ℕ :=
  match last with
  | none => y.toFinset
  | some a => y.toFinset.filter (fun v => a < v)

noncomputable def potential (y : Multiset ℕ) (last : Option ℕ) : ℕ := (upperValues y last).card

noncomputable def fixedWords (y : Multiset ℕ) (last : Option ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | h + 1 => (moves y last).biUnion (fun v => (fixedWords (bump y [v]) (some v) h).image (List.cons v))

noncomputable def walkConstant (x : ℝ) : ℝ := 1 + 1 / (x - 1) + x ^ 2

lemma upper_after_bump_subset (y : Multiset ℕ) (v : ℕ) :
    upperValues (bump y [v]) (some v) ⊆ insert (v + 1) (upperValues y (some v)) := by
  classical
  intro a ha
  obtain ⟨ha, hva⟩ := Finset.mem_filter.mp ha
  have hm : a ∈ bump y [v] := Multiset.mem_toFinset.mp ha
  simp only [bump, Multiset.coe_singleton, Multiset.map_singleton, Multiset.mem_add,
    Multiset.mem_singleton] at hm
  rcases hm with hm | he
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_of_le (tsub_le_self) hm), hva⟩
  · exact Finset.mem_insert.mpr (Or.inl he)

lemma potential_after_bump_le (y : Multiset ℕ) (v : ℕ) :
    potential (bump y [v]) (some v) ≤ (upperValues y (some v)).card + 1 :=
  (Finset.card_le_card (upper_after_bump_subset y v)).trans (Finset.card_insert_le _ _)

lemma upper_rank_eq {y : Multiset ℕ} {last : Option ℕ} {v : ℕ} (hv : v ∈ upperValues y last) :
    upperValues y (some v) = (upperValues y last).filter (fun a => v < a) := by
  classical
  ext a
  cases last with
  | none => simp [upperValues]
  | some b =>
    have hb : b < v := (Finset.mem_filter.mp hv).2
    simp only [upperValues, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hva⟩
      exact ⟨⟨hy, hb.trans hva⟩, hva⟩
    · rintro ⟨⟨hy, _⟩, hva⟩
      exact ⟨hy, hva⟩

lemma descent_potential_le {y : Multiset ℕ} {a v : ℕ} (hv : v + 1 = a) :
    potential (bump y [v]) (some v) ≤ potential y (some a) + 2 := by
  classical
  have hsub : upperValues y (some v) ⊆ insert a (upperValues y (some a)) := by
    intro b hb
    obtain ⟨hby, hvb⟩ := Finset.mem_filter.mp hb
    by_cases hba : b = a
    · exact Finset.mem_insert.mpr (Or.inl hba)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hby, by omega⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_insert_le a (upperValues y (some a)))
  have hh' := potential_after_bump_le y v
  unfold potential at *
  omega

lemma rank_power_sum (S : Finset ℕ) (x : ℝ) :
    (x - 1) * (∑ v ∈ S, x ^ ((S.filter (fun a => v < a)).card + 1)) = x * (x ^ S.card - 1) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha : a ∉ S := by intro ha; have := hmax a ha; omega
    have htop : (insert a S).filter (fun b => a < b) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | hb, hab⟩
      · omega
      · have := hmax b hb; omega
    have hrank (v : ℕ) (hv : v ∈ S) :
        ((insert a S).filter (fun b => v < b)).card = (S.filter (fun b => v < b)).card + 1 := by
      rw [Finset.filter_insert]
      simp [hmax v hv, ha]
    rw [Finset.sum_insert ha, htop, Finset.card_empty, Finset.card_insert_of_notMem ha]
    have he : (∑ v ∈ S, x ^ (((insert a S).filter (fun b => v < b)).card + 1)) =
        x * ∑ v ∈ S, x ^ ((S.filter (fun b => v < b)).card + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [hrank v hv, pow_succ]
      ring
    rw [he]
    simp only [pow_zero, one_mul, pow_succ]
    simp only [pow_succ] at ih
    linear_combination x * ih

lemma rank_power_sum_le (S : Finset ℕ) {x : ℝ} (hx : 1 < x) :
    (∑ v ∈ S, x ^ ((S.filter (fun a => v < a)).card + 1)) ≤
      (1 + 1 / (x - 1)) * x ^ S.card := by
  classical
  have he := rank_power_sum S x
  have hxpos : 0 < x - 1 := by linarith
  apply (mul_le_mul_iff_right₀ hxpos).mp
  have hc : (x - 1) * (1 + 1 / (x - 1)) = x := by field_simp [ne_of_gt hxpos]; ring
  rw [← mul_assoc, hc, he]
  nlinarith

#print axioms rank_power_sum_le
end OMA.S_oeis_a369713.Walk

namespace OMA.S_oeis_a369713.Walk
open Classical

lemma weighted_moves_le (y : Multiset ℕ) (last : Option ℕ) {x : ℝ} (hx : 1 < x) :
    (∑ v ∈ moves y last, x ^ potential (bump y [v]) (some v)) ≤
      walkConstant x * x ^ potential y last := by
  have hx0 : 0 ≤ x := by linarith
  have hup : (∑ v ∈ upperValues y last, x ^ potential (bump y [v]) (some v)) ≤
      (1 + 1 / (x - 1)) * x ^ potential y last := by
    calc
      _ ≤ ∑ v ∈ upperValues y last, x ^ (((upperValues y last).filter (fun a => v < a)).card + 1) := by
        apply Finset.sum_le_sum
        intro v hv
        apply pow_le_pow_right₀ hx.le
        rw [← upper_rank_eq hv]
        exact potential_after_bump_le y v
      _ ≤ _ := rank_power_sum_le _ hx
  cases last with
  | none =>
    have he : moves y none = upperValues y none := by ext v; simp [moves, upperValues, Next]
    rw [he]
    have hp : 0 ≤ x ^ potential y none := pow_nonneg hx0 _
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    unfold walkConstant
    nlinarith
  | some a =>
    let D := y.toFinset.filter (fun v => v + 1 = a)
    have hD : D.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro v hv w hw
      have h1 := (Finset.mem_filter.mp hv).2
      have h2 := (Finset.mem_filter.mp hw).2
      omega
    have hd : (∑ v ∈ D, x ^ potential (bump y [v]) (some v)) ≤ x ^ (potential y (some a) + 2) := by
      calc
        _ ≤ ∑ _v ∈ D, x ^ (potential y (some a) + 2) := by
          apply Finset.sum_le_sum
          intro v hv
          exact pow_le_pow_right₀ hx.le (descent_potential_le (Finset.mem_filter.mp hv).2)
        _ ≤ _ := by
          have hc : (D.card : ℝ) ≤ 1 := by exact_mod_cast hD
          simpa using mul_le_of_le_one_left (pow_nonneg hx0 (potential y (some a) + 2)) hc
    have he : moves y (some a) = upperValues y (some a) ∪ D := by
      ext v
      simp [moves, upperValues, Next, D]
      tauto
    have hu : (∑ v ∈ moves y (some a), x ^ potential (bump y [v]) (some v)) ≤
        (∑ v ∈ upperValues y (some a), x ^ potential (bump y [v]) (some v)) +
        (∑ v ∈ D, x ^ potential (bump y [v]) (some v)) := by
      rw [he]
      have h := Finset.sum_union_inter (s₁ := upperValues y (some a)) (s₂ := D)
        (f := fun v => x ^ potential (bump y [v]) (some v))
      have hn : 0 ≤ ∑ v ∈ upperValues y (some a) ∩ D, x ^ potential (bump y [v]) (some v) :=
        Finset.sum_nonneg (fun v _ => pow_nonneg hx0 _)
      linarith
    have hh := hu.trans (add_le_add hup hd)
    rw [pow_add] at hh
    unfold walkConstant
    nlinarith

lemma fixedWords_card_step_le (y : Multiset ℕ) (last : Option ℕ) (h : ℕ) :
    (fixedWords y last (h + 1)).card ≤
      ∑ v ∈ moves y last, (fixedWords (bump y [v]) (some v) h).card := by
  conv => lhs; rw [fixedWords]
  exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun v _ => Finset.card_image_le))

theorem fixedWords_card_bound (y : Multiset ℕ) (last : Option ℕ) (h : ℕ)
    (x : ℝ) (hx : 1 < x) :
    ((fixedWords y last h).card : ℝ) ≤ x ^ potential y last * walkConstant x ^ h := by
  have hx0 : 0 ≤ x := by linarith
  have hC : 0 ≤ walkConstant x := by
    have hm : 0 < x - 1 := by linarith
    unfold walkConstant
    positivity
  induction h generalizing y last with
  | zero => simpa [fixedWords] using (one_le_pow₀ hx.le : (1 : ℝ) ≤ x ^ potential y last)
  | succ h ih =>
    have hc : ((fixedWords y last (h + 1)).card : ℝ) ≤
        ∑ v ∈ moves y last, ((fixedWords (bump y [v]) (some v) h).card : ℝ) := by
      exact_mod_cast fixedWords_card_step_le y last h
    calc
      _ ≤ _ := hc
      _ ≤ ∑ v ∈ moves y last, x ^ potential (bump y [v]) (some v) * walkConstant x ^ h :=
        Finset.sum_le_sum (fun v _ => ih (bump y [v]) (some v))
      _ = (∑ v ∈ moves y last, x ^ potential (bump y [v]) (some v)) * walkConstant x ^ h :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (walkConstant x * x ^ potential y last) * walkConstant x ^ h :=
        mul_le_mul_of_nonneg_right (weighted_moves_le y last hx) (pow_nonneg hC h)
      _ = _ := by rw [pow_succ]; ring

theorem fixed_walk_count_bound (y : Multiset ℕ) (h : ℕ) (x : ℝ) (hx : 1 < x) :
    ((fixedWords y none h).card : ℝ) ≤ x ^ y.toFinset.card * (1 + 1 / (x - 1) + x ^ 2) ^ h := by
  simpa [potential, upperValues, walkConstant] using fixedWords_card_bound y none h x hx

#print axioms fixed_walk_count_bound
end OMA.S_oeis_a369713.Walk

namespace OMA.S_oeis_a369713.Walk
open Classical

def Reduced : List (List ℕ) → Prop
  | [] => True
  | [a] :: w => Reduced w ∧ (match w with | [] => True | e :: _ => ¬ CanMerge a e)
  | _ => False

def WordCondition : Option ℕ → List ℕ → Prop
  | _, [] => True
  | last, a :: w => Next last a ∧ WordCondition (some a) w

def singletons (w : List ℕ) : List (List ℕ) := w.map (fun a => [a])

lemma canMerge_singleton_iff (a b : ℕ) : CanMerge a [b] ↔ ¬ Next (some a) b := by
  constructor
  · intro h hn
    have hle := h.1 b (by simp)
    have hne := h.2 b (by simp) a (by simp)
    rcases hn with hn | hn <;> omega
  · intro h
    have hb : b ≤ a := by by_contra hh; exact h (Or.inl (by omega))
    have hba : b + 1 ≠ a := fun he => h (Or.inr he)
    refine ⟨?_, ?_⟩
    · intro c hc
      have he : c = b := by simpa using hc
      omega
    · intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> omega

theorem toggle_fixed_iff_reduced (w : List (List ℕ)) (h : Good w) : toggle w = w ↔ Reduced w := by
  induction w using toggle.induct with
  | case1 => simp [toggle, Reduced]
  | case2 w ih => exact False.elim ((h [] (by simp)).1 rfl)
  | case3 a b e w => simp [toggle, Reduced]
  | case4 a => simp [toggle, Reduced]
  | case5 a e w hm =>
    cases e with
    | nil => exact False.elim ((h [] (by simp)).1 rfl)
    | cons b e => simp [toggle, Reduced, hm]
  | case6 a e w hm ih =>
    simpa only [toggle, if_neg hm, List.cons.injEq, true_and, Reduced,
      hm, if_false, not_false_eq_true, and_true] using ih (good_tail h)

lemma reduced_singletons (w : List ℕ) : Reduced (singletons w) ↔ WordCondition none w := by
  induction w with
  | nil => simp [singletons, Reduced, WordCondition]
  | cons a w ih =>
    cases w with
    | nil => simp [singletons, Reduced, WordCondition, Next]
    | cons b w =>
      change (Reduced (singletons (b :: w)) ∧ ¬ CanMerge a [b]) ↔ _
      rw [ih, canMerge_singleton_iff, not_not]
      simp only [WordCondition, Next]
      tauto

lemma reduced_is_singletons (w : List (List ℕ)) (h : Reduced w) : ∃ v, w = singletons v := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons e w ih =>
    cases e with
    | nil => exact False.elim h
    | cons a e =>
      cases e with
      | nil =>
        obtain ⟨v, hv⟩ := ih h.1
        exact ⟨a :: v, congrArg (List.cons [a]) hv⟩
      | cons b e => exact False.elim h

theorem fixed_walk_word_iff (y : Multiset ℕ) (w : List (List ℕ)) (h : Valid y w) :
    toggle w = w ↔ ∃ v : List ℕ, w = singletons v ∧ WordCondition none v := by
  rw [toggle_fixed_iff_reduced w (valid_good h)]
  constructor
  · intro hr
    obtain ⟨v, hv⟩ := reduced_is_singletons w hr
    exact ⟨v, hv, (reduced_singletons v).mp (hv ▸ hr)⟩
  · rintro ⟨v, rfl, hv⟩
    exact (reduced_singletons v).mpr hv

lemma mem_fixedWords (y : Multiset ℕ) (last : Option ℕ) (h : ℕ) (v : List ℕ) :
    v ∈ fixedWords y last h ↔ v.length = h ∧ Valid y (singletons v) ∧ WordCondition last v := by
  induction h generalizing y last v with
  | zero =>
    simp only [fixedWords, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, trivial, trivial⟩
    · rintro ⟨hv, _⟩
      exact List.length_eq_zero_iff.mp hv
  | succ h ih =>
    cases v with
    | nil => simp [fixedWords, List.length, singletons]
    | cons a v =>
      simp only [fixedWords, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨b, hb, u, hu, he⟩
        obtain ⟨hba, huv⟩ := List.cons.inj he
        subst b
        subst u
        obtain ⟨hlen, hv, hw⟩ := (ih _ _ _).mp hu
        obtain ⟨ha, hnext⟩ := Finset.mem_filter.mp hb
        have hamem := Multiset.mem_toFinset.mp ha
        refine ⟨by simp [hlen], ?_, hnext, hw⟩
        exact ⟨by simpa using hamem, good_singleton a, hv⟩
      · rintro ⟨hlen, hv, hw⟩
        refine ⟨a, ?_, v, ?_, rfl⟩
        · exact Finset.mem_filter.mpr ⟨by simpa using hv.1, hw.1⟩
        · apply (ih _ _ _).mpr
          exact ⟨by simpa using hlen, hv.2.2, hw.2⟩

theorem fixed_walk_enumeration (y : Multiset ℕ) (w : List (List ℕ)) (h : Valid y w) :
    toggle w = w ↔ ∃ v ∈ fixedWords y none w.length, w = singletons v := by
  rw [fixed_walk_word_iff y w h]
  constructor
  · rintro ⟨v, hv, hw⟩
    refine ⟨v, (mem_fixedWords y none w.length v).mpr ⟨?_, hv ▸ h, hw⟩, hv⟩
    simp [hv, singletons]
  · rintro ⟨v, hv, hw⟩
    exact ⟨v, hw, ((mem_fixedWords y none w.length v).mp hv).2.2⟩

#print axioms fixed_walk_enumeration
end OMA.S_oeis_a369713.Walk

namespace OMA.S_oeis_a369713.Walk
open Classical

lemma map_succ_sum (e : List ℕ) : ((e : Multiset ℕ).map Nat.succ).sum = (e : Multiset ℕ).sum + e.length := by
  induction e with
  | nil => simp
  | cons a e ih =>
    simp only [← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons, List.length_cons]
    omega

lemma bump_sum {y : Multiset ℕ} (e : List ℕ) (he : (e : Multiset ℕ) ≤ y) :
    (bump y e).sum = y.sum + e.length := by
  obtain ⟨z, rfl⟩ := exists_add_of_le he
  simp only [bump, add_tsub_cancel_left, Multiset.sum_add, map_succ_sum]
  omega

lemma finish_sum {y : Multiset ℕ} {w : List (List ℕ)} (h : Valid y w) :
    (finish y w).sum = y.sum + (w.map List.length).sum := by
  induction w generalizing y with
  | nil => simp [finish]
  | cons e w ih =>
    change (finish (bump y e) w).sum = _
    rw [ih h.2.2, bump_sum e h.1]
    simp
    omega

lemma singletons_sum_length (v : List ℕ) : ((singletons v).map List.length).sum = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change 1 + ((singletons v).map List.length).sum = v.length + 1
    rw [ih]
    omega

noncomputable def fixedWalks (y : Multiset ℕ) (h : ℕ) : Finset (List (List ℕ)) :=
  (fixedWords y none h).image singletons

/-- This finite set contains exactly the fixed allowed walks with total size increment h. -/
theorem mem_fixedWalks (y : Multiset ℕ) (h : ℕ) (w : List (List ℕ)) :
    w ∈ fixedWalks y h ↔ Valid y w ∧ toggle w = w ∧ (finish y w).sum = y.sum + h := by
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hlen, hvalid, hword⟩ := (mem_fixedWords y none h v).mp hv
    refine ⟨hvalid, ?_, ?_⟩
    · exact (toggle_fixed_iff_reduced _ (valid_good hvalid)).mpr ((reduced_singletons v).mpr hword)
    · rw [finish_sum hvalid, singletons_sum_length, hlen]
  · rintro ⟨hvalid, hfixed, hmass⟩
    obtain ⟨v, he, hword⟩ := (fixed_walk_word_iff y w hvalid).mp hfixed
    have hv : Valid y (singletons v) := he ▸ hvalid
    have hlen : v.length = h := by
      rw [he, finish_sum hv, singletons_sum_length] at hmass
      omega
    exact Finset.mem_image.mpr ⟨v, (mem_fixedWords y none h v).mpr ⟨hlen, hv, hword⟩, he.symm⟩

/-- The requested combinatorial bound, for multisets of naturals and every x > 1. -/
theorem fixed_walk_mass_count_bound (y : Multiset ℕ) (h : ℕ) (x : ℝ) (hx : 1 < x) :
    ((fixedWalks y h).card : ℝ) ≤ x ^ y.toFinset.card * (1 + 1 / (x - 1) + x ^ 2) ^ h := by
  have hc : (fixedWalks y h).card ≤ (fixedWords y none h).card := Finset.card_image_le
  have hcr : ((fixedWalks y h).card : ℝ) ≤ ((fixedWords y none h).card : ℝ) := by exact_mod_cast hc
  exact hcr.trans (fixed_walk_count_bound y h x hx)

lemma canonical_step_exists (e : Multiset ℕ) (hne : e ≠ 0)
    (ha : ∀ a ∈ e, ∀ b ∈ e, a + 1 ≠ b) :
    ∃ l : List ℕ, GoodStep l ∧ (l : Multiset ℕ) = e := by
  let l := e.sort (fun a b => b ≤ a)
  have he : (l : Multiset ℕ) = e := Multiset.sort_eq _ _
  refine ⟨l, ⟨?_, Multiset.pairwise_sort _ _, ?_⟩, he⟩
  · intro hl
    have hh := congrArg (fun v : List ℕ => (v : Multiset ℕ)) hl
    exact hne (he.symm.trans hh)
  · intro a ha' b hb'
    apply ha a _ b _
    · simpa [l] using ha'
    · simpa [l] using hb'

lemma canonical_step_unique {e f : List ℕ} (he : GoodStep e) (hf : GoodStep f)
    (h : (e : Multiset ℕ) = (f : Multiset ℕ)) : e = f :=
  (Multiset.coe_eq_coe.mp h).eq_of_pairwise' he.2.1 hf.2.1

end OMA.S_oeis_a369713.Walk
#print axioms OMA.S_oeis_a369713.Walk.valid_walk_involution
#print axioms OMA.S_oeis_a369713.Walk.mem_fixedWalks
#print axioms OMA.S_oeis_a369713.Walk.fixed_walk_mass_count_bound

#print axioms OMA.S_oeis_a369713.a_le_partitionMass
#print axioms OMA.S_oeis_a369713.partition_two_size_cancellation
#print axioms OMA.S_oeis_a369713.partition_mu_two_equal_even
#print axioms OMA.S_oeis_a369713.partition_mu_two_equal_odd
