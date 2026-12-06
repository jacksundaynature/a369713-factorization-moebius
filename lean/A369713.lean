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
