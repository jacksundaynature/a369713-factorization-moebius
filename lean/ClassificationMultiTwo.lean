import ClassificationMultiB3

/-!
# Classification `(B)` with at most two different blocks

Part 1: the argument of the last element (`good_last`). If every partition with as many groups as
`A` whose value differs from the value of `A` is good, and every partition with the value of `A`
has the renamed sums of `A`, then `A` is good: the image `Φ (upMap x A)` is the value of a renamed
partition, which by injectivity of `Φ` must have the value of `A`.

Part 2: `(B)` above an atom (`good_above`, `good_via`), the agreement at `[aa, 1̂]`
(`agree_aa`, by two mixed merges; `agree_cnt`, by multiplicity), the exchange of `p, p` with
`q = p + p` (`swap_good`).

Part 3, `k ≥ 6`:
* `good_two_gen`: `x = {a^m, b^n}`, `m, n ≥ 2`, `b ≠ 2a`, `a ≠ 2b`.
* `good_double_gen`: `x = {p^m, q^n}`, `q = 2p`, `m, n ≥ 2`.
* `two_all`: both, with `(A)` in the form `HA2`.
* `good_one_gen`: `x = {a, b^n}`, `n ≥ 5`, `a ≠ 2b`.
* `good_one_double`: `x = {2c, c^n}`, `n ≥ 6`.
* `good_type1`: `x = {a^k}`, `k ≥ 8`; `good_type1_of` reduces `k ≥ 5` to `[aa, 1̂]`.

Hypotheses: `HA3`, `HA2` (a `TB` on `x` and one on `[ab, 1̂]` that agrees with it), `HA21` (a
`TB` for `{2c, c^n}`, `n ≥ 5`). For `b = 2a` the relation `π b = 2 π a` comes from the number of
covers (`hrel_m2`) or from `rel_eq3` on `[ab, 1̂]`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section two

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}


/-- The partition of the blocks with one group `{u, v}` and the other blocks alone. -/
def atomP {W : Multiset (Multiset α)} {u v : Multiset α} {R : Multiset (Multiset α)}
    (hW : W = u ::ₘ v ::ₘ R) : MultisetPartition W where
  blocks := (u ::ₘ {v}) ::ₘ R.map (fun r => {r})
  sum_blocks := by
    rw [hW, Multiset.sum_cons]
    have : (R.map (fun r => ({r} : Multiset (Multiset α)))).sum = R := by
      induction R using Multiset.induction_on <;> simp_all
    rw [this]; simp
  blocks_ne_zero := by
    intro G hG
    simp only [Multiset.mem_cons, Multiset.mem_map] at hG
    rcases hG with rfl | ⟨r, -, rfl⟩ <;> simp

/-- A partition with a group containing `u` and `v` is above `atomP`. -/
theorem atomP_le {W : Multiset (Multiset α)} {u v : Multiset α} {R : Multiset (Multiset α)}
    (hW : W = u ::ₘ v ::ₘ R) (A : MultisetPartition W) {G0 : Multiset (Multiset α)}
    (hG : u ::ₘ v ::ₘ G0 ∈ A.blocks) : atomP hW ≤ A := by
  obtain ⟨A1, hA1⟩ := Multiset.exists_cons_of_mem hG
  have hR : R = G0 + A1.sum := by
    have h := A.sum_blocks
    rw [hA1, Multiset.sum_cons, hW] at h
    simp only [Multiset.cons_add] at h
    exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h)).symm
  have e : ∀ S : Multiset (Multiset α), (S.map (fun r => ({r} : Multiset (Multiset α)))).sum = S := by
    intro S; induction S using Multiset.induction_on <;> simp_all
  refine ⟨((u ::ₘ {v}) ::ₘ G0.map (fun r => {r})) ::ₘ A1.map (fun H => H.map (fun r => {r})), ?_, ?_⟩
  · show _ = (u ::ₘ {v}) ::ₘ R.map (fun r => {r})
    rw [Multiset.sum_cons, psum_map_map, hR, Multiset.map_add, Multiset.cons_add]
  · rw [hA1, Multiset.map_cons, Multiset.sum_cons, e, Multiset.map_map]
    congr 1
    · simp
    · conv_rhs => rw [← Multiset.map_id A1]
      exact Multiset.map_congr rfl (fun H _ => e H)

/-- The groups `{p}`, `{q}`, `{p, p}` only. -/
def ZShape (p q : Multiset α) (S : Multiset (Multiset (Multiset α))) : Prop :=
  ∀ G ∈ S, G = {p} ∨ G = {q} ∨ G = p ::ₘ {p}

theorem zshape_cnt {p q : Multiset α} (hpq : p ≠ q) (hq : q = p + p)
    (S : Multiset (Multiset (Multiset α))) (hS : ZShape p q S) :
    S.sum.count p = S.count {p} + 2 * S.count (p ::ₘ {p}) ∧ S.sum.count q = S.count {q} ∧
      S.card = S.count {p} + S.count {q} + S.count (p ::ₘ {p}) ∧
      (S.map Multiset.sum).count p = S.count {p} ∧
      (S.map Multiset.sum).count q = S.count {q} + S.count (p ::ₘ {p}) ∧
      ∀ v ∈ S.map Multiset.sum, v = p ∨ v = q := by
  have n1 : ({p} : Multiset (Multiset α)) ≠ {q} := by
    intro h; exact hpq (Multiset.singleton_inj.mp h)
  have n2 : ({p} : Multiset (Multiset α)) ≠ p ::ₘ {p} := by
    intro h; have := congrArg Multiset.card h; simp at this
  have n3 : ({q} : Multiset (Multiset α)) ≠ p ::ₘ {p} := by
    intro h; have := congrArg Multiset.card h; simp at this
  induction S using Multiset.induction_on with
  | empty => simp
  | cons G S ih =>
    have hS' : ZShape p q S := fun H hH => hS H (Multiset.mem_cons_of_mem hH)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih hS'
    rcases hS G (Multiset.mem_cons_self _ _) with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Multiset.count_cons, Multiset.sum_cons, Multiset.count_add, n1, n2, n3,
          Ne.symm n1, Ne.symm n2, Ne.symm n3, hpq, Ne.symm hpq, ← hq] <;> (try omega) <;>
        exact fun a ha => e6 _ (Multiset.mem_map_of_mem _ ha)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Multiset.count_cons, Multiset.sum_cons, Multiset.count_add, n1, n2, n3,
          Ne.symm n1, Ne.symm n2, Ne.symm n3, hpq, Ne.symm hpq, ← hq] <;> (try omega) <;>
        exact fun a ha => e6 _ (Multiset.mem_map_of_mem _ ha)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Multiset.count_cons, Multiset.sum_cons, Multiset.count_add, n1, n2, n3,
          Ne.symm n1, Ne.symm n2, Ne.symm n3, hpq, Ne.symm hpq, ← hq] <;> (try omega) <;>
        exact fun a ha => e6 _ (Multiset.mem_map_of_mem _ ha)

theorem zshape_val {p q : Multiset α} (hpq : p ≠ q) (hq : q = p + p)
    {S T : Multiset (Multiset (Multiset α))} (hS : ZShape p q S) (hT : ZShape p q T)
    (hs : S.sum = T.sum) (hc : S.card = T.card) : S.map Multiset.sum = T.map Multiset.sum := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := zshape_cnt hpq hq S hS
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := zshape_cnt hpq hq T hT
  rw [hs] at a1 a2
  ext v
  by_cases vp : v = p
  · subst vp; omega
  by_cases vq : v = q
  · subst vq; omega
  rw [Multiset.count_eq_zero.mpr (fun h => (a6 v h).elim vp vq),
    Multiset.count_eq_zero.mpr (fun h => (b6 v h).elim vp vq)]

theorem group_shape {p q : Multiset α} (hp0 : p ≠ 0) (hq : q = p + p) {G : Multiset (Multiset α)}
    (hG : ∀ u ∈ G, u = p ∨ u = q) (hs : G.sum = p ∨ G.sum = q) :
    G = {p} ∨ G = {q} ∨ G = p ::ₘ {p} := by
  have cp : 0 < Multiset.card p := Multiset.card_pos.mpr hp0
  by_cases hqG : q ∈ G
  · obtain ⟨G', rfl⟩ := Multiset.exists_cons_of_mem hqG
    rw [Multiset.sum_cons] at hs
    rcases hs with h | h
    · exfalso
      have := congrArg Multiset.card h
      rw [Multiset.card_add, hq, Multiset.card_add] at this
      omega
    · have h0 : G'.sum = 0 := by
        have := congrArg Multiset.card h
        rw [Multiset.card_add] at this
        exact Multiset.card_eq_zero.mp (by omega)
      have hG0 : G' = 0 := by
        by_contra hne
        obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hne
        have hle : u ≤ G'.sum := Multiset.le_sum_of_mem hu
        rw [h0] at hle
        have u0 : u = 0 := le_antisymm hle (Multiset.zero_le u)
        rcases hG u (Multiset.mem_cons_of_mem hu) with rfl | rfl
        · exact hp0 u0
        · rw [hq] at u0; exact hp0 (by simpa using u0)
      subst hG0
      exact Or.inr (Or.inl rfl)
  · have hall : ∀ u ∈ G, u = p := fun u hu => (hG u hu).resolve_right (fun e => hqG (e ▸ hu))
    have hrep : G = Multiset.replicate G.card p := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    rw [hrep, Multiset.sum_replicate] at hs
    have cG : G.card = 1 ∨ G.card = 2 := by
      rcases hs with h | h
      · have := congrArg Multiset.card h
        rw [Multiset.card_nsmul] at this
        left; exact (Nat.mul_eq_right (by omega)).mp this
      · have := congrArg Multiset.card h
        rw [Multiset.card_nsmul, hq, Multiset.card_add] at this
        right
        have : G.card * Multiset.card p = 2 * Multiset.card p := by omega
        exact Nat.eq_of_mul_eq_mul_right cp this
    rcases cG with h | h
    · left; rw [hrep, h]; rfl
    · right; right; rw [hrep, h]; rfl

theorem mem_sum_exists {S : Multiset (Multiset (Multiset α))} {u : Multiset α} (h : u ∈ S.sum) :
    ∃ H ∈ S, u ∈ H := by
  induction S using Multiset.induction_on with
  | empty => simp at h
  | cons G S ih =>
    rw [Multiset.sum_cons, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨G, Multiset.mem_cons_self _ _, h⟩
    · obtain ⟨H, hH, hu⟩ := ih h
      exact ⟨H, Multiset.mem_cons_of_mem hH, hu⟩

/-- Two different groups of a partition. -/
theorem two_groups_of {W : Multiset (Multiset α)} (A : MultisetPartition W)
    {G H : Multiset (Multiset α)} (hG : G ∈ A.blocks) (hH : H ∈ A.blocks) (hne : G ≠ H) :
    ∃ rest, A.blocks = G ::ₘ H ::ₘ rest := by
  obtain ⟨A1, hA1⟩ := Multiset.exists_cons_of_mem hG
  have hH1 : H ∈ A1 := by
    rw [hA1, Multiset.mem_cons] at hH; exact hH.resolve_left (Ne.symm hne)
  obtain ⟨A2, hA2⟩ := Multiset.exists_cons_of_mem hH1
  exact ⟨A2, by rw [hA1, hA2]⟩

/-- A group with at least two copies of `u`. -/
theorem two_copies {G : Multiset (Multiset α)} {u : Multiset α} (h : 2 ≤ G.count u) :
    ∃ G1, G = u ::ₘ u ::ₘ G1 := by
  have h1 : u ∈ G := Multiset.count_pos.mp (by omega)
  obtain ⟨G2, rfl⟩ := Multiset.exists_cons_of_mem h1
  rw [Multiset.count_cons_self] at h
  have h2 : u ∈ G2 := Multiset.count_pos.mp (by omega)
  obtain ⟨G1, rfl⟩ := Multiset.exists_cons_of_mem h2
  exact ⟨G1, rfl⟩

theorem exc_count {P Q : Multiset (Multiset α)} (hPQ : P ≠ Q) (hP : P.card = 2) (hQ : Q.card = 2)
    (S : Multiset (Multiset (Multiset α))) (hS : ∀ G ∈ S, G.card ≤ 1 ∨ G = P ∨ G = Q) :
    (S.map (fun G => G.card - 1)).sum = S.count P + S.count Q := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons G S ih =>
    have ih' := ih (fun H hH => hS H (Multiset.mem_cons_of_mem hH))
    rw [Multiset.map_cons, Multiset.sum_cons, ih', Multiset.count_cons, Multiset.count_cons]
    rcases hS G (Multiset.mem_cons_self _ _) with h | rfl | rfl
    · have h1 : G ≠ P := fun e => by rw [e] at h; omega
      have h2 : G ≠ Q := fun e => by rw [e] at h; omega
      rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; omega
    · rw [if_pos rfl, if_neg (Ne.symm hPQ), hP]; omega
    · rw [if_neg hPQ, if_pos rfl, hQ]; omega

/-- **Partitions of `{a^m, b^n}` without a mixed group**, when the groups with two copies of a
value only occur for a value with two copies. -/
theorem pure_cases {W : Multiset (Multiset α)} {a b : Multiset α} (hab : a ≠ b)
    (hW : ∀ u ∈ W, u = a ∨ u = b) (A : MultisetPartition W)
    (nomix : ∀ G ∈ A.blocks, ¬ (a ∈ G ∧ b ∈ G))
    (ha : ∀ G ∈ A.blocks, 2 ≤ G.count a → W.count a ≤ 2)
    (hb : ∀ G ∈ A.blocks, 2 ≤ G.count b → W.count b ≤ 2) :
    exc A ≤ 1 ∨ A.blocks = (a ::ₘ {a}) ::ₘ (b ::ₘ {b}) ::ₘ 0 := by
  have memW : ∀ G ∈ A.blocks, ∀ u ∈ G, u ∈ W := fun G hG u hu => by
    rw [← A.sum_blocks]; exact Multiset.mem_of_le (Multiset.le_sum_of_mem hG) hu
  have cntle : ∀ G ∈ A.blocks, ∀ u, G.count u ≤ W.count u := fun G hG u => by
    rw [← A.sum_blocks]; exact Multiset.count_le_of_le _ (Multiset.le_sum_of_mem hG)
  have shape : ∀ G ∈ A.blocks, G.card ≤ 1 ∨ G = a ::ₘ {a} ∨ G = b ::ₘ {b} := by
    intro G hG
    by_cases hbG : b ∈ G
    · have haG : a ∉ G := fun h => nomix G hG ⟨h, hbG⟩
      have hall : ∀ u ∈ G, u = b := fun u hu =>
        (hW u (memW G hG u hu)).resolve_left (fun e => haG (e ▸ hu))
      have hrep : G = Multiset.replicate G.card b := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
      have cG : G.count b = G.card := by rw [hrep, Multiset.count_replicate_self]; simp
      by_cases c2 : 2 ≤ G.card
      · have := hb G hG (by omega)
        have := cntle G hG b
        have c2' : G.card = 2 := by omega
        right; right; rw [hrep, c2']; rfl
      · left; omega
    · have hall : ∀ u ∈ G, u = a := fun u hu =>
        (hW u (memW G hG u hu)).resolve_right (fun e => hbG (e ▸ hu))
      have hrep : G = Multiset.replicate G.card a := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
      have cG : G.count a = G.card := by rw [hrep, Multiset.count_replicate_self]; simp
      by_cases c2 : 2 ≤ G.card
      · have := ha G hG (by omega)
        have := cntle G hG a
        have c2' : G.card = 2 := by omega
        right; left; rw [hrep, c2']; rfl
      · left; omega
  have hPQ : (a ::ₘ {a} : Multiset (Multiset α)) ≠ b ::ₘ {b} := by
    intro h; apply hab
    have : a ∈ b ::ₘ ({b} : Multiset (Multiset α)) := by rw [← h]; simp
    simpa using this
  have he : exc A = A.blocks.count (a ::ₘ {a}) + A.blocks.count (b ::ₘ {b}) :=
    exc_count hPQ (by simp) (by simp) A.blocks shape
  -- each of the two groups occurs at most once
  have one : ∀ u : Multiset α, u ∈ W → A.blocks.count (u ::ₘ {u}) ≤ 1 ∨ 3 ≤ W.count u := by
    intro u _
    by_contra hc
    push_neg at hc
    have h2 : 2 ≤ A.blocks.count (u ::ₘ {u}) := by omega
    obtain ⟨G1, hG1⟩ := two_copies h2
    have : (u ::ₘ {u} : Multiset (Multiset α)) + (u ::ₘ {u}) ≤ W := by
      rw [← A.sum_blocks, hG1]; simp [add_assoc]
    have := Multiset.count_le_of_le u this
    simp at this; omega
  by_cases hca : A.blocks.count (a ::ₘ {a}) = 0
  · left; have : A.blocks.count (b ::ₘ {b}) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (A.blocks.count (b ::ₘ {b})) with h | h
      · omega
      · have hm : (b ::ₘ {b}) ∈ A.blocks := Multiset.count_pos.mp h
        have hbW : b ∈ W := memW _ hm b (by simp)
        rcases one b hbW with h' | h'
        · exact h'
        · have := hb _ hm (by simp); omega
    omega
  by_cases hcb : A.blocks.count (b ::ₘ {b}) = 0
  · left
    have hm : (a ::ₘ {a}) ∈ A.blocks := Multiset.count_pos.mp (by omega)
    have haW : a ∈ W := memW _ hm a (by simp)
    rcases one a haW with h' | h'
    · omega
    · have := ha _ hm (by simp); omega
  right
  have hma : (a ::ₘ {a}) ∈ A.blocks := Multiset.count_pos.mp (by omega)
  have hmb : (b ::ₘ {b}) ∈ A.blocks := Multiset.count_pos.mp (by omega)
  have ca := ha _ hma (by simp)
  have cb := hb _ hmb (by simp)
  obtain ⟨rest, hr⟩ := two_groups_of A hma hmb hPQ
  rw [hr]
  congr
  have hsum := A.sum_blocks
  rw [hr, Multiset.sum_cons, Multiset.sum_cons] at hsum
  have hrs : rest.sum = 0 := by
    by_contra hne
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hne
    have huW : u ∈ W := by rw [← hsum]; simp [hu]
    have hle : W.count u = (a ::ₘ {a} : Multiset (Multiset α)).count u +
        ((b ::ₘ {b} : Multiset (Multiset α)).count u + rest.sum.count u) := by
      rw [← hsum, Multiset.count_add, Multiset.count_add]
    have h1 : 1 ≤ rest.sum.count u := Multiset.count_pos.mpr hu
    rcases hW u huW with rfl | rfl
    · have : (u ::ₘ {u} : Multiset (Multiset α)).count u = 2 := by simp
      omega
    · have : (u ::ₘ {u} : Multiset (Multiset α)).count u = 2 := by simp
      omega
  exact eq_zero_of_sum_eq_zero (fun G hG => A.blocks_ne_zero G (by rw [hr]; simp [hG])) hrs

theorem two_val_eq {a b : Multiset α} (hab : a ≠ b) (G : Multiset (Multiset α))
    (hG : ∀ u ∈ G, u = a ∨ u = b) :
    G = Multiset.replicate (G.count a) a + Multiset.replicate (G.count b) b := by
  ext u
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases ua : u = a
  · subst ua; simp [hab, Ne.symm hab]
  by_cases ub : u = b
  · subst ub; simp [hab, Ne.symm hab]
  rw [if_neg (Ne.symm ua), if_neg (Ne.symm ub), Multiset.count_eq_zero.mpr]
  intro hu; rcases hG u hu with h | h <;> contradiction

/-- Cancellation in two proportional values. -/
theorem lin_two {M : Type*} [AddCommMonoid M] [IsCancelAdd M] {a b : M} (ha : a ≠ 0) (hb : b ≠ 0)
    (hzero : ∀ u v : M, u + v = 0 → u = 0)
    {i j i' j' : ℕ} (h : i • a + j • b = i' • a + j' • b) :
    i = i' ∧ j = j' ∨ ∃ r s : ℕ, r • a = s • b ∧
      ((i = i' + r ∧ j' = j + s) ∨ (i' = i + r ∧ j = j' + s)) := by
  have nz : ∀ (n : ℕ) (c : M), c ≠ 0 → n • c = 0 → n = 0 := by
    intro n c hc hn
    rcases n with _ | n
    · rfl
    · rw [succ_nsmul] at hn
      exact absurd (hzero _ _ (by rw [add_comm]; exact hn)) hc
  rcases le_total i' i with hi | hi <;> rcases le_total j j' with hj | hj
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
    right; refine ⟨r, s, ?_, Or.inl ⟨rfl, rfl⟩⟩
    apply add_left_cancel (a := i' • a + j • b)
    calc i' • a + j • b + r • a = (i' + r) • a + j • b := by rw [add_nsmul]; abel
      _ = i' • a + (j + s) • b := h
      _ = _ := by rw [add_nsmul]; abel
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h3 : r • a + s • b = 0 := by
      apply add_left_cancel (a := i' • a + j' • b)
      calc i' • a + j' • b + (r • a + s • b) = (i' + r) • a + (j' + s) • b := by
            rw [add_nsmul, add_nsmul]; abel
        _ = i' • a + j' • b := h
        _ = _ := (add_zero _).symm
    have r0 := nz r a ha (hzero _ _ h3)
    have s0 := nz s b hb (hzero _ _ (by rw [add_comm]; exact h3))
    left; subst r0; subst s0; simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h3 : r • a + s • b = 0 := by
      apply add_left_cancel (a := i • a + j • b)
      calc i • a + j • b + (r • a + s • b) = (i + r) • a + (j + s) • b := by
            rw [add_nsmul, add_nsmul]; abel
        _ = i • a + j • b := h.symm
        _ = _ := (add_zero _).symm
    have r0 := nz r a ha (hzero _ _ h3)
    have s0 := nz s b hb (hzero _ _ (by rw [add_comm]; exact h3))
    left; subst r0; subst s0; simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
    right; refine ⟨r, s, ?_, Or.inr ⟨rfl, rfl⟩⟩
    apply add_left_cancel (a := i • a + j' • b)
    calc i • a + j' • b + r • a = (i + r) • a + j' • b := by rw [add_nsmul]; abel
      _ = i • a + (j' + s) • b := h.symm
      _ = _ := by rw [add_nsmul]; abel

theorem card3_of {γ : Type*} [DecidableEq γ] {W : Multiset γ} {p q r : γ} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W)
    (hall : ∀ z ∈ W, z = p ∨ z = q ∨ z = r) : W.toFinset.card = 3 := by
  rw [Finset.card_eq_three]
  refine ⟨p, q, r, hpq, hpr, hqr, ?_⟩
  ext z
  simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact hall z
  · rintro (rfl | rfl | rfl) <;> assumption

/-- At most one copy of `b` in each group and one `a` in all: rank at most one. -/
theorem exc_le_one_of {W : Multiset (Multiset α)} {a b : Multiset α} (hab : a ≠ b)
    (hW : ∀ u ∈ W, u = a ∨ u = b) (ha : W.count a ≤ 1) (A : MultisetPartition W)
    (hb : ∀ G ∈ A.blocks, G.count b ≤ 1) : exc A ≤ 1 := by
  have key : ∀ S : Multiset (Multiset (Multiset α)), (∀ G ∈ S, G.count b ≤ 1) →
      (∀ G ∈ S, ∀ u ∈ G, u = a ∨ u = b) →
      (S.map (fun G => G.card - 1)).sum ≤ S.sum.count a := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intros; simp
    | cons G S ih =>
      intro h1 h2
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.count_add]
      have e := two_val_eq hab G (h2 G (Multiset.mem_cons_self _ _))
      have cG : G.card = G.count a + G.count b := by
        conv_lhs => rw [e]
        simp
      have := h1 G (Multiset.mem_cons_self _ _)
      have := ih (fun H hH => h1 H (Multiset.mem_cons_of_mem hH))
        (fun H hH => h2 H (Multiset.mem_cons_of_mem hH))
      omega
  have := key A.blocks hb (fun G hG u hu => hW u (by
    rw [← A.sum_blocks]; exact Multiset.mem_of_le (Multiset.le_sum_of_mem hG) hu))
  rw [A.sum_blocks] at this
  unfold exc; omega

theorem npairs_rep {γ : Type*} [DecidableEq γ] (w : γ) (N : ℕ) (hN : 2 ≤ N) :
    npairs (Multiset.replicate N w) = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | h2
    · simpa [Multiset.replicate_succ] using npairs_pp w
    · rw [Multiset.replicate_succ, npairs_cons_two (by rw [Multiset.count_replicate_self]; exact h2),
        ih h2]

theorem npairs_one_rep {γ : Type*} [DecidableEq γ] {d w : γ} (hdw : d ≠ w) (N : ℕ) (hN : 2 ≤ N) :
    npairs (d ::ₘ Multiset.replicate N w) = 2 := by
  rw [npairs_cons_out (fun h => hdw (Multiset.eq_of_mem_replicate h)), npairs_rep w N hN]
  have : (Multiset.replicate N w).toFinset = {w} := by
    ext z
    simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [this]; rfl

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- Every partition of the blocks of `y` is a renamed partition of the blocks of `x`. -/
theorem ren_surj (B' : MultisetPartition y.blocks) :
    ∃ B : MultisetPartition x.blocks, ren C.π C.map B = B' := by
  obtain ⟨π', hπ'⟩ : ∃ π' : Multiset β → Multiset α, ∀ u ∈ y.blocks,
      π' u ∈ x.blocks ∧ C.π (π' u) = u := by
    refine ⟨fun u => Classical.epsilon (fun a => a ∈ x.blocks ∧ C.π a = u), fun u hu => ?_⟩
    rw [← C.map] at hu
    obtain ⟨a, ha, hau⟩ := Multiset.mem_map.mp hu
    exact Classical.epsilon_spec (p := fun a => a ∈ x.blocks ∧ C.π a = u) ⟨a, ha, hau⟩
  have hπ'π : ∀ a ∈ x.blocks, π' (C.π a) = a := by
    intro a ha
    have hu : C.π a ∈ y.blocks := by rw [← C.map]; exact Multiset.mem_map_of_mem _ ha
    exact C.inj _ (hπ' _ hu).1 a ha (hπ' _ hu).2
  have hT' : y.blocks.map π' = x.blocks := by
    rw [← C.map, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id x.blocks]
    exact Multiset.map_congr rfl (fun a ha => hπ'π a ha)
  refine ⟨ren π' hT' B', ?_⟩
  apply MultisetPartition.ext
  show (B'.blocks.map (Multiset.map π')).map (Multiset.map C.π) = B'.blocks
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id B'.blocks]
  apply Multiset.map_congr rfl
  intro G hG
  have hGW : G ≤ y.blocks := by rw [← B'.sum_blocks]; exact Multiset.le_sum_of_mem hG
  show (G.map π').map C.π = id G
  rw [Multiset.map_map]
  conv_rhs => rw [id, ← Multiset.map_id G]
  exact Multiset.map_congr rfl (fun u hu => (hπ' u (Multiset.mem_of_le hGW hu)).2)

include C in
/-- `Φ` keeps the number of blocks. -/
theorem card_iso (p : Set.Ici x) : (Φ p).1.blocks.card = p.1.blocks.card := by
  have h := fI_iso x y Φ p
  simp only [fI] at h
  have e : y.blocks.card = x.blocks.card := by rw [← C.map, Multiset.card_map]
  have h1 := card_le_of_le (show x ≤ p.1 from p.2)
  have h2 := card_le_of_le (show y ≤ (Φ p).1 from (Φ p).2)
  omega

/-- **The argument of the last element.** -/
theorem good_last (A : MultisetPartition x.blocks)
    (hoth : ∀ B : MultisetPartition x.blocks, B.blocks.card = A.blocks.card →
      upMap x B ≠ upMap x A → C.Good B)
    (hsame : ∀ B : MultisetPartition x.blocks, upMap x B = upMap x A →
      B.blocks.map (sπ C.π) = A.blocks.map (sπ C.π)) :
    C.Good A := by
  obtain ⟨B', hB'⟩ := upMap_surjective y (Φ (upMap x A))
  obtain ⟨B, rfl⟩ := C.ren_surj B'
  have cB : B.blocks.card = A.blocks.card := by
    have h1 := card_iso C (upMap x A)
    rw [← hB', upMap_blocks, upMap_blocks] at h1
    simp only [Multiset.card_map] at h1
    rw [← h1]; show B.blocks.card = (B.blocks.map _).card; rw [Multiset.card_map]
  by_cases h : upMap x B = upMap x A
  · rw [C.good_iff, ← hB', C.ren_sum, hsame B h]
  · exfalso
    apply h
    apply Φ.injective
    rw [hoth B cB h, hB']

/-- **The remaining one, linear form**: if `sπ C.π` of a group depends only on its sum, the
partitions with the same image as `A` have the same values. -/
theorem good_last_lin (A : MultisetPartition x.blocks)
    (hoth : ∀ B : MultisetPartition x.blocks, B.blocks.card = A.blocks.card →
      upMap x B ≠ upMap x A → C.Good B)
    (hlin : ∀ G H : Multiset (Multiset α), G ≤ x.blocks → H ≤ x.blocks → G.sum = H.sum →
      sπ C.π G = sπ C.π H) :
    C.Good A := by
  classical
  let g : Multiset α → Multiset β := fun v =>
    if h : ∃ G : Multiset (Multiset α), G ≤ x.blocks ∧ G.sum = v then sπ C.π h.choose else 0
  have hg : ∀ G, G ≤ x.blocks → sπ C.π G = g G.sum := by
    intro G hG
    have h : ∃ G' : Multiset (Multiset α), G' ≤ x.blocks ∧ G'.sum = G.sum := ⟨G, hG, rfl⟩
    simp only [g, dif_pos h]
    exact hlin _ _ hG h.choose_spec.1 h.choose_spec.2.symm
  have hmap : ∀ B : MultisetPartition x.blocks,
      B.blocks.map (sπ C.π) = (B.blocks.map Multiset.sum).map g := by
    intro B
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro G hG
    exact hg G (by rw [← B.sum_blocks]; exact Multiset.le_sum_of_mem hG)
  apply C.good_last A hoth
  intro B hB
  have e : B.blocks.map Multiset.sum = A.blocks.map Multiset.sum := by
    have := congrArg (fun p : Set.Ici x => p.1.blocks) hB
    simpa only [upMap_blocks] using this
  rw [hmap B, hmap A, e]

/-- A partition coarser than `K` as a partition of the blocks of `upMap x K`. -/
def liftK (K A : MultisetPartition x.blocks) (c : Multiset (Multiset (Multiset (Multiset α))))
    (hc : c.sum = K.blocks) (hc' : c.map Multiset.sum = A.blocks) :
    MultisetPartition (upMap x K).1.blocks where
  blocks := c.map (Multiset.map Multiset.sum)
  sum_blocks := by rw [upMap_blocks, psum_map_map, hc]
  blocks_ne_zero := by
    intro D hD
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
    intro h0
    have e0 : E = 0 := Multiset.map_eq_zero.mp h0
    have : E.sum ∈ A.blocks := by rw [← hc']; exact Multiset.mem_map_of_mem _ hE
    exact A.blocks_ne_zero _ this (by rw [e0]; rfl)

/-- **`(B)` above `K`** from a `TB` on `[upMap x K, 1̂]` that agrees with `C` on the groups of `K`. -/
theorem good_above (K A : MultisetPartition x.blocks) (hKA : K ≤ A)
    (C' : TB (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)))
    (hag : ∀ G ∈ K.blocks, C'.π G.sum = sπ C.π G) (hall : ∀ A', C'.Good A') :
    C.Good A := by
  obtain ⟨c, hc, hc'⟩ := hKA
  set A' := liftK K A c hc hc' with hA'
  have g := (C'.good_iff A').mp (hall A')
  rw [restr_apply] at g
  have hz : (⟨(upMap (upMap x K).1 A').1, show x ≤ (upMap (upMap x K).1 A').1 from
      le_trans (upMap x K).2 (upMap (upMap x K).1 A').2⟩ : Set.Ici x) = upMap x A := by
    apply Subtype.ext
    apply MultisetPartition.ext
    show (c.map (Multiset.map Multiset.sum)).map Multiset.sum = A.blocks.map Multiset.sum
    rw [← hc', Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl (fun E _ => (sum_sum_gen E).symm)
  rw [hz] at g
  rw [C.good_iff, g]
  show (c.map (Multiset.map Multiset.sum)).map (sπ C'.π) = A.blocks.map (sπ C.π)
  rw [← hc', Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro E hE
  show sπ C'.π (E.map Multiset.sum) = sπ C.π E.sum
  rw [← sum_sπ]
  unfold sπ
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro G hG
  have hGK : G ∈ K.blocks := by
    rw [← hc]; exact Multiset.mem_of_le (Multiset.le_sum_of_mem hE) hG
  exact hag G hGK

/-- The image of the merge of two groups of `K`, read in `[upMap x K, 1̂]` and in `y`. -/
theorem peq_merge (K : MultisetPartition x.blocks) {G H : Multiset (Multiset α)}
    {K2 : Multiset (Multiset (Multiset α))} (hKb : K.blocks = G ::ₘ H ::ₘ K2) (hK : C.Good K)
    (C' : TB (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)))
    (hK' : ∀ K' : MultisetPartition x.blocks, K'.blocks = (G + H) ::ₘ K2 → C.Good K') :
    (C'.π G.sum = sπ C.π G ∧ C'.π H.sum = sπ C.π H) ∨
      (C'.π G.sum = sπ C.π H ∧ C'.π H.sum = sπ C.π G) := by
  have hu : (upMap x K).1.blocks = K.blocks.map Multiset.sum := upMap_blocks x K
  have hKg := (C.good_iff K).mp hK
  obtain ⟨K', hK'b, -⟩ := merge_ex K hKb
  have gK' := (C.good_iff K').mp (hK' K' hK'b)
  have hat : IsAt (upMap x K).1 (upMap x K').1 G.sum H.sum :=
    ⟨K2.map Multiset.sum, by rw [hu, hKb]; simp, by
      rw [upMap_blocks, hK'b]; simp [Multiset.sum_add]⟩
  have h1 := C'.hat ⟨(upMap x K').1, hat.cov.le⟩ G.sum H.sum hat
  rw [restr_apply] at h1
  have h2 : IsAt (Φ (upMap x K)).1 (Φ (upMap x K')).1 (sπ C.π G) (sπ C.π H) :=
    ⟨K2.map (sπ C.π), by rw [hKg, hKb]; simp, by rw [gK', hK'b]; simp [sπ_add]⟩
  exact h1.pair h2

/-- **The renaming on `[aa, 1̂]`** agrees with `C`, from the two merges with a `b`. -/
theorem agree_aa (K : MultisetPartition x.blocks) {a b : Multiset α}
    {K3 : Multiset (Multiset (Multiset α))}
    (hKb : K.blocks = {a, a} ::ₘ {a} ::ₘ {b} ::ₘ K3)
    (h3 : ∀ G ∈ K3, G = {a} ∨ G = {b}) (hK : C.Good K)
    (C' : TB (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)))
    (hab : C.π a ≠ C.π b) (ha0 : C.π a ≠ 0)
    (g1 : ∀ K' : MultisetPartition x.blocks, K'.blocks = ({a, a} + {b}) ::ₘ {a} ::ₘ K3 → C.Good K')
    (g2 : ∀ K' : MultisetPartition x.blocks, K'.blocks = ({a} + {b}) ::ₘ {a, a} ::ₘ K3 →
      C.Good K') :
    ∀ G ∈ K.blocks, C'.π G.sum = sπ C.π G := by
  have e1 : K.blocks = {a, a} ::ₘ {b} ::ₘ ({a} ::ₘ K3) := by rw [hKb]; exact congrArg _ (Multiset.cons_swap _ _ _)
  have e2 : K.blocks = {a} ::ₘ {b} ::ₘ ({a, a} ::ₘ K3) := by
    rw [hKb, Multiset.cons_swap]; exact congrArg _ (Multiset.cons_swap _ _ _)
  have p1 := C.peq_merge K e1 hK C' (fun K' h => g1 K' (by rw [h]))
  have p2 := C.peq_merge K e2 hK C' (fun K' h => g2 K' (by rw [h]))
  simp only [sπ, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at p1 p2
  -- the three values
  have qa : C'.π a = C.π a ∧ C'.π b = C.π b ∧ C'.π (a + a) = C.π a + C.π a := by
    rcases p2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · refine ⟨f1, f2, ?_⟩
      rcases p1 with ⟨d1, -⟩ | ⟨d1, d2⟩
      · simpa using d1
      · rw [d1]; exact f2.symm.trans d2
    · exfalso
      rcases p1 with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · exact hab (f2.symm.trans d2)
      · have : C.π a + C.π a = C.π a := d2.symm.trans f2
        exact ha0 (by simpa using this)
  intro G hG
  rw [hKb] at hG
  simp only [Multiset.mem_cons] at hG
  rcases hG with rfl | rfl | rfl | hG
  · simp [sπ, qa.2.2]
  · simp [sπ, qa.1]
  · simp [sπ, qa.2.1]
  · rcases h3 G hG with rfl | rfl
    · simp [sπ, qa.1]
    · simp [sπ, qa.2.1]

theorem upMap_atomP {u v : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ R) : (upMap x (atomP hW)).1.blocks = (u + v) ::ₘ R := by
  rw [upMap_blocks]
  show ((u ::ₘ {v}) ::ₘ R.map (fun r => {r})).map Multiset.sum = _
  simp [Multiset.map_map]

/-- The atoms are good. -/
theorem good_atom {u v : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ R) : C.Good (atomP hW) := by
  have hat : IsAt x (upMap x (atomP hW)).1 u v := ⟨R, hW, upMap_atomP hW⟩
  have h1 := C.hat (upMap x (atomP hW)) u v hat
  have hy : y.blocks = C.π u ::ₘ C.π v ::ₘ R.map C.π := by rw [← C.map, hW]; simp
  rw [C.good_iff, isAt_blocks h1 hy]
  show _ = ((u ::ₘ {v}) ::ₘ R.map (fun r => {r})).map (sπ C.π)
  simp [sπ, Multiset.map_map, Function.comp_def]

/-- **`(B)` above an atom** whose blocks have three different values. -/
theorem good_via (hA3 : HA3 α β) {u v : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ R)
    (C' : TB (upMap x (atomP hW)).1 (Φ (upMap x (atomP hW))).1 (restr Φ (upMap x (atomP hW))))
    (hag : ∀ G ∈ (atomP hW).blocks, C'.π G.sum = sπ C.π G)
    (h3 : (upMap x (atomP hW)).1.blocks.toFinset.card = 3)
    (A : MultisetPartition x.blocks) {G0 : Multiset (Multiset α)} (hG : u ::ₘ v ::ₘ G0 ∈ A.blocks) :
    C.Good A :=
  C.good_above _ A (atomP_le hW A hG) C' hag (C'.good_all3 hA3 h3)

/-- **`(B)` for rank at most one.** -/
theorem good_le1 (A : MultisetPartition x.blocks) (h : exc A ≤ 1) : C.Good A := by
  apply C.good_of_blocks
  rcases (show exc A = 0 ∨ exc A = 1 by omega) with h0 | h1
  · have hA0 := shape0 A h0
    have e1 : (upMap x A).1.blocks = x.blocks := by
      rw [upMap_blocks, hA0, single_map]
    have hz : upMap x A = ⟨x, le_refl x⟩ := by
      apply fI_zero
      simp only [fI, e1]; omega
    have hz' : Φ (upMap x A) = ⟨y, le_refl y⟩ := by
      apply fI_zero
      rw [fI_iso, hz]; simp [fI]
    rw [hz', hA0, single_map_ren, C.map]
  · obtain ⟨a, b, R, hW, hAb⟩ := shape1 A h1
    have hat : IsAt x (upMap x A).1 a b := ⟨R, hW, by
      rw [upMap_blocks, hAb, Multiset.map_cons, single_map]; simp⟩
    have hy : y.blocks = C.π a ::ₘ C.π b ::ₘ R.map C.π := by rw [← C.map, hW]; simp
    rw [isAt_blocks (C.hat _ a b hat) hy, hAb, Multiset.map_cons, Multiset.map_cons,
      single_map_ren]
    simp

/-- **The exchange** of `p, p` in one group with `q = p + p` in another keeps the value; with
`π q = π p + π p` it keeps `(B)`. -/
theorem swap_good {p q : Multiset α} (hq : q = p + p) (hrel : C.π q = C.π p + C.π p)
    (A : MultisetPartition x.blocks) {G1 H1 : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))}
    (hA : A.blocks = (p ::ₘ p ::ₘ G1) ::ₘ (q ::ₘ H1) ::ₘ rest)
    (g : ∀ A' : MultisetPartition x.blocks,
      A'.blocks = (q ::ₘ G1) ::ₘ (p ::ₘ p ::ₘ H1) ::ₘ rest → C.Good A') :
    C.Good A := by
  let A' : MultisetPartition x.blocks :=
    ⟨(q ::ₘ G1) ::ₘ (p ::ₘ p ::ₘ H1) ::ₘ rest, by
      rw [← A.sum_blocks, hA]; simp only [Multiset.sum_cons]
      simp only [← Multiset.singleton_add]; abel, by
      intro B hB
      have hB' : B ∈ A.blocks ∨ B = q ::ₘ G1 ∨ B = p ::ₘ p ::ₘ H1 := by
        simp only [Multiset.mem_cons] at hB
        rcases hB with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (by rw [hA]; simp [h])
      rcases hB' with h | rfl | rfl
      · exact A.blocks_ne_zero B h
      · simp
      · simp⟩
  have gA' := (C.good_iff A').mp (g A' rfl)
  have hup : upMap x A = upMap x A' := by
    apply Subtype.ext; apply MultisetPartition.ext
    show A.blocks.map Multiset.sum = A'.blocks.map Multiset.sum
    rw [hA]
    show _ = ((q ::ₘ G1) ::ₘ (p ::ₘ p ::ₘ H1) ::ₘ rest).map Multiset.sum
    simp only [Multiset.map_cons, Multiset.sum_cons, hq]
    congr 1
    · abel
    · congr 1; abel
  rw [C.good_iff, hup, gA', hA]
  show ((q ::ₘ G1) ::ₘ (p ::ₘ p ::ₘ H1) ::ₘ rest).map (sπ C.π) = _
  simp only [Multiset.map_cons, sπ, Multiset.sum_cons, hrel]
  congr 1
  · abel
  · congr 1; abel

theorem mem_x {A : MultisetPartition x.blocks} {G : Multiset (Multiset α)} (hG : G ∈ A.blocks)
    {u : Multiset α} (hu : u ∈ G) : u ∈ x.blocks := by
  rw [← A.sum_blocks]; exact Multiset.mem_of_le (Multiset.le_sum_of_mem hG) hu

/-- **`(B)` with `q = p + p`**, outside the shape `{p} | {q} | {p, p}`. -/
theorem good_double_nz {p q : Multiset α} (hpq : p ≠ q) (hp0 : p ≠ 0) (hq : q = p + p)
    (hval : ∀ u ∈ x.blocks, u = p ∨ u = q) (hqx : q ∈ x.blocks)
    (hrel : C.π q = C.π p + C.π p)
    (hmix : ∀ A : MultisetPartition x.blocks, (∃ G ∈ A.blocks, p ∈ G ∧ q ∈ G) → C.Good A)
    (hqq : 3 ≤ x.blocks.count q → ∀ A : MultisetPartition x.blocks,
      (∃ G ∈ A.blocks, 2 ≤ G.count q) → C.Good A)
    (A : MultisetPartition x.blocks) (hz : ¬ ZShape p q A.blocks) : C.Good A := by
  by_cases mix : ∃ G ∈ A.blocks, p ∈ G ∧ q ∈ G
  · exact hmix A mix
  push_neg at mix
  unfold ZShape at hz
  push_neg at hz
  obtain ⟨G, hG, g1, g2, g3⟩ := hz
  have hG0 : G ≠ 0 := A.blocks_ne_zero G hG
  have hGv : ∀ u ∈ G, u = p ∨ u = q := fun u hu => hval u (mem_x hG hu)
  by_cases hqG : q ∈ G
  · -- `G` has only `q`
    have hpG : p ∉ G := fun h => mix G hG h hqG
    have hall : ∀ u ∈ G, u = q := fun u hu => (hGv u hu).resolve_left (fun e => hpG (e ▸ hu))
    have hrep : G = Multiset.replicate G.card q := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have c2 : 2 ≤ G.card := by
      have c0 : G.card ≠ 0 := fun h => hG0 (Multiset.card_eq_zero.mp h)
      have c1 : G.card ≠ 1 := fun h => g2 (by rw [hrep, h]; rfl)
      omega
    have cq : 2 ≤ G.count q := by rw [hrep, Multiset.count_replicate_self]; exact c2
    by_cases n3 : 3 ≤ x.blocks.count q
    · exact hqq n3 A ⟨G, hG, cq⟩
    have cx : G.count q ≤ x.blocks.count q := by
      rw [← A.sum_blocks]; exact Multiset.count_le_of_le _ (Multiset.le_sum_of_mem hG)
    have cG2 : G.card = 2 := by
      have : G.count q = G.card := by rw [hrep, Multiset.count_replicate_self]; simp
      omega
    have hGqq : G = q ::ₘ {q} := by rw [hrep, cG2]; rfl
    by_cases hpp : ∃ G2 ∈ A.blocks, 2 ≤ G2.count p
    · obtain ⟨G2, hG2, c2p⟩ := hpp
      obtain ⟨G1, rfl⟩ := two_copies c2p
      have hne : p ::ₘ p ::ₘ G1 ≠ G := fun e => hpG (by rw [← e]; simp)
      obtain ⟨rest, hr⟩ := two_groups_of A hG2 hG hne
      rw [hGqq] at hr
      exact C.swap_good hq hrel A hr (fun A' hA' => hmix A' ⟨p ::ₘ p ::ₘ {q}, by rw [hA']; simp,
        by simp, by simp⟩)
    · push_neg at hpp
      apply C.good_le1
      obtain ⟨rest, hr⟩ := Multiset.exists_cons_of_mem hG
      have hrest : ∀ H ∈ rest, H = {p} := by
        intro H hH
        have hHA : H ∈ A.blocks := by rw [hr]; exact Multiset.mem_cons_of_mem hH
        have hqH : q ∉ H := by
          intro hq'
          have : G.count q + H.count q ≤ x.blocks.count q := by
            obtain ⟨r2, hr2⟩ := Multiset.exists_cons_of_mem hH
            rw [← A.sum_blocks, hr, hr2, Multiset.sum_cons, Multiset.sum_cons,
              Multiset.count_add, Multiset.count_add]
            omega
          have := Multiset.count_pos.mpr hq'
          omega
        have hHv : ∀ u ∈ H, u = p := fun u hu =>
          (hval u (mem_x hHA hu)).resolve_right (fun e => hqH (e ▸ hu))
        have hrep' : H = Multiset.replicate H.card p := Multiset.eq_replicate.mpr ⟨rfl, hHv⟩
        have cH : H.card = 1 := by
          have c0 : H.card ≠ 0 := fun h => A.blocks_ne_zero H hHA (Multiset.card_eq_zero.mp h)
          have c1 := hpp H hHA
          rw [hrep', Multiset.count_replicate_self] at c1
          omega
        rw [hrep', cH]; rfl
      unfold exc
      rw [hr, Multiset.map_cons, Multiset.sum_cons, cG2]
      have : (rest.map (fun G => G.card - 1)).sum = 0 := by
        rw [Multiset.sum_eq_zero_iff]
        intro n hn
        obtain ⟨H, hH, rfl⟩ := Multiset.mem_map.mp hn
        rw [hrest H hH]; simp
      omega
  · -- `G` has only `p`, at least three of them
    have hall : ∀ u ∈ G, u = p := fun u hu => (hGv u hu).resolve_right (fun e => hqG (e ▸ hu))
    have hrep : G = Multiset.replicate G.card p := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have c3 : 3 ≤ G.card := by
      have c0 : G.card ≠ 0 := fun h => hG0 (Multiset.card_eq_zero.mp h)
      have c1 : G.card ≠ 1 := fun h => g1 (by rw [hrep, h]; rfl)
      have c2 : G.card ≠ 2 := fun h => g3 (by rw [hrep, h]; rfl)
      omega
    obtain ⟨n3, hn3⟩ : ∃ n3, G.card = n3 + 3 := ⟨G.card - 3, by omega⟩
    have hG3 : G = p ::ₘ p ::ₘ (p ::ₘ Multiset.replicate n3 p) := by
      rw [hrep, hn3]; simp [Multiset.replicate_succ]
    obtain ⟨H, hH, hqH⟩ : ∃ H ∈ A.blocks, q ∈ H := by
      rw [← A.sum_blocks] at hqx
      exact mem_sum_exists hqx
    have hne : G ≠ H := fun e => hqG (e ▸ hqH)
    obtain ⟨rest, hr⟩ := two_groups_of A hG hH hne
    obtain ⟨H1, rfl⟩ := Multiset.exists_cons_of_mem hqH
    rw [hG3] at hr
    exact C.swap_good hq hrel A hr (fun A' hA' => hmix A' ⟨q ::ₘ (p ::ₘ Multiset.replicate n3 p),
      by rw [hA']; simp, by simp, by simp⟩)

/-- Either one of the three families or the two pure shapes. -/
theorem two_split {a b : Multiset α} (hab : a ≠ b) (hval : ∀ u ∈ x.blocks, u = a ∨ u = b)
    (A : MultisetPartition x.blocks) :
    (∃ G ∈ A.blocks, a ∈ G ∧ b ∈ G) ∨
      (3 ≤ x.blocks.count a ∧ ∃ G ∈ A.blocks, 2 ≤ G.count a) ∨
      (3 ≤ x.blocks.count b ∧ ∃ G ∈ A.blocks, 2 ≤ G.count b) ∨
      exc A ≤ 1 ∨ A.blocks = (a ::ₘ {a}) ::ₘ (b ::ₘ {b}) ::ₘ 0 := by
  by_cases h1 : ∃ G ∈ A.blocks, a ∈ G ∧ b ∈ G
  · exact Or.inl h1
  by_cases h2 : 3 ≤ x.blocks.count a ∧ ∃ G ∈ A.blocks, 2 ≤ G.count a
  · exact Or.inr (Or.inl h2)
  by_cases h3 : 3 ≤ x.blocks.count b ∧ ∃ G ∈ A.blocks, 2 ≤ G.count b
  · exact Or.inr (Or.inr (Or.inl h3))
  refine Or.inr (Or.inr (Or.inr (pure_cases hab hval A ?_ ?_ ?_)))
  · exact fun G hG h => h1 ⟨G, hG, h⟩
  · intro G hG hc; by_contra hn; exact h2 ⟨by omega, G, hG, hc⟩
  · intro G hG hc; by_contra hn; exact h3 ⟨by omega, G, hG, hc⟩

/-- **`(B)` for `x = {a^m, b^n}`** from the three families. -/
theorem good_two {a b : Multiset α} (hab : a ≠ b) (hval : ∀ u ∈ x.blocks, u = a ∨ u = b)
    (hmix : ∀ A : MultisetPartition x.blocks, (∃ G ∈ A.blocks, a ∈ G ∧ b ∈ G) → C.Good A)
    (haa : 3 ≤ x.blocks.count a → ∀ A : MultisetPartition x.blocks,
      (∃ G ∈ A.blocks, 2 ≤ G.count a) → C.Good A)
    (hbb : 3 ≤ x.blocks.count b → ∀ A : MultisetPartition x.blocks,
      (∃ G ∈ A.blocks, 2 ≤ G.count b) → C.Good A)
    (hlin : x.blocks.card = 4 → ∀ G H : Multiset (Multiset α), G ≤ x.blocks → H ≤ x.blocks →
      G.sum = H.sum → sπ C.π G = sπ C.π H)
    (A : MultisetPartition x.blocks) : C.Good A := by
  have easy : ∀ B : MultisetPartition x.blocks,
      B.blocks ≠ (a ::ₘ {a}) ::ₘ (b ::ₘ {b}) ::ₘ 0 → C.Good B := by
    intro B hB
    rcases two_split hab hval B with h | ⟨h3, h⟩ | ⟨h3, h⟩ | h | h
    · exact hmix B h
    · exact haa h3 B h
    · exact hbb h3 B h
    · exact C.good_le1 B h
    · exact absurd h hB
  by_cases hA : A.blocks = (a ::ₘ {a}) ::ₘ (b ::ₘ {b}) ::ₘ 0
  · have h4 : x.blocks.card = 4 := by
      rw [← A.sum_blocks, hA]; simp
    apply C.good_last_lin A _ (hlin h4)
    intro B _ hne
    apply easy B
    intro hB
    apply hne
    apply Subtype.ext; apply MultisetPartition.ext
    show B.blocks.map Multiset.sum = A.blocks.map Multiset.sum
    rw [hA, hB]
  · exact easy A hA

/-- The mixed family from `[ab, 1̂]`. -/
theorem hmix_of (hA3 : HA3 α β) {a b : Multiset α} (e : a ≠ b) {R : Multiset (Multiset α)}
    (hW : x.blocks = a ::ₘ b ::ₘ R)
    (C' : TB (upMap x (atomP hW)).1 (Φ (upMap x (atomP hW))).1 (restr Φ (upMap x (atomP hW))))
    (hag : ∀ G ∈ (atomP hW).blocks, C'.π G.sum = sπ C.π G)
    (h3 : (upMap x (atomP hW)).1.blocks.toFinset.card = 3)
    (A : MultisetPartition x.blocks) (h : ∃ G ∈ A.blocks, a ∈ G ∧ b ∈ G) : C.Good A := by
  obtain ⟨G, hG, ha, hb⟩ := h
  obtain ⟨G1, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hb1 : b ∈ G1 := by
    rw [Multiset.mem_cons] at hb; exact hb.resolve_left (Ne.symm e)
  obtain ⟨G0, rfl⟩ := Multiset.exists_cons_of_mem hb1
  exact C.good_via hA3 hW C' hag h3 A hG

/-- The family with two copies of `a`, from `[aa, 1̂]`. -/
theorem haa_of (hA3 : HA3 α β) {a : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = a ::ₘ a ::ₘ R)
    (C' : TB (upMap x (atomP hW)).1 (Φ (upMap x (atomP hW))).1 (restr Φ (upMap x (atomP hW))))
    (hag : ∀ G ∈ (atomP hW).blocks, C'.π G.sum = sπ C.π G)
    (h3 : (upMap x (atomP hW)).1.blocks.toFinset.card = 3)
    (A : MultisetPartition x.blocks) (h : ∃ G ∈ A.blocks, 2 ≤ G.count a) : C.Good A := by
  obtain ⟨G, hG, hc⟩ := h
  obtain ⟨G1, rfl⟩ := two_copies hc
  exact C.good_via hA3 hW C' hag h3 A hG

/-- **The family with two copies of `a`**, when `x = {a^m, b^n}` with `m ≥ 3`: the agreement at
`[aa, 1̂]` comes from the mixed family. -/
theorem haa_full (hA3 : HA3 α β) {a b : Multiset α} (hab : a ≠ b) {R3 : Multiset (Multiset α)}
    (hW : x.blocks = a ::ₘ a ::ₘ (a ::ₘ b ::ₘ R3)) (hR3 : ∀ u ∈ R3, u = a ∨ u = b)
    (hmix : ∀ A : MultisetPartition x.blocks, (∃ G ∈ A.blocks, a ∈ G ∧ b ∈ G) → C.Good A)
    (C' : TB (upMap x (atomP hW)).1 (Φ (upMap x (atomP hW))).1 (restr Φ (upMap x (atomP hW))))
    (hπ : C.π a ≠ C.π b) (hπ0 : C.π a ≠ 0)
    (h3 : (upMap x (atomP hW)).1.blocks.toFinset.card = 3)
    (A : MultisetPartition x.blocks) (h : ∃ G ∈ A.blocks, 2 ≤ G.count a) : C.Good A := by
  have hKb : (atomP hW).blocks = {a, a} ::ₘ {a} ::ₘ {b} ::ₘ R3.map (fun r => {r}) := by
    show (a ::ₘ {a}) ::ₘ (a ::ₘ b ::ₘ R3).map (fun r => {r}) = _
    simp [Multiset.insert_eq_cons]
  have hK3 : ∀ G ∈ R3.map (fun r => ({r} : Multiset (Multiset α))), G = {a} ∨ G = {b} := by
    intro G hG
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hG
    rcases hR3 r hr with rfl | rfl
    · left; rfl
    · right; rfl
  have hag := C.agree_aa (atomP hW) hKb hK3 (C.good_atom hW) C' hπ hπ0
    (fun K' hK' => hmix K' ⟨{a, a} + {b}, by rw [hK']; simp, by simp, by simp⟩)
    (fun K' hK' => hmix K' ⟨{a} + {b}, by rw [hK']; simp, by simp, by simp⟩)
  exact C.haa_of hA3 hW C' hag h3 A h

/-- **`(B)` for `x = {p^m, q^n}` with `q = p + p`.** -/
theorem good_double {p q : Multiset α} (hpq : p ≠ q) (hp0 : p ≠ 0) (hq : q = p + p)
    (hval : ∀ u ∈ x.blocks, u = p ∨ u = q) (hqx : q ∈ x.blocks)
    (hrel : C.π q = C.π p + C.π p)
    (hmix : ∀ A : MultisetPartition x.blocks, (∃ G ∈ A.blocks, p ∈ G ∧ q ∈ G) → C.Good A)
    (hqq : 3 ≤ x.blocks.count q → ∀ A : MultisetPartition x.blocks,
      (∃ G ∈ A.blocks, 2 ≤ G.count q) → C.Good A)
    (hlin : ∀ G H : Multiset (Multiset α), G ≤ x.blocks → H ≤ x.blocks → G.sum = H.sum →
      sπ C.π G = sπ C.π H)
    (A : MultisetPartition x.blocks) : C.Good A := by
  by_cases hz : ZShape p q A.blocks
  · apply C.good_last_lin A _ hlin
    intro B hc hne
    by_cases hzB : ZShape p q B.blocks
    · exfalso; apply hne
      apply Subtype.ext; apply MultisetPartition.ext
      show B.blocks.map Multiset.sum = A.blocks.map Multiset.sum
      exact zshape_val hpq hq hzB hz (by rw [B.sum_blocks, A.sum_blocks]) hc
    · exact C.good_double_nz hpq hp0 hq hval hqx hrel hmix hqq B hzB
  · exact C.good_double_nz hpq hp0 hq hval hqx hrel hmix hqq A hz

/-- **`sπ` depends only on the sum** for `x = {a^m, b^n}`, given the proportionality of the
images. -/
theorem hlin_of_prop {a b : Multiset α} (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hval : ∀ u ∈ x.blocks, u = a ∨ u = b)
    (hprop : ∀ r s : ℕ, r • a = s • b → r • C.π a = s • C.π b) :
    ∀ G H : Multiset (Multiset α), G ≤ x.blocks → H ≤ x.blocks → G.sum = H.sum →
      sπ C.π G = sπ C.π H := by
  have form : ∀ G : Multiset (Multiset α), G ≤ x.blocks →
      G.sum = G.count a • a + G.count b • b ∧
        sπ C.π G = G.count a • C.π a + G.count b • C.π b := by
    intro G hG
    have e := two_val_eq hab G (fun u hu => hval u (Multiset.mem_of_le hG hu))
    constructor
    · conv_lhs => rw [e]
      rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate]
    · unfold sπ
      conv_lhs => rw [e]
      rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, Multiset.sum_replicate]
  intro G H hG hH hs
  obtain ⟨g1, g2⟩ := form G hG
  obtain ⟨h1, h2⟩ := form H hH
  rw [g1, h1] at hs
  rw [g2, h2]
  rcases lin_two ha0 hb0 (fun u v h => (add_eq_zero.mp h).1) hs with
    ⟨e1, e2⟩ | ⟨r, s, e, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
  · rw [e1, e2]
  · rw [e1, e2, add_nsmul, add_nsmul, hprop r s e]; abel
  · rw [e1, e2, add_nsmul, add_nsmul, hprop r s e]; abel

theorem pi_ne_zero {u : Multiset α} (hu : u ∈ x.blocks) : C.π u ≠ 0 :=
  y.blocks_ne_zero _ (by rw [← C.map]; exact Multiset.mem_map_of_mem _ hu)

/-- **The family with two copies of `a`** for `x = {a^m, b^n}`, `m ≥ 3`, `k ≥ 6`, `b ≠ a + a`. -/
theorem haa_gen (hA3 : HA3 α β) {a b : Multiset α} (hab : a ≠ b) (hb2 : b ≠ a + a)
    (hval : ∀ u ∈ x.blocks, u = a ∨ u = b) (hbx : b ∈ x.blocks) (hk : 6 ≤ x.blocks.card)
    (hmix : ∀ A : MultisetPartition x.blocks, (∃ G ∈ A.blocks, a ∈ G ∧ b ∈ G) → C.Good A)
    (h3a : 3 ≤ x.blocks.count a) (A : MultisetPartition x.blocks)
    (h : ∃ G ∈ A.blocks, 2 ≤ G.count a) : C.Good A := by
  have hle : Multiset.replicate 3 a ≤ x.blocks := Multiset.le_count_iff_replicate_le.mp h3a
  obtain ⟨R0, hR0⟩ := Multiset.le_iff_exists_add.mp hle
  have hbR0 : b ∈ R0 := by
    rw [hR0, Multiset.mem_add] at hbx
    rcases hbx with h' | h'
    · exact absurd (Multiset.eq_of_mem_replicate h') (Ne.symm hab)
    · exact h'
  obtain ⟨R3, hR3e⟩ := Multiset.exists_cons_of_mem hbR0
  have hW3 : x.blocks = a ::ₘ a ::ₘ (a ::ₘ b ::ₘ R3) := by
    rw [hR0, hR3e]; simp only [Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.cons_add, Multiset.zero_add]
  have hR3 : ∀ u ∈ R3, u = a ∨ u = b := fun u hu => hval u (by rw [hW3]; simp [hu])
  have hax : a ∈ x.blocks := by rw [hW3]; simp
  have ha0 : a ≠ 0 := x.blocks_ne_zero a hax
  have haa : a + a ≠ a := by
    intro e; apply ha0
    have : a + a = a + 0 := by rw [add_zero]; exact e
    exact add_left_cancel this
  have hup : (upMap x (atomP hW3)).1.blocks = (a + a) ::ₘ (a ::ₘ b ::ₘ R3) := upMap_atomP hW3
  have h3 : (upMap x (atomP hW3)).1.blocks.toFinset.card = 3 := by
    rw [hup]
    refine card3_of haa (Ne.symm hb2) hab (by simp) (by simp) (by simp) ?_
    intro z hz
    simp only [Multiset.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | hz
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · rcases hR3 z hz with rfl | rfl
      · right; left; rfl
      · right; right; rfl
  have hne : ¬ Exc (upMap x (atomP hW3)).1.blocks := by
    intro hE
    have c4 := exc_card hE
    rw [hup] at c4
    have : x.blocks.card = R3.card + 4 := by rw [hW3]; simp
    simp at c4; omega
  obtain ⟨C'⟩ := hA3 _ _ (upMap x (atomP hW3)).1 (Φ (upMap x (atomP hW3))).1
    (restr Φ (upMap x (atomP hW3))) (by omega) hne
  exact C.haa_full hA3 hab hW3 hR3 hmix C'
    (fun e => hab (C.inj a hax b hbx e)) (C.pi_ne_zero hax) h3 A h

theorem h3_ab {a b : Multiset α} (hab : a ≠ b) (hval : ∀ u ∈ x.blocks, u = a ∨ u = b)
    (hm : 2 ≤ x.blocks.count a) (hn : 2 ≤ x.blocks.count b) {R : Multiset (Multiset α)}
    (hW : x.blocks = a ::ₘ b ::ₘ R) : (upMap x (atomP hW)).1.blocks.toFinset.card = 3 := by
  rw [upMap_atomP hW]
  have ha0 : a ≠ 0 := x.blocks_ne_zero a (by rw [hW]; simp)
  have hb0 : b ≠ 0 := x.blocks_ne_zero b (by rw [hW]; simp)
  have e1 : a + b ≠ a := by
    intro e; apply hb0
    have : a + b = a + 0 := by rw [add_zero]; exact e
    exact add_left_cancel this
  have e2 : a + b ≠ b := by
    intro e; apply ha0
    have : 0 + b = a + b := by rw [zero_add]; exact e.symm
    exact (add_right_cancel this).symm
  have caR : a ∈ R := by
    rw [hW, Multiset.count_cons_self, Multiset.count_cons_of_ne hab] at hm
    exact Multiset.count_pos.mp (by omega)
  have cbR : b ∈ R := by
    rw [hW, Multiset.count_cons_of_ne (Ne.symm hab), Multiset.count_cons_self] at hn
    exact Multiset.count_pos.mp (by omega)
  refine card3_of e1 e2 hab (by simp) (by simp [caR]) (by simp [cbR]) ?_
  intro z hz
  rw [Multiset.mem_cons] at hz
  rcases hz with rfl | hz
  · left; rfl
  · rcases hval z (by rw [hW]; simp [hz]) with rfl | rfl
    · right; left; rfl
    · right; right; rfl

/-- **`(B)` for `x = {a^m, b^n}`, `m, n ≥ 2`, `k ≥ 6`, `b ≠ a + a`, `a ≠ b + b`**, given the
`TB` at `[ab, 1̂]` that agrees with `C`. -/
theorem good_two_gen (hA3 : HA3 α β) {a b : Multiset α} (hab : a ≠ b) (hb2 : b ≠ a + a)
    (ha2 : a ≠ b + b) (hval : ∀ u ∈ x.blocks, u = a ∨ u = b)
    (hm : 2 ≤ x.blocks.count a) (hn : 2 ≤ x.blocks.count b) (hk : 6 ≤ x.blocks.card)
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ R)
    (C1 : TB (upMap x (atomP hW)).1 (Φ (upMap x (atomP hW))).1 (restr Φ (upMap x (atomP hW))))
    (hag : ∀ G ∈ (atomP hW).blocks, C1.π G.sum = sπ C.π G) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  have hax : a ∈ x.blocks := by rw [hW]; simp
  have hbx : b ∈ x.blocks := by rw [hW]; simp
  have hmix := C.hmix_of hA3 hab hW C1 hag (h3_ab hab hval hm hn hW)
  have hmix' : ∀ A : MultisetPartition x.blocks, (∃ G ∈ A.blocks, b ∈ G ∧ a ∈ G) → C.Good A :=
    fun A ⟨G, hG, h1, h2⟩ => hmix A ⟨G, hG, h2, h1⟩
  have hval' : ∀ u ∈ x.blocks, u = b ∨ u = a := fun u hu => (hval u hu).symm
  refine C.good_two hab hval hmix ?_ ?_ ?_
  · exact fun h3 A h => C.haa_gen hA3 hab hb2 hval hbx hk hmix h3 A h
  · exact fun h3 A h => C.haa_gen hA3 (Ne.symm hab) ha2 hval' hax hk hmix' h3 A h
  · intro h4; omega

/-- **`π q = π p + π p` from the number of covers** when `x = {p, p, q^n}`, `q = p + p`,
`n ≥ 2`: the atom `{q^(n+1)}` has one cover type. -/
theorem hrel_m2 {p q : Multiset α} {n : ℕ} (hn : 2 ≤ n) (hq : q = p + p)
    (hx : x.blocks = p ::ₘ p ::ₘ Multiset.replicate n q) : C.π q = C.π p + C.π p := by
  by_contra hne
  have e1 := npairs_iso Φ (upMap x (atomP hx))
  rw [upMap_atomP hx, (C.good_iff _).mp (C.good_atom hx)] at e1
  have l : (p + p) ::ₘ Multiset.replicate n q = Multiset.replicate (n + 1) q := by
    rw [← hq, Multiset.replicate_succ]
  rw [l, npairs_rep q (n + 1) (by omega)] at e1
  have r : (atomP hx).blocks.map (sπ C.π) =
      (C.π p + C.π p) ::ₘ Multiset.replicate n (C.π q) := by
    show ((p ::ₘ {p}) ::ₘ (Multiset.replicate n q).map (fun r => {r})).map (sπ C.π) = _
    simp [sπ, Multiset.map_replicate]
  rw [r, npairs_one_rep (Ne.symm hne) n hn] at e1
  omega

/-- **`(B)` for `x = {p^m, q^n}` with `q = p + p`, `m, n ≥ 2`, `k ≥ 6`**, given the `TB` at
`[pq, 1̂]` that agrees with `C`. -/
theorem good_double_gen (hA3 : HA3 α β) {p q : Multiset α} (hpq : p ≠ q) (hq : q = p + p)
    (hval : ∀ u ∈ x.blocks, u = p ∨ u = q)
    (hm : 2 ≤ x.blocks.count p) (hn : 2 ≤ x.blocks.count q) (hk : 6 ≤ x.blocks.card)
    {R : Multiset (Multiset α)} (hW : x.blocks = p ::ₘ q ::ₘ R)
    (C1 : TB (upMap x (atomP hW)).1 (Φ (upMap x (atomP hW))).1 (restr Φ (upMap x (atomP hW))))
    (hag : ∀ G ∈ (atomP hW).blocks, C1.π G.sum = sπ C.π G) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  have hpx : p ∈ x.blocks := by rw [hW]; simp
  have hqx : q ∈ x.blocks := by rw [hW]; simp
  have hp0 : p ≠ 0 := x.blocks_ne_zero p hpx
  have h3 := h3_ab hpq hval hm hn hW
  have hmix := C.hmix_of hA3 hpq hW C1 hag h3
  have hmix' : ∀ A : MultisetPartition x.blocks, (∃ G ∈ A.blocks, q ∈ G ∧ p ∈ G) → C.Good A :=
    fun A ⟨G, hG, h1, h2⟩ => hmix A ⟨G, hG, h2, h1⟩
  have hval' : ∀ u ∈ x.blocks, u = q ∨ u = p := fun u hu => (hval u hu).symm
  have hp2 : p ≠ q + q := by
    intro e
    have := congrArg Multiset.card e
    rw [hq] at this; simp only [Multiset.card_add] at this
    have : 0 < Multiset.card p := Multiset.card_pos.mpr hp0
    omega
  have hcR : ∀ u ∈ R, ({u} : Multiset (Multiset α)) ∈ (atomP hW).blocks := fun u hu => by
    show {u} ∈ (p ::ₘ {q}) ::ₘ R.map (fun r => {r})
    exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hu)
  have hqR : q ∈ R := by
    rw [hW, Multiset.count_cons_of_ne (Ne.symm hpq), Multiset.count_cons_self] at hn
    exact Multiset.count_pos.mp (by omega)
  have hrel : C.π q = C.π p + C.π p := by
    by_cases m2 : x.blocks.count p = 2
    · have e := two_val_eq hpq x.blocks hval
      rw [m2] at e
      exact C.hrel_m2 hn hq (by conv_lhs => rw [e]
                                simp [Multiset.replicate_succ])
    have m3 : 2 ≤ R.count p := by
      rw [hW, Multiset.count_cons_self, Multiset.count_cons_of_ne hpq] at hm m2
      omega
    obtain ⟨R1, hR1⟩ := two_copies m3
    have hW1 : (upMap x (atomP hW)).1.blocks = p ::ₘ p ::ₘ ((p + q) ::ₘ R1) := by
      rw [upMap_atomP hW, hR1]
      rw [Multiset.cons_swap, Multiset.cons_swap (p + q) p]
    have hqX : q ∈ (p + q) ::ₘ R1 := by
      apply Multiset.mem_cons_of_mem
      rw [hR1] at hqR
      simp only [Multiset.mem_cons] at hqR
      rcases hqR with h | h | h
      · exact absurd h.symm hpq
      · exact absurd h.symm hpq
      · exact h
    have hk4 : 4 ≤ (upMap x (atomP hW)).1.blocks.card := by
      rw [upMap_atomP hW]
      have : x.blocks.card = R.card + 2 := by rw [hW]; simp
      simp; omega
    have r := (C1.rel_eq3 h3 hk4 hW1 hqX).mp hq
    have ap := hag {p} (hcR p (by rw [hR1]; simp))
    have aq := hag {q} (hcR q hqR)
    simp only [Multiset.sum_singleton, sπ, Multiset.map_singleton] at ap aq
    rw [← ap, ← aq, r]
  have hprop : ∀ r s : ℕ, r • p = s • q → r • C.π p = s • C.π q := by
    intro r s e
    have c := congrArg Multiset.card e
    rw [hq] at c
    simp only [Multiset.card_nsmul, Multiset.card_add] at c
    have cp : 0 < Multiset.card p := Multiset.card_pos.mpr hp0
    have : r = 2 * s := by
      have : r * Multiset.card p = (2 * s) * Multiset.card p := by rw [c]; ring
      exact Nat.eq_of_mul_eq_mul_right cp this
    rw [this, hrel, mul_comm, mul_nsmul, two_nsmul, nsmul_add]
  have hq0 : q ≠ 0 := x.blocks_ne_zero q hqx
  intro A
  exact C.good_double hpq hp0 hq hval hqx hrel hmix
    (fun h3q A' h' => C.haa_gen hA3 (Ne.symm hpq) hp2 hval' hpx hk hmix' h3q A' h')
    (C.hlin_of_prop hpq hp0 hq0 hval hprop) A

/-- **Agreement by multiplicity**: a value repeated more often than the other groups. -/
theorem agree_cnt (K : MultisetPartition x.blocks) {u : Multiset α} {N : ℕ}
    {L : Multiset (Multiset (Multiset α))}
    (hKb : K.blocks = Multiset.replicate N {u} + L) (hN : L.card < N) (hK : C.Good K)
    (C' : TB (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K))) :
    C'.π u = C.π u ∧ L.map (fun G => C'.π G.sum) = L.map (sπ C.π) := by
  have e := C'.map
  rw [(C.good_iff K).mp hK, upMap_blocks, Multiset.map_map, hKb] at e
  simp only [Multiset.map_add, Multiset.map_replicate, Function.comp_def,
    Multiset.sum_singleton] at e
  have hs : sπ C.π {u} = C.π u := by simp [sπ]
  rw [hs] at e
  have hu : C'.π u = C.π u := by
    by_contra hne
    have c := congrArg (Multiset.count (C'.π u)) e
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate, if_neg (Ne.symm hne)] at c
    have : Multiset.count (C'.π u) (L.map (sπ C.π)) ≤ L.card := by
      calc _ ≤ (L.map (sπ C.π)).card := Multiset.count_le_card _ _
        _ = L.card := Multiset.card_map _ _
    omega
  refine ⟨hu, ?_⟩
  rw [hu] at e
  exact add_left_cancel e

/-- **`(B)` for `x = {a, b^n}`, `n ≥ 5`, `a ≠ b + b`.** -/
theorem good_one_gen (hA3 : HA3 α β) {a b : Multiset α} {n : ℕ} (hab : a ≠ b)
    (ha2 : a ≠ b + b) (hn : 5 ≤ n) (hx : x.blocks = a ::ₘ Multiset.replicate n b) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  obtain ⟨n4, rfl⟩ : ∃ n4, n = n4 + 4 := ⟨n - 4, by omega⟩
  have hW : x.blocks = b ::ₘ b ::ₘ (a ::ₘ Multiset.replicate (n4 + 2) b) := by
    rw [hx]; simp only [Multiset.replicate_succ]
    rw [Multiset.cons_swap a b, Multiset.cons_swap a b]
  have hax : a ∈ x.blocks := by rw [hx]; simp
  have hbx : b ∈ x.blocks := by rw [hx]; simp
  have hb0 : b ≠ 0 := x.blocks_ne_zero b hbx
  have hbb : b + b ≠ b := by
    intro e; apply hb0
    have : b + b = b + 0 := by rw [add_zero]; exact e
    exact add_left_cancel this
  have hup : (upMap x (atomP hW)).1.blocks =
      (b + b) ::ₘ (a ::ₘ Multiset.replicate (n4 + 2) b) := upMap_atomP hW
  have h3 : (upMap x (atomP hW)).1.blocks.toFinset.card = 3 := by
    rw [hup]
    refine card3_of (Ne.symm ha2) hbb hab (by simp) (by simp) (by simp) ?_
    intro z hz
    simp only [Multiset.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · left; rfl
    · right; left; rfl
    · right; right; exact Multiset.eq_of_mem_replicate hz
  have hne : ¬ Exc (upMap x (atomP hW)).1.blocks := by
    intro hE
    have c4 := exc_card hE
    rw [hup] at c4
    simp at c4; omega
  obtain ⟨C'⟩ := hA3 _ _ (upMap x (atomP hW)).1 (Φ (upMap x (atomP hW))).1
    (restr Φ (upMap x (atomP hW))) (by omega) hne
  -- agreement
  have hKb : (atomP hW).blocks = Multiset.replicate (n4 + 2) {b} +
      ((b ::ₘ {b}) ::ₘ {{a}}) := by
    show (b ::ₘ {b}) ::ₘ (a ::ₘ Multiset.replicate (n4 + 2) b).map (fun r => {r}) = _
    rw [Multiset.map_cons, Multiset.map_replicate, Multiset.add_comm]
    simp only [Multiset.cons_add, Multiset.singleton_add]
  obtain ⟨hπb, hL⟩ := C.agree_cnt (atomP hW) hKb (by simp; omega) (C.good_atom hW) C'
  have hW1 : (upMap x (atomP hW)).1.blocks =
      b ::ₘ b ::ₘ ((b + b) ::ₘ a ::ₘ Multiset.replicate n4 b) := by
    rw [hup]; simp only [Multiset.replicate_succ]
    rw [Multiset.cons_swap a b, Multiset.cons_swap a b, Multiset.cons_swap (b + b) b,
      Multiset.cons_swap (b + b) b]
  have r2 := (C'.rel_eq3 h3 (by rw [hup]; simp) hW1 (by simp)).mp rfl
  rw [hπb] at r2
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, sπ, Multiset.map_singleton, add_zero] at hL
  rw [r2] at hL
  have hπa : C'.π a = C.π a := by
    have := (Multiset.cons_inj_right _).mp hL
    simpa using this
  have hag : ∀ G ∈ (atomP hW).blocks, C'.π G.sum = sπ C.π G := by
    intro G hG
    rw [hKb] at hG
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at hG
    rcases hG with hG | rfl | rfl
    · rw [Multiset.eq_of_mem_replicate hG]; simp [sπ, hπb]
    · simp [sπ, r2]
    · simp [sπ, hπa]
  intro A
  by_cases h : ∃ G ∈ A.blocks, 2 ≤ G.count b
  · obtain ⟨G, hG, hc⟩ := h
    obtain ⟨G1, rfl⟩ := two_copies hc
    exact C.good_via hA3 hW C' hag h3 A hG
  · push_neg at h
    apply C.good_le1
    refine exc_le_one_of hab (fun u hu => ?_) ?_ A (fun G hG => by have := h G hG; omega)
    · rw [hx] at hu
      simp only [Multiset.mem_cons] at hu
      rcases hu with rfl | hu
      · left; rfl
      · right; exact Multiset.eq_of_mem_replicate hu
    · rw [hx]; simp [hab, Ne.symm hab, Multiset.mem_replicate]


end TB

/-- The statement `(A)` for two different blocks, each at least twice, `k ≥ 6`, in the form used
by `(B)`: a `TB` on `x` and a `TB` on `[ab, 1̂]` that agrees with it. -/
def HA2 (α β : Type*) [DecidableEq α] [DecidableEq β] : Prop :=
  ∀ (s' : Multiset α) (t' : Multiset β) (x' : MultisetPartition s') (y' : MultisetPartition t')
    (Φ' : Set.Ici x' ≃o Set.Ici y') (a b : Multiset α) (R : Multiset (Multiset α)),
    a ≠ b → (∀ u ∈ x'.blocks, u = a ∨ u = b) → 2 ≤ x'.blocks.count a →
    2 ≤ x'.blocks.count b → 6 ≤ x'.blocks.card → ∀ hW : x'.blocks = a ::ₘ b ::ₘ R,
    ∃ C : TB x' y' Φ', ∃ C1 : TB (upMap x' (atomP hW)).1 (Φ' (upMap x' (atomP hW))).1
      (restr Φ' (upMap x' (atomP hW))),
      (∀ G ∈ (atomP hW).blocks, C1.π G.sum = sπ C.π G)

/-- **`(A)` and `(B)` for two different blocks, each at least twice, `k ≥ 6`.** -/
theorem two_all (hA3 : HA3 α β) (hA2 : HA2 α β) {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Ici x ≃o Set.Ici y) {a b : Multiset α} (hab : a ≠ b)
    (hval : ∀ u ∈ x.blocks, u = a ∨ u = b) (hm : 2 ≤ x.blocks.count a)
    (hn : 2 ≤ x.blocks.count b) (hk : 6 ≤ x.blocks.card) :
    ∃ C : TB x y Φ, ∀ A : MultisetPartition x.blocks, C.Good A := by
  have hax : a ∈ x.blocks := Multiset.count_pos.mp (by omega)
  obtain ⟨R1, hR1⟩ := Multiset.exists_cons_of_mem hax
  have hbR1 : b ∈ R1 := by
    have : b ∈ x.blocks := Multiset.count_pos.mp (by omega)
    rw [hR1, Multiset.mem_cons] at this
    exact this.resolve_left (Ne.symm hab)
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hbR1
  have hW : x.blocks = a ::ₘ b ::ₘ R := by rw [hR1, hR]
  have hW' : x.blocks = b ::ₘ a ::ₘ R := by rw [hW, Multiset.cons_swap]
  have hval' : ∀ u ∈ x.blocks, u = b ∨ u = a := fun u hu => (hval u hu).symm
  by_cases d1 : b = a + a
  · obtain ⟨C, C1, hag⟩ := hA2 s t x y Φ a b R hab hval hm hn hk hW
    exact ⟨C, C.good_double_gen hA3 hab d1 hval hm hn hk hW C1 hag⟩
  by_cases d2 : a = b + b
  · obtain ⟨C, C1, hag⟩ := hA2 s t x y Φ b a R (Ne.symm hab) hval' hn hm hk hW'
    exact ⟨C, C.good_double_gen hA3 (Ne.symm hab) d2 hval' hn hm hk hW' C1 hag⟩
  obtain ⟨C, C1, hag⟩ := hA2 s t x y Φ a b R hab hval hm hn hk hW
  exact ⟨C, C.good_two_gen hA3 hab d1 d2 hval hm hn hk hW C1 hag⟩

namespace TB
variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- **`(B)` for `x = {c + c, c^n}`, `n ≥ 6`**, from `(A)` and `(B)` at `[cc, 1̂]` (type two). -/
theorem good_one_double (hA3 : HA3 α β) (hA2 : HA2 α β) {c : Multiset α} {n : ℕ} (hn : 6 ≤ n)
    (hx : x.blocks = (c + c) ::ₘ Multiset.replicate n c) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  obtain ⟨n2, rfl⟩ : ∃ n2, n = n2 + 2 := ⟨n - 2, by omega⟩
  have hW : x.blocks = c ::ₘ c ::ₘ ((c + c) ::ₘ Multiset.replicate n2 c) := by
    rw [hx]; simp only [Multiset.replicate_succ]
    rw [Multiset.cons_swap (c + c) c, Multiset.cons_swap (c + c) c]
  have hcx : c ∈ x.blocks := by rw [hx]; simp
  have hc0 : c ≠ 0 := x.blocks_ne_zero c hcx
  have hcc : c + c ≠ c := by
    intro e; apply hc0
    have : c + c = c + 0 := by rw [add_zero]; exact e
    exact add_left_cancel this
  have hup : (upMap x (atomP hW)).1.blocks = (c + c) ::ₘ ((c + c) ::ₘ Multiset.replicate n2 c) :=
    upMap_atomP hW
  have hval : ∀ u ∈ (upMap x (atomP hW)).1.blocks, u = c + c ∨ u = c := by
    intro u hu
    rw [hup] at hu
    simp only [Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · left; rfl
    · left; rfl
    · right; exact Multiset.eq_of_mem_replicate hu
  have k1 : 2 ≤ (upMap x (atomP hW)).1.blocks.count (c + c) := by
    rw [hup, Multiset.count_cons_self, Multiset.count_cons_self]; omega
  have k2 : 2 ≤ (upMap x (atomP hW)).1.blocks.count c := by
    rw [hup, Multiset.count_cons_of_ne (Ne.symm hcc), Multiset.count_cons_of_ne (Ne.symm hcc),
      Multiset.count_replicate_self]; omega
  have k3 : 6 ≤ (upMap x (atomP hW)).1.blocks.card := by rw [hup]; simp; omega
  obtain ⟨C', hall⟩ := two_all hA3 hA2 (restr Φ (upMap x (atomP hW))) hcc hval k1 k2 k3
  have hKb : (atomP hW).blocks = Multiset.replicate n2 {c} +
      ((c ::ₘ {c}) ::ₘ {{c + c}}) := by
    show (c ::ₘ {c}) ::ₘ ((c + c) ::ₘ Multiset.replicate n2 c).map (fun r => {r}) = _
    rw [Multiset.map_cons, Multiset.map_replicate, Multiset.add_comm (Multiset.replicate n2 _),
      Multiset.cons_add, Multiset.singleton_add]
  obtain ⟨hπc, hL⟩ := C.agree_cnt (atomP hW) hKb (by simp; omega) (C.good_atom hW) C'
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, sπ, add_zero] at hL
  -- `hL : {π' (c + c), π' (c + c)} = {π c + π c, π (c + c)}`
  have h1 : C'.π (c + c) = C.π c + C.π c := by
    have : C.π c + C.π c ∈ C'.π (c + c) ::ₘ {C'.π (c + c)} := by rw [hL]; simp
    simp at this; exact this.symm
  have h2 : C'.π (c + c) = C.π (c + c) := by
    have : C.π (c + c) ∈ C'.π (c + c) ::ₘ {C'.π (c + c)} := by rw [hL]; simp
    simp at this; exact this.symm
  have hag : ∀ G ∈ (atomP hW).blocks, C'.π G.sum = sπ C.π G := by
    intro G hG
    rw [hKb] at hG
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at hG
    rcases hG with hG | rfl | rfl
    · rw [Multiset.eq_of_mem_replicate hG]; simp [sπ, hπc]
    · simp [sπ, h1]
    · simp [sπ, h2]
  intro A
  by_cases h : ∃ G ∈ A.blocks, 2 ≤ G.count c
  · obtain ⟨G, hG, hc⟩ := h
    obtain ⟨G1, rfl⟩ := two_copies hc
    exact C.good_above _ A (atomP_le hW A hG) C' hag hall
  · push_neg at h
    apply C.good_le1
    refine exc_le_one_of hcc (fun u hu => ?_) ?_ A (fun G hG => by have := h G hG; omega)
    · rw [hx] at hu
      simp only [Multiset.mem_cons] at hu
      rcases hu with rfl | hu
      · left; rfl
      · right; exact Multiset.eq_of_mem_replicate hu
    · rw [hx]; simp [hcc, Ne.symm hcc, Multiset.mem_replicate]

/-- **`(B)` for `x = {a^k}`, `k ≥ 3`**, from `(B)` at `[aa, 1̂] = {a + a, a^(k-2)}`. -/
theorem good_type1_of {a : Multiset α} {k : ℕ} (hk : 3 ≤ k)
    (hx : x.blocks = a ::ₘ a ::ₘ Multiset.replicate k a)
    (hup_all : ∃ C' : TB (upMap x (atomP hx)).1 (Φ (upMap x (atomP hx))).1
      (restr Φ (upMap x (atomP hx))), ∀ A', C'.Good A') :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  obtain ⟨C', hall⟩ := hup_all
  have hKb : (atomP hx).blocks = Multiset.replicate k {a} + {a ::ₘ {a}} := by
    show (a ::ₘ {a}) ::ₘ (Multiset.replicate k a).map (fun r => {r}) = _
    rw [Multiset.map_replicate, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨hπa, hL⟩ := C.agree_cnt (atomP hx) hKb (by simp; omega) (C.good_atom hx) C'
  simp only [Multiset.map_singleton, Multiset.singleton_inj] at hL
  have hag : ∀ G ∈ (atomP hx).blocks, C'.π G.sum = sπ C.π G := by
    intro G hG
    rw [hKb] at hG
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hG
    rcases hG with hG | rfl
    · rw [Multiset.eq_of_mem_replicate hG]; simp [sπ, hπa]
    · exact hL
  intro A
  by_cases h : ∃ G ∈ A.blocks, 2 ≤ G.count a
  · obtain ⟨G, hG, hc⟩ := h
    obtain ⟨G1, rfl⟩ := two_copies hc
    exact C.good_above _ A (atomP_le hx A hG) C' hag hall
  · push_neg at h
    apply C.good_le1
    have h0 : exc A = 0 := by
      have : ∀ G ∈ A.blocks, G.card ≤ 1 := by
        intro G hG
        have hall' : ∀ u ∈ G, u = a := fun u hu => by
          have : u ∈ x.blocks := by
            rw [← A.sum_blocks]; exact Multiset.mem_of_le (Multiset.le_sum_of_mem hG) hu
          rw [hx] at this
          simp only [Multiset.mem_cons] at this
          rcases this with h' | h' | h'
          · exact h'
          · exact h'
          · exact Multiset.eq_of_mem_replicate h'
        have e : G = Multiset.replicate G.card a := Multiset.eq_replicate.mpr ⟨rfl, hall'⟩
        have := h G hG
        rw [e, Multiset.count_replicate_self] at this
        omega
      unfold exc
      rw [Multiset.sum_eq_zero_iff]
      intro m hm
      obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hm
      have := this G hG; omega
    omega

end TB

/-- The statement `(A)` for `{c + c, c^n}`, `n ≥ 5` (only the existence of a `TB`). -/
def HA21 (α β : Type*) [DecidableEq α] [DecidableEq β] : Prop :=
  ∀ (s' : Multiset α) (t' : Multiset β) (x' : MultisetPartition s') (y' : MultisetPartition t')
    (Φ' : Set.Ici x' ≃o Set.Ici y') (c : Multiset α) (n : ℕ), 5 ≤ n →
    x'.blocks = (c + c) ::ₘ Multiset.replicate n c → Nonempty (TB x' y' Φ')

namespace TB
variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- **`(B)` for `x = {a^k}`, `k ≥ 8`.** -/
theorem good_type1 (hA3 : HA3 α β) (hA2 : HA2 α β) (hA21 : HA21 α β) {a : Multiset α} {k : ℕ}
    (hk : 6 ≤ k) (hx : x.blocks = a ::ₘ a ::ₘ Multiset.replicate k a) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  have hup := upMap_atomP hx
  obtain ⟨C'⟩ := hA21 _ _ (upMap x (atomP hx)).1 (Φ (upMap x (atomP hx))).1
    (restr Φ (upMap x (atomP hx))) a k (by omega) hup
  exact C.good_type1_of (by omega) hx ⟨C', C'.good_one_double hA3 hA2 hk hup⟩

end TB

end two

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.TB.good_last
#print axioms OMA.S_oeis_a369713.TB.good_two_gen
#print axioms OMA.S_oeis_a369713.TB.good_double_gen
#print axioms OMA.S_oeis_a369713.TB.good_two
#print axioms OMA.S_oeis_a369713.TB.good_double
#print axioms OMA.S_oeis_a369713.two_all
#print axioms OMA.S_oeis_a369713.TB.good_one_gen
#print axioms OMA.S_oeis_a369713.TB.good_one_double
#print axioms OMA.S_oeis_a369713.TB.good_type1
