import ClassificationA

/-!
# Theorem B of the interval classification: crossings of types (3) and (4)

Propositions 6.6 and 6.7 of the paper, with the shared vocabulary `SplitOff` (a union of
components) and `NineKind` (the nine small components of Theorem 1.2).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

/-! ### Components and crossings: shared vocabulary for Theorem B -/

section vocab

variable {α : Type*} [DecidableEq α]

/-- `K` is a union of components of `Z`: `Z = K + R`, and no member of `R` shares two or more
elements (with multiplicity) with a member of `K`. -/
def SplitOff (Z K : Multiset (Multiset α)) : Prop :=
  ∃ R : Multiset (Multiset α), Z = K + R ∧ ∀ A ∈ R, ∀ B ∈ K, (A ∩ B).card ≤ 1

/-- The nine small components of Theorem 1.2. -/
def NineKind (K : Multiset (Multiset α)) : Prop :=
  (∃ u, K = {{u, u, u, u, u}}) ∨ (∃ u, K = {{u, u, u}, {u, u}}) ∨
  (∃ u, K = {{u, u, u}, {u, u, u}}) ∨ (∃ u, K = {{u, u, u, u}, {u, u}}) ∨
  (∃ u v, u ≠ v ∧ K = {{u, u, v}, {u, u}}) ∨ (∃ u v, u ≠ v ∧ K = {{u, u, v}, {u, v}}) ∨
  (∃ u v, u ≠ v ∧ K = {{u, u, v}, {u, v, v}}) ∨
  (∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ K = {{u, u, v}, {u, u, w}}) ∨
  (∃ u v, u ≠ v ∧ K = {{u, u, v}, {u, u, v}})

end vocab

section tools

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem two_mul_card_le_sum {N : Multiset (Multiset α)} (h : ∀ B ∈ N, 2 ≤ B.card) :
    2 * N.card ≤ N.sum.card := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons B N ih =>
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
    have h1 := h B (Multiset.mem_cons_self B N)
    have h2 := ih (fun C hC => h C (Multiset.mem_cons_of_mem hC))
    omega

/-- Upper elements of a simple `⟨D⟩` of rank `|D|`: `⟨D + c⟩` or `⟨D, m⟩` with `|m| = 2`. -/
theorem up_simple {N : Multiset (Multiset α)} (hN : ∀ B ∈ N, 2 ≤ B.card) {D : Multiset α}
    (hD : Pack {D} N) (hrk : N.sum.card - N.card = D.card) :
    (∃ c, N = {c ::ₘ D}) ∨ (∃ m : Multiset α, m.card = 2 ∧ N = {D, m}) := by
  obtain ⟨B, hB, hDB⟩ := pack_block_le hD (Multiset.mem_singleton_self D)
  obtain ⟨N', rfl⟩ := Multiset.exists_cons_of_mem hB
  have hN' : ∀ C ∈ N', 2 ≤ C.card := fun C hC => hN C (Multiset.mem_cons_of_mem hC)
  have h2 := two_mul_card_le_sum hN'
  have hBD := Multiset.card_le_card hDB
  have hB2 := hN B (Multiset.mem_cons_self _ _)
  rw [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons] at hrk
  obtain ⟨E, hE⟩ := Multiset.le_iff_exists_add.mp hDB
  have hcE : B.card = D.card + E.card := by rw [hE, Multiset.card_add]
  rcases Nat.eq_zero_or_pos N'.card with h0 | hpos
  · have hN'0 : N' = 0 := Multiset.card_eq_zero.mp h0
    subst hN'0
    simp at hrk
    have hE1 : E.card = 1 := by omega
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp hE1
    left
    refine ⟨c, ?_⟩
    rw [hE, Multiset.cons_zero, Multiset.singleton_inj, ← Multiset.singleton_add, add_comm]
  · right
    have hE0 : E.card = 0 := by omega
    have hn1 : N'.card = 1 := by omega
    obtain ⟨m, rfl⟩ := Multiset.card_eq_one.mp hn1
    have hm : m.card = 2 := by simp at hrk h2; omega
    refine ⟨m, hm, ?_⟩
    rw [hE, Multiset.card_eq_zero.mp hE0, add_zero]
    rfl

theorem atom_of_pure {N : Multiset (Multiset α)} {u : α} (hpure : ∀ B ∈ N, ∀ a ∈ B, a = u)
    {D : Multiset α} (hD : Pack {D} N) (h2 : D.card = 2) : D = {u, u} := by
  have := all_u_of_pack hD hpure D (Multiset.mem_singleton_self D)
  rw [Multiset.eq_replicate.mpr ⟨h2, this⟩]
  rfl

theorem iic_eq_of_nonunit {s : Multiset α} {x : MultisetPartition s} {a b : Set.Iic x}
    (h : nonunit a.1.blocks = nonunit b.1.blocks) : a = b :=
  Subtype.ext (eq_of_nonunit_eq h)

theorem iic_le_iff {s : Multiset α} {x : MultisetPartition s} (a b : Set.Iic x) :
    a ≤ b ↔ Pack (nonunit a.1.blocks) (nonunit b.1.blocks) :=
  Subtype.coe_le_coe.symm.trans (le_iff_pack a.1 b.1)

theorem exists_below_of {s : Multiset α} {x : MultisetPartition s} (z : Set.Iic x)
    (N : Multiset (Multiset α)) (hN : ∀ E ∈ N, 2 ≤ E.card) (hp : Pack N (nonunit z.1.blocks)) :
    ∃ w : Set.Iic x, w ≤ z ∧ nonunit w.1.blocks = N := by
  have hs : N.sum ≤ s := hp.sum_le.trans (nonunit_sum_le z.1)
  have hn := nonunit_ofNonunit s N hN hs
  have hle : ofNonunit s N hN hs ≤ z.1 := by
    rw [le_iff_pack, hn]; exact hp
  exact ⟨⟨ofNonunit s N hN hs, le_trans hle z.2⟩, hle, hn⟩

theorem inter_card_le_of_pure {A B : Multiset α} {u : α} (hB : ∀ a ∈ B, a = u) :
    (A ∩ B).card ≤ A.count u := by
  have hAB : ∀ a ∈ A ∩ B, a = u := fun a ha => hB a (Multiset.mem_of_le Multiset.inter_le_right ha)
  have e := Multiset.eq_replicate.mpr ⟨rfl, hAB⟩
  have : (A ∩ B).count u ≤ A.count u := Multiset.count_le_of_le u Multiset.inter_le_left
  rw [e, Multiset.count_replicate_self] at this
  exact this

theorem rep_le_count {a : α} {C : Multiset α} {n : ℕ} (h : n ≤ C.count a) :
    Multiset.replicate n a ≤ C :=
  Multiset.le_count_iff_replicate_le.mp h

theorem pack_two_members' {W : Multiset (Multiset α)} {B C A1 A2 : Multiset α} (hB : B ∈ W)
    (hC : C ∈ W.erase B) (h1 : A1 ≤ B) (h2 : A2 ≤ C) : Pack {A1, A2} W := by
  rw [Multiset.pair_comm]
  exact pack_two_members hB hC h2 h1

theorem pack_two_members_gen {W : Multiset (Multiset α)} {B C : Multiset α} (hB : B ∈ W)
    (hC : C ∈ W.erase B) {N1 N2 : Multiset (Multiset α)} (h1 : N1.sum ≤ B) (h2 : N2.sum ≤ C) :
    Pack (N1 + N2) W := by
  have hW : W = B ::ₘ C ::ₘ (W.erase B).erase C := by
    rw [Multiset.cons_erase hC, Multiset.cons_erase hB]
  rw [hW]
  exact pack_two _ h1 h2

theorem pack_three_members {W : Multiset (Multiset α)} {B C E A1 A2 A3 : Multiset α} (hB : B ∈ W)
    (hC : C ∈ W.erase B) (hE : E ∈ (W.erase B).erase C) (h1 : A1 ≤ B) (h2 : A2 ≤ C)
    (h3 : A3 ≤ E) : Pack {A1, A2, A3} W := by
  have hW : W = B ::ₘ C ::ₘ E ::ₘ ((W.erase B).erase C).erase E := by
    rw [Multiset.cons_erase hE, Multiset.cons_erase hC, Multiset.cons_erase hB]
  rw [hW]
  have := pack_cons (N1 := {A1}) (F := B)
    (pack_two (N1 := {A2}) (N2 := {A3}) (F1 := C) (F2 := E) (((W.erase B).erase C).erase E)
      (by rw [Multiset.sum_singleton]; exact h2) (by rw [Multiset.sum_singleton]; exact h3))
    (by rw [Multiset.sum_singleton]; exact h1)
  simp only [Multiset.insert_eq_cons, Multiset.singleton_add] at this ⊢
  exact this

/-- The rank of `B ::ₘ N'`. -/
theorem rk_cons_ge {N' : Multiset (Multiset α)} (hN' : ∀ C ∈ N', 2 ≤ C.card) (B : Multiset α) :
    (B ::ₘ N').sum.card - (B ::ₘ N').card + 1 ≥ B.card + N'.card := by
  have := two_mul_card_le_sum hN'
  rw [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons]
  omega

omit [DecidableEq α] in
theorem pure_of_le_rep {D : Multiset α} {u : α} {n : ℕ} (h : D ≤ Multiset.replicate n u) :
    ∀ a ∈ D, a = u := fun _ ha => Multiset.eq_of_mem_replicate (Multiset.mem_of_le h ha)

/-- Q-members of twin pairs have a block of size two. -/
theorem twinOf_Q_two {γ : Type*} {k : ℕ} {P Q : Multiset (Multiset γ)} (h : TwinOf k P Q) :
    ∃ D ∈ Q, D.card = 2 := by
  rcases h with ⟨-, u, -, rfl⟩ | ⟨-, u, v, -, -, rfl⟩ | ⟨-, u, -, rfl⟩ <;>
    exact ⟨{u, u}, by simp, rfl⟩

theorem twinOf_P_card {γ : Type*} {k : ℕ} {P Q : Multiset (Multiset γ)} (h : TwinOf k P Q) :
    P.card = 1 := by
  rcases h with ⟨-, u, rfl, -⟩ | ⟨-, u, v, -, rfl, -⟩ | ⟨-, u, rfl, -⟩ <;> rfl

theorem twinOf_Q_card {γ : Type*} {k : ℕ} {P Q : Multiset (Multiset γ)} (h : TwinOf k P Q) :
    Q.card = 2 := by
  rcases h with ⟨-, u, -, rfl⟩ | ⟨-, u, v, -, -, rfl⟩ | ⟨-, u, -, rfl⟩ <;> rfl

theorem uuv_eq {γ : Type*} [DecidableEq γ] {u v u' v' : γ} (huv : u ≠ v) (huv' : u' ≠ v')
    (h : ({u', u', v'} : Multiset γ) = {u, u, v}) : u' = u ∧ v' = v := by
  have hc := congrArg (Multiset.count u') h
  have hu : u' = u := by
    by_contra hne
    simp [Multiset.count_cons, Multiset.count_singleton, hne, Ne.symm huv'] at hc
    split_ifs at hc <;> omega
  subst hu
  refine ⟨rfl, ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at h
  exact h

/-- The twin pair at a simple `⟨u²c⟩` is of type `(2,1)` with partner `⟨u², uc⟩`. -/
theorem twinOf_uuc {u c : α} (hc : c ≠ u) {k : ℕ} {Q : Multiset (Multiset α)}
    (h : TwinOf k {{u, u, c}} Q) : k = 1 ∧ Q = {{u, u}, {u, c}} := by
  rcases h with ⟨hk, u', h1, -⟩ | ⟨hk, u', v', huv', h1, rfl⟩ | ⟨hk, u', h1, -⟩
  · exfalso
    have := congrArg (Multiset.count c) (Multiset.singleton_inj.mp h1)
    have h2 := congrArg (Multiset.count u) (Multiset.singleton_inj.mp h1)
    by_cases hcu' : c = u'
    · subst hcu'
      simp [Multiset.count_cons, hc, Ne.symm hc] at h2
    · simp [Multiset.count_cons, hcu', hc] at this
  · obtain ⟨rfl, rfl⟩ := uuv_eq (Ne.symm hc) huv' (Multiset.singleton_inj.mp h1).symm
    exact ⟨hk, rfl⟩
  · exfalso
    have := congrArg Multiset.card (Multiset.singleton_inj.mp h1)
    simp at this

end tools

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section excl

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem shape_k1 {w c : β} (hc : c ≠ w) {k : ℕ} (hk : k = 3 ∨ k = 4) :
    shape (c ::ₘ Multiset.replicate k w) = {k, 1} := by
  have h0 : g2 w c 0 = w := by simp [g2]
  have h1 : g2 w c 1 = c := by simp [g2]
  have e : c ::ₘ Multiset.replicate k w = (P2 k 1).map (g2 w c) := by
    rw [P2_map, h0, h1, Multiset.replicate_one, add_comm, Multiset.singleton_add]
  rw [e, shape_map_inj (g2_injective (Ne.symm hc))]
  rcases hk with rfl | rfl <;> decide

theorem simple_of_single {s : Multiset α} {z : MultisetPartition s} {D : Multiset α}
    (h : nonunit z.blocks = {D}) : IsSimple z := by
  unfold IsSimple; rw [h]; rfl

theorem rep_add_rep2 (w : β) {k : ℕ} (hk : 1 ≤ k) :
    Multiset.replicate (k - 1) w + Multiset.replicate 2 w = Multiset.replicate (k + 1) w := by
  rw [← Multiset.replicate_add]; congr 1; omega

theorem sum_pair (A B : Multiset β) : ({A, B} : Multiset (Multiset β)).sum = A + B := by
  simp [Multiset.insert_eq_cons]

theorem mem_pair2 {γ : Type*} {X A B : γ} (h : X ∈ ({A, B} : Multiset γ)) : X = A ∨ X = B := by
  simpa [Multiset.insert_eq_cons] using h

/-- If `Φ⁻¹` maps a simple element of shape `(k,1)` (`k = 3, 4`) of `↓y` to a non-simple one,
`x` or `y` is not normal (Lemma 6.4 for `Φ⁻¹`). -/
theorem not_simple_preimage {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) {w c : β} (hcw : c ≠ w)
    {k : ℕ} (hk : k = 3 ∨ k = 4) (r : Set.Iic x)
    (hc : nonunit (Φ r).1.blocks = {c ::ₘ Multiset.replicate k w}) : IsSimple r.1 := by
  have hsh : shape (c ::ₘ Multiset.replicate k w) = {3, 1} ∨
      shape (c ::ₘ Multiset.replicate k w) = {4, 1} := by
    rcases hk with rfl | rfl
    · exact Or.inl (shape_k1 hcw (Or.inl rfl))
    · exact Or.inr (shape_k1 hcw (Or.inr rfl))
  by_contra hrs
  apply (lemmaS2 hxN hyN Φ).2 (Φ r) _ hc hsh
  intro hiff
  apply hrs
  have := hiff.mp (simple_of_single hc)
  simpa using this

/-- **Exclusion by a pure upper element.** Under a crossing `(⟨u^k⟩, ⟨u^{k-1}, u²⟩)` onto
`(⟨w^{k-1}, w²⟩, ⟨w^k⟩)` (`k = 3, 4`), no non-simple `r ≥ q` of rank `k` all of whose members
are powers of `u` and that is not above `p` lies below `x`. -/
theorem pure_excl {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) {u : α} {w : β} {k : ℕ}
    (hk : k = 3 ∨ k = 4) (p q r : Set.Iic x)
    (hΦp : nonunit (Φ p).1.blocks = {Multiset.replicate (k - 1) w, Multiset.replicate 2 w})
    (hΦq : nonunit (Φ q).1.blocks = {Multiset.replicate k w})
    (hpure : ∀ B ∈ nonunit r.1.blocks, ∀ a ∈ B, a = u) (hrk : rk r.1 = k) (hqr : q ≤ r)
    (hpr : ¬ p ≤ r) (hrs : ¬ IsSimple r.1) : False := by
  have hk3 : 3 ≤ k := by omega
  have hN := nonunit_two (Φ r).1
  have hqN : Pack {Multiset.replicate k w} (nonunit (Φ r).1.blocks) := by
    rw [← hΦq]; exact (iic_le_iff _ _).mp (Φ.monotone hqr)
  have hrkN : (nonunit (Φ r).1.blocks).sum.card - (nonunit (Φ r).1.blocks).card =
      (Multiset.replicate k w).card := by
    rw [Multiset.card_replicate, ← rk_of_nonunit (Φ r).1 rfl, rk_iso_iic, hrk]
  have hpr' : ¬ Pack (nonunit (Φ p).1.blocks) (nonunit (Φ r).1.blocks) := fun h =>
    hpr ((Φ.le_iff_le).mp ((iic_le_iff _ _).mpr h))
  rcases up_simple hN hqN hrkN with ⟨c, hc⟩ | ⟨m, hm2, hm⟩
  · by_cases hcw : c = w
    · subst hcw
      apply hpr'
      rw [hc, hΦp, pack_singleton_iff, sum_pair, rep_add_rep2 c (k := k) (by omega),
        ← Multiset.replicate_succ]
    · exact hrs (not_simple_preimage hxN hyN Φ hcw hk r hc)
  · by_cases hmw : m = Multiset.replicate 2 w
    · apply hpr'
      rw [hm, hΦp, hmw]
      exact pack_pair' (rep_le (by omega)) le_rfl
    · have hP1 : Pack {Multiset.replicate 2 w} (nonunit (Φ r).1.blocks) := by
        rw [hm]
        exact pack_single_iff.mpr ⟨Multiset.replicate k w, by simp [Multiset.insert_eq_cons],
          rep_le (by omega)⟩
      have hP2 : Pack {m} (nonunit (Φ r).1.blocks) := by
        rw [hm]
        exact pack_single_iff.mpr ⟨m, by simp [Multiset.insert_eq_cons], le_rfl⟩
      obtain ⟨a1, ha1, hna1⟩ := exists_below_of (Φ r) _ (by simp) hP1
      obtain ⟨a2, ha2, hna2⟩ := exists_below_of (Φ r) _ (by simp [hm2]) hP2
      have key : ∀ a : Set.Iic y, a ≤ Φ r → rk a.1 = 1 →
          nonunit (Φ.symm a).1.blocks = {{u, u}} := by
        intro a ha hra
        have hb : Φ.symm a ≤ r := (Φ.symm_apply_le).mpr ha
        have hrb : rk (Φ.symm a).1 = 1 := by rw [rk_iso_iic Φ.symm a, hra]
        obtain ⟨P, hP2', hP⟩ := rank_one_form _ hrb
        have hPr : Pack {P} (nonunit r.1.blocks) := by
          rw [← hP]; exact (iic_le_iff _ _).mp hb
        rw [hP, atom_of_pure hpure hPr hP2']
      have e1 := key a1 ha1 (by rw [rk_single hna1]; simp)
      have e2 := key a2 ha2 (by rw [rk_single hna2, hm2])
      have := Φ.symm.injective (iic_eq_of_nonunit (e1.trans e2.symm))
      rw [this, hna2] at hna1
      exact hmw (Multiset.singleton_inj.mp hna1)

/-- **Exclusion of `⟨c u^k⟩`** under the same crossing. -/
theorem simple_excl {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) {u : α} {w : β} {k : ℕ}
    (hk : k = 3 ∨ k = 4) (p q : Set.Iic x)
    (hp : nonunit p.1.blocks = {Multiset.replicate k u})
    (hq : nonunit q.1.blocks = {Multiset.replicate (k - 1) u, Multiset.replicate 2 u})
    (hΦp : nonunit (Φ p).1.blocks = {Multiset.replicate (k - 1) w, Multiset.replicate 2 w})
    (hΦq : nonunit (Φ q).1.blocks = {Multiset.replicate k w}) {c : α} (hc : c ≠ u) :
    ¬ Pack {c ::ₘ Multiset.replicate k u} (nonunit x.blocks) := by
  intro hP
  have hk3 : 3 ≤ k := by omega
  obtain ⟨e, he⟩ := exists_below _ (by simp; omega) hP
  have hpe : p ≤ e := by
    rw [iic_le_iff, hp, he]
    exact pack_single_iff.mpr ⟨_, Multiset.mem_singleton_self _, Multiset.le_cons_self _ _⟩
  have hsh : shape (c ::ₘ Multiset.replicate k u) = {3, 1} ∨
      shape (c ::ₘ Multiset.replicate k u) = {4, 1} := by
    rcases hk with rfl | rfl
    · exact Or.inl (shape_k1 hc (Or.inl rfl))
    · exact Or.inr (shape_k1 hc (Or.inr rfl))
  have hs : IsSimple (Φ e).1 := by
    by_contra hns
    exact (lemmaS2 hxN hyN Φ).1 e _ he hsh (fun hiff => hns (hiff.mp (simple_of_single he)))
  obtain ⟨T, hT⟩ := Multiset.card_eq_one.mp hs
  have hT2 := two_le_of_nonunit (Φ e).1 T (by rw [hT]; simp)
  have hrk := rk_iso_iic Φ e
  rw [rk_single hT, rk_single he] at hrk
  simp at hrk
  have hTc : T.card = k + 1 := by omega
  have h1 : Pack (nonunit (Φ p).1.blocks) {T} := by
    rw [← hT]; exact (iic_le_iff _ _).mp (Φ.monotone hpe)
  rw [hΦp, pack_singleton_iff, sum_pair, rep_add_rep2 w (by omega)] at h1
  have hTe : T = Multiset.replicate (k + 1) w :=
    (Multiset.eq_of_le_of_card_le h1 (by simp [hTc])).symm
  have h2 : Φ q ≤ Φ e := by
    rw [iic_le_iff, hΦq, hT, hTe, pack_singleton_iff, Multiset.sum_singleton]
    exact rep_le (by omega)
  have h3 := (iic_le_iff _ _).mp ((Φ.le_iff_le).mp h2)
  rw [hq, he, pack_singleton_iff, sum_pair, rep_add_rep2 u (by omega)] at h3
  have := Multiset.count_le_of_le u h3
  simp [Multiset.count_cons, hc, Ne.symm hc] at this

/-- **Exclusion of `⟨u²c, u²⟩`** under a crossing of type (3). -/
theorem excl_uuc {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) {u : α} {w : β}
    (p q : Set.Iic x)
    (hp : nonunit p.1.blocks = {Multiset.replicate 3 u})
    (hq : nonunit q.1.blocks = {Multiset.replicate 2 u, Multiset.replicate 2 u})
    (hΦp : nonunit (Φ p).1.blocks = {Multiset.replicate 2 w, Multiset.replicate 2 w})
    (hΦq : nonunit (Φ q).1.blocks = {Multiset.replicate 3 w}) {c : α} (hc : c ≠ u) :
    ¬ Pack {{u, u, c}, {u, u}} (nonunit x.blocks) := by
  intro hP
  obtain ⟨r, hr⟩ := exists_below _ (by
    intro E hE; rcases mem_pair2 hE with rfl | rfl <;> simp) hP
  have hqr : q ≤ r := by
    rw [iic_le_iff, hq, hr]; exact pack_pair' (uu_le_uuv u c) le_rfl
  have hrk : rk r.1 = 3 := by rw [rk_of_nonunit r.1 hr]; simp
  have hN := nonunit_two (Φ r).1
  have hqN : Pack {Multiset.replicate 3 w} (nonunit (Φ r).1.blocks) := by
    rw [← hΦq]; exact (iic_le_iff _ _).mp (Φ.monotone hqr)
  have hrkN : (nonunit (Φ r).1.blocks).sum.card - (nonunit (Φ r).1.blocks).card =
      (Multiset.replicate 3 w).card := by
    rw [Multiset.card_replicate, ← rk_of_nonunit (Φ r).1 rfl, rk_iso_iic, hrk]
  have hrs : ¬ IsSimple r.1 := by unfold IsSimple; rw [hr]; simp
  rcases up_simple hN hqN hrkN with ⟨c', hc'⟩ | ⟨m, hm2, hm⟩
  · by_cases hcw : c' = w
    · subst hcw
      have h1 : Φ p ≤ Φ r := by
        rw [iic_le_iff, hΦp, hc', pack_singleton_iff, sum_pair, ← Multiset.replicate_add,
          ← Multiset.replicate_succ]
      have h2 := (iic_le_iff _ _).mp ((Φ.le_iff_le).mp h1)
      rw [hp, hr] at h2
      obtain ⟨F, hF, hle⟩ := pack_single_iff.mp h2
      have := Multiset.count_le_of_le u hle
      rcases mem_pair2 hF with rfl | rfl <;> simp [Multiset.count_cons, hc, Ne.symm hc] at this
    · exact hrs (not_simple_preimage hxN hyN Φ hcw (Or.inl rfl) r hc')
  · obtain ⟨a, har, ha⟩ := exists_below_of r {{u, u, c}} (by simp) (by
      rw [hr]; exact pack_single_iff.mpr ⟨_, by simp [Multiset.insert_eq_cons], le_rfl⟩)
    have hra : rk a.1 = 2 := by rw [rk_single ha]; simp
    by_cases hsa : IsSimple (Φ a).1
    · obtain ⟨E, hE⟩ := Multiset.card_eq_one.mp hsa
      have hE2 := two_le_of_nonunit (Φ a).1 E (by rw [hE]; simp)
      have hrE := rk_iso_iic Φ a
      rw [rk_single hE, hra] at hrE
      have h1 := (iic_le_iff _ _).mp (Φ.monotone har)
      rw [hE, hm] at h1
      obtain ⟨F, hF, hle⟩ := pack_single_iff.mp h1
      rcases mem_pair2 hF with rfl | rfl
      · have hEe : E = Multiset.replicate 3 w :=
          Multiset.eq_of_le_of_card_le hle (by simp; omega)
        have := Φ.injective (iic_eq_of_nonunit (hE.trans (hEe ▸ hΦq.symm)))
        rw [this, hq] at ha
        have := congrArg Multiset.card ha
        simp at this
      · have := Multiset.card_le_card hle
        omega
    · have hmul : IsMulti (Φ a).1 := by
        rcases simple_or_multi (p := (Φ a).1) (by rw [rk_iso_iic, hra]; omega) with h | h
        · exact absurd h hsa
        · exact h
      obtain ⟨q', k, T1, T2⟩ := theoremA_simple hxN hyN Φ a ha hmul
      rw [ha] at T1
      obtain ⟨rfl, hq'⟩ := twinOf_uuc hc T1
      have hq'r : q' ≤ r := by
        rw [iic_le_iff, hq', hr, Multiset.pair_comm]
        exact pack_pair' (uv_le_uuv u c) le_rfl
      rcases T2 with ⟨h, -⟩ | ⟨-, u', v', huv', h1, -⟩ | ⟨h, -⟩
      · omega
      · have h2 := (iic_le_iff _ _).mp (Φ.monotone hq'r)
        rw [h1, hm] at h2
        obtain ⟨F, hF, hle⟩ := pack_single_iff.mp h2
        rcases mem_pair2 hF with rfl | rfl
        · have hp' := pure_of_le_rep hle
          have e1 := hp' u' (by simp [Multiset.insert_eq_cons])
          have e2 := hp' v' (by simp [Multiset.insert_eq_cons])
          exact huv' (e1.trans e2.symm)
        · have := Multiset.card_le_card hle
          simp [hm2] at this
      · omega

end excl

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section props

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem cons_rep_le {a u : α} {P : Multiset α} {n : ℕ} (ha : a ∈ P) (hau : a ≠ u)
    (h : Multiset.replicate n u ≤ P) : a ::ₘ Multiset.replicate n u ≤ P := by
  rw [Multiset.le_iff_count]; intro b
  have h1 := Multiset.le_iff_count.mp h b
  rcases eq_or_ne b a with rfl | hba
  · have := Multiset.count_pos.mpr ha
    simp [Multiset.count_replicate, Ne.symm hau]
    omega
  · rw [Multiset.count_cons_of_ne hba]; exact h1

theorem uuc_le {u c : α} {C : Multiset α} (h2 : 2 ≤ C.count u) (hc : c ∈ C) (hcu : c ≠ u) :
    ({u, u, c} : Multiset α) ≤ C := by
  rw [Multiset.le_iff_count]; intro a
  have hcC := Multiset.count_pos.mpr hc
  rcases eq_or_ne a u with rfl | hau
  · simp [Multiset.insert_eq_cons, Multiset.count_cons, Ne.symm hcu]; omega
  · rcases eq_or_ne a c with rfl | hac
    · simp [Multiset.insert_eq_cons, Multiset.count_cons, hau]; omega
    · simp [Multiset.insert_eq_cons, Multiset.count_cons, hau, hac]

theorem pure_eq {P : Multiset α} {u : α} (h : ∀ a ∈ P, a = u) :
    P = Multiset.replicate P.card u := Multiset.eq_replicate.mpr ⟨rfl, h⟩

theorem splitOff_of_pure {Z K R : Multiset (Multiset α)} {u : α} (hZ : Z = K + R)
    (hK : ∀ B ∈ K, ∀ a ∈ B, a = u) (hR : ∀ A ∈ R, A.count u ≤ 1) : SplitOff Z K :=
  ⟨R, hZ, fun A hA B hB => (inter_card_le_of_pure (hK B hB)).trans (hR A hA)⟩

theorem sum_triple (A B C : Multiset α) : ({A, B, C} : Multiset (Multiset α)).sum = A + B + C := by
  simp [Multiset.insert_eq_cons, add_assoc]

theorem eq_one_add (P : Multiset α) (Z : Multiset (Multiset α)) (hP : P ∈ Z) :
    Z = {P} + Z.erase P := by
  rw [Multiset.singleton_add, Multiset.cons_erase hP]

theorem eq_two_add (P C : Multiset α) (Z : Multiset (Multiset α)) (hP : P ∈ Z)
    (hC : C ∈ Z.erase P) : Z = {P, C} + (Z.erase P).erase C := by
  rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_erase hC,
    Multiset.cons_erase hP]

theorem pure_pair {P C : Multiset α} {u : α} (hP : ∀ a ∈ P, a = u) (hC : ∀ a ∈ C, a = u) :
    ∀ B ∈ ({P, C} : Multiset (Multiset α)), ∀ a ∈ B, a = u := by
  intro B hB
  rcases mem_pair2 hB with rfl | rfl
  · exact hP
  · exact hC

theorem not_pack_big {A : Multiset α} {W : Multiset (Multiset α)} (hW : ∀ F ∈ W, F.card < A.card) :
    ¬ Pack {A} W := by
  intro h
  obtain ⟨F, hF, hle⟩ := pack_single_iff.mp h
  have := Multiset.card_le_card hle
  have := hW F hF
  omega

/-- **Proposition 6.6 (crossing of type (3)).** If `x`, `y` are in normal form and `Φ` crosses at
`(⟨u³⟩, ⟨u², u²⟩)`, the component of `x` containing `u³` is `⟨u⁵⟩`, `⟨u³, u²⟩` or `⟨u³, u³⟩`. -/
theorem prop66 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (p q : Set.Iic x) {u : α}
    (hp : nonunit p.1.blocks = {{u, u, u}}) (hq : nonunit q.1.blocks = {{u, u}, {u, u}})
    (hcr : TwinOf 0 (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    ∃ K : Multiset (Multiset α),
      (K = {{u, u, u, u, u}} ∨ K = {{u, u, u}, {u, u}} ∨ K = {{u, u, u}, {u, u, u}}) ∧
      SplitOff (nonunit x.blocks) K := by
  obtain ⟨w, h1, h2⟩ : ∃ w : β, nonunit (Φ q).1.blocks = {{w, w, w}} ∧
      nonunit (Φ p).1.blocks = {{w, w}, {w, w}} := by
    rcases hcr with ⟨-, w, h1, h2⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨w, h1, h2⟩
    · omega
    · omega
  set Z := nonunit x.blocks with hZdef
  have hp' : nonunit p.1.blocks = {Multiset.replicate 3 u} := hp
  have hq' : nonunit q.1.blocks = {Multiset.replicate (3 - 1) u, Multiset.replicate 2 u} := hq
  have h1' : nonunit (Φ q).1.blocks = {Multiset.replicate 3 w} := h1
  have h2' : nonunit (Φ p).1.blocks = {Multiset.replicate (3 - 1) w, Multiset.replicate 2 w} := h2
  -- the three exclusions
  have S1 : ¬ Pack {Multiset.replicate 2 u, Multiset.replicate 2 u, Multiset.replicate 2 u} Z := by
    intro h
    have hN3 : ∀ E ∈ ({Multiset.replicate 2 u, Multiset.replicate 2 u,
        Multiset.replicate 2 u} : Multiset (Multiset α)), 2 ≤ E.card := by
      intro E hE
      simp [Multiset.insert_eq_cons] at hE
      rw [hE]; simp
    obtain ⟨r, hr⟩ := exists_below _ hN3 h
    refine pure_excl hxN hyN Φ (u := u) (Or.inl rfl) p q r h2' h1' ?_ ?_ ?_ ?_ ?_
    · rw [hr]; intro B hB a ha
      simp [Multiset.insert_eq_cons] at hB
      rcases hB with rfl | rfl | rfl <;> simpa using ha
    · rw [rk_of_nonunit r.1 hr]; simp [Multiset.insert_eq_cons]
    · rw [iic_le_iff, hq, hr]
      exact pack_of_le (pack_refl _) (Multiset.le_cons_self _ _)
    · rw [iic_le_iff, hp, hr]
      apply not_pack_big
      intro F hF; simp [Multiset.insert_eq_cons] at hF
      rcases hF with rfl | rfl | rfl <;> simp
    · unfold IsSimple; rw [hr]; simp
  have S2 : ∀ c, c ≠ u → ¬ Pack {{u, u, c}, {u, u}} Z := fun c hc =>
    excl_uuc hxN hyN Φ p q hp' hq h2 h1' hc
  have S3 : ∀ c, c ≠ u → ¬ Pack {c ::ₘ Multiset.replicate 3 u} Z := fun c hc =>
    simple_excl hxN hyN Φ (Or.inl rfl) p q hp' hq' h2' h1' hc
  -- the member above `u³`
  have hpx : Pack {Multiset.replicate 3 u} Z := by
    rw [← hp']; exact (le_iff_pack _ _).mp p.2
  obtain ⟨P, hP, hP3⟩ := pack_single_iff.mp hpx
  have hPpure : ∀ a ∈ P, a = u := by
    intro a ha
    by_contra hau
    exact S3 a hau (pack_single_iff.mpr ⟨P, hP, cons_rep_le ha hau hP3⟩)
  have hPe := pure_eq hPpure
  set n := P.card with hn
  have hcP : P.count u = n := by rw [hPe]; simp [hn]
  have hn3 : 3 ≤ n := by have := Multiset.count_le_of_le u hP3; simp at this; omega
  have hn6 : n < 6 := by
    by_contra h6
    apply S1
    apply pack_into_member hP
    rw [sum_triple, ← Multiset.replicate_add, ← Multiset.replicate_add, hPe]
    exact rep_le (by omega)
  -- the other members of `u`-degree at least two
  have hpureC : ∀ C ∈ Z.erase P, 2 ≤ C.count u → ∀ a ∈ C, a = u := by
    intro C hC h2 a ha
    by_contra hau
    exact S2 a hau (pack_two_members hP hC (uuc_le h2 ha hau) (rep2_le (C := P) (by omega)))
  have h4C : ∀ C ∈ Z.erase P, C.count u < 4 := by
    intro C hC
    by_contra h4
    apply S1
    have := pack_two_members_gen (N1 := {Multiset.replicate 2 u})
      (N2 := {Multiset.replicate 2 u, Multiset.replicate 2 u}) hP hC
      (by rw [Multiset.sum_singleton]; exact rep_le_count (by omega))
      (by rw [sum_pair, ← Multiset.replicate_add]; exact rep_le_count (by omega))
    simpa [Multiset.insert_eq_cons] using this
  have hbig : 4 ≤ n → ∀ C ∈ Z.erase P, C.count u < 2 := by
    intro h4 C hC
    by_contra h2
    apply S1
    have := pack_two_members_gen (N1 := {Multiset.replicate 2 u, Multiset.replicate 2 u})
      (N2 := {Multiset.replicate 2 u}) hP hC
      (by rw [sum_pair, ← Multiset.replicate_add]; exact rep_le_count (by omega))
      (by rw [Multiset.sum_singleton]; exact rep_le_count (by omega))
    simpa [Multiset.insert_eq_cons] using this
  have hnorm : n = 3 ∨ n = 4 → ∃ C ∈ Z.erase P, 2 ≤ C.count u := by
    intro hk
    have hmem : tb u u n 0 ∈ Z := by
      rw [tb, Multiset.replicate_zero, add_zero, ← hPe]; exact hP
    have := hxN.1 u u n 0 hk (Nat.zero_le 1) (Or.inl rfl) hmem
    rw [tb, Multiset.replicate_zero, add_zero, ← hPe] at this
    exact this
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5) with h3 | h4 | h5
  · obtain ⟨C, hC, hC2⟩ := hnorm (Or.inl h3)
    have hCp := hpureC C hC hC2
    have hCe := pure_eq hCp
    have hcC : C.count u = C.card := by rw [hCe]; simp
    have hC4 := h4C C hC
    have hR : ∀ A ∈ (Z.erase P).erase C, A.count u ≤ 1 := by
      intro A hA
      by_contra hA2
      apply S1
      exact pack_three_members hP hC hA (rep_le_count (by omega)) (rep_le_count (by omega))
        (rep_le_count (by omega))
    refine ⟨{P, C}, ?_, splitOff_of_pure (eq_two_add P C Z hP hC) (pure_pair hPpure hCp) hR⟩
    rw [hPe, hCe, h3]
    rcases (by omega : C.card = 2 ∨ C.card = 3) with e | e
    · right; left; rw [e]; rfl
    · right; right; rw [e]; rfl
  · exfalso
    obtain ⟨C, hC, hC2⟩ := hnorm (Or.inr h4)
    have := hbig (by omega) C hC
    omega
  · refine ⟨{P}, ?_, splitOff_of_pure (u := u) (eq_one_add P Z hP) ?_ ?_⟩
    · left; rw [hPe, h5]; rfl
    · intro B hB; rw [Multiset.mem_singleton.mp hB]; exact hPpure
    · intro A hA; have := hbig (by omega) A hA; omega

end props

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section prop67

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem card_le_of_two_members {N : Multiset (Multiset β)} (hN : ∀ B ∈ N, 2 ≤ B.card)
    {B1 B2 : Multiset β} (h1 : B1 ∈ N) (h2 : B2 ∈ N.erase B1) :
    B1.card + B2.card ≤ N.sum.card - N.card + 2 := by
  obtain ⟨N', hN'⟩ := Multiset.exists_cons_of_mem h1
  have h2' : B2 ∈ N' := by rw [hN', Multiset.erase_cons_head] at h2; exact h2
  obtain ⟨N'', rfl⟩ := Multiset.exists_cons_of_mem h2'
  subst hN'
  have hN'' : ∀ C ∈ N'', 2 ≤ C.card := fun C hC =>
    hN C (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hC))
  have := two_mul_card_le_sum hN''
  simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons]
  omega

/-- **The rank step of Proposition 6.7.** Under the crossing `(⟨u⁴⟩, ⟨u³, u²⟩)` onto
`(⟨w³, w²⟩, ⟨w⁴⟩)`, let `u⁴` be a member and `C` another member with `C_u = 2` and `|C| ≥ 3`.
Then `Φ⟨C⟩` is not simple. (If it were, `Φ⟨u³, C⟩` would be simple, so `⟨u³, C⟩` would be bad
and non-simple, but no twin partner has two members of size at least three.) -/
theorem lemmaK67 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) {u : α} {w : β}
    (p q : Set.Iic x)
    (hp : nonunit p.1.blocks = {Multiset.replicate 4 u})
    (hq : nonunit q.1.blocks = {Multiset.replicate 3 u, Multiset.replicate 2 u})
    (hΦp : nonunit (Φ p).1.blocks = {Multiset.replicate 3 w, Multiset.replicate 2 w})
    (hΦq : nonunit (Φ q).1.blocks = {Multiset.replicate 4 w}) {P C : Multiset α}
    (hP : P ∈ nonunit x.blocks) (hPe : P = Multiset.replicate 4 u) (hC : C ∈ (nonunit x.blocks).erase P)
    (hCu : C.count u = 2) (hC3 : 3 ≤ C.card) (e : Set.Iic x) (he : nonunit e.1.blocks = {C}) :
    ¬ IsSimple (Φ e).1 := by
  intro hs
  -- `s = ⟨C, u³⟩`
  have hsP : Pack {C, Multiset.replicate 3 u} (nonunit x.blocks) :=
    pack_two_members hP hC le_rfl (by rw [hPe]; exact rep_le (by omega))
  obtain ⟨s', hs'⟩ := exists_below _ (by
    intro E hE; rcases mem_pair2 hE with rfl | rfl
    · omega
    · simp) hsP
  have hqs : q ≤ s' := by
    rw [iic_le_iff, hq, hs', Multiset.pair_comm C]
    exact pack_pair' le_rfl (rep_le_count (by omega))
  have hes : e ≤ s' := by
    rw [iic_le_iff, he, hs']
    exact pack_single_iff.mpr ⟨C, by simp [Multiset.insert_eq_cons], le_rfl⟩
  -- the image `⟨C'⟩` of `⟨C⟩`
  obtain ⟨C', hC'⟩ := Multiset.card_eq_one.mp hs
  have hC'2 := two_le_of_nonunit (Φ e).1 C' (by rw [hC']; simp)
  have hrkC := rk_iso_iic Φ e
  rw [rk_single hC', rk_single he] at hrkC
  have hCC : C'.card = C.card := by omega
  -- `C'` has `w`-degree at most two
  have hw2 : C'.count w ≤ 2 := by
    by_contra hgt
    obtain ⟨g, hg, hng⟩ := exists_below_of (Φ e) {Multiset.replicate 3 w} (by simp) (by
      rw [hC']
      exact pack_single_iff.mpr ⟨C', Multiset.mem_singleton_self _, rep_le_count (by omega)⟩)
    have hgp : g ≤ Φ p := by
      rw [iic_le_iff, hng, hΦp]
      exact pack_single_iff.mpr ⟨_, by simp [Multiset.insert_eq_cons], le_rfl⟩
    have hfp : Φ.symm g ≤ p := (Φ.symm_apply_le).mpr hgp
    have hfe : Φ.symm g ≤ e := (Φ.symm_apply_le).mpr hg
    have hrf : rk (Φ.symm g).1 = 2 := by rw [rk_iso_iic Φ.symm g, rk_single hng]; simp
    set M := nonunit (Φ.symm g).1.blocks with hM
    have h1 : Pack M {Multiset.replicate 4 u} := by rw [← hp]; exact (iic_le_iff _ _).mp hfp
    have h2 : Pack M {C} := by rw [← he]; exact (iic_le_iff _ _).mp hfe
    have hall := all_u_of_pack h1 (by
      intro F hF a ha
      rw [Multiset.mem_singleton.mp hF] at ha
      exact Multiset.eq_of_mem_replicate ha)
    have hsum : ∀ a ∈ M.sum, a = u := by
      intro a ha
      obtain ⟨B, hB, haB⟩ := Multiset.mem_join.mp (show a ∈ Multiset.join M from ha)
      exact hall B hB a haB
    have hrkM := rk_of_nonunit (Φ.symm g).1 hM.symm
    have hM0 : M ≠ 0 := nonunit_ne_zero_of_rk (by omega)
    have hM1 : 1 ≤ M.card := Multiset.card_pos.mpr hM0
    have hM2 := two_mul_card_le_sum (nonunit_two (Φ.symm g).1)
    have hle := (pack_singleton_iff M C).mp h2
    have hc := Multiset.count_le_of_le u hle
    rw [Multiset.count_eq_card.mpr (fun a ha => (hsum a ha).symm)] at hc
    omega
  -- the image of `s`
  have hrks : rk s'.1 = C.card + 1 := by
    rw [rk_of_nonunit s'.1 hs']; simp [Multiset.insert_eq_cons]
  set N := nonunit (Φ s').1.blocks with hN
  have hNt : ∀ B ∈ N, 2 ≤ B.card := nonunit_two (Φ s').1
  have hrkN := rk_of_nonunit (Φ s').1 hN.symm
  rw [rk_iso_iic, hrks] at hrkN
  have hqN : Pack {Multiset.replicate 4 w} N := by
    rw [← hΦq]; exact (iic_le_iff _ _).mp (Φ.monotone hqs)
  have heN : Pack {C'} N := by
    rw [← hC']; exact (iic_le_iff _ _).mp (Φ.monotone hes)
  obtain ⟨B1, hB1, h41⟩ := pack_single_iff.mp hqN
  obtain ⟨B2, hB2, hC'2⟩ := pack_single_iff.mp heN
  have hsimp : IsSimple (Φ s').1 := by
    by_cases hB : B2 = B1
    · subst hB
      have hle : C' + Multiset.replicate 2 w ≤ B2 := by
        rw [Multiset.le_iff_count]; intro a
        have c1 := Multiset.count_le_of_le a h41
        have c2 := Multiset.count_le_of_le a hC'2
        rcases eq_or_ne a w with rfl | haw
        · simp at c1 ⊢; omega
        · simp only [Multiset.count_add, Multiset.count_replicate, Ne.symm haw, if_false,
            add_zero] at c1 ⊢
          exact c2
      have hcard := Multiset.card_le_card hle
      simp at hcard
      obtain ⟨N', hN'⟩ := Multiset.exists_cons_of_mem hB2
      have hN't : ∀ D ∈ N', 2 ≤ D.card := fun D hD => hNt D (by rw [hN']; exact Multiset.mem_cons_of_mem hD)
      have := rk_cons_ge hN't B2
      rw [← hN'] at this
      have h0 : N'.card = 0 := by omega
      unfold IsSimple
      rw [← hN, hN', Multiset.card_eq_zero.mp h0]; rfl
    · exfalso
      have hB2' : B2 ∈ N.erase B1 := (Multiset.mem_erase_of_ne hB).mpr hB2
      have := card_le_of_two_members hNt hB1 hB2'
      have c1 := Multiset.card_le_card h41
      have c2 := Multiset.card_le_card hC'2
      simp at c1
      omega
  -- `s` is bad and not simple: impossible
  have hbad : IsBad Φ s' := by
    intro hiff
    have := hiff.mpr hsimp
    unfold IsSimple at this; rw [hs'] at this; simp [Multiset.insert_eq_cons] at this
  obtain ⟨p', q', k, hor, T1, -⟩ := theoremA hxN hyN Φ s' hbad
  rcases hor with rfl | rfl
  · have := twinOf_P_card T1
    rw [hs'] at this; simp [Multiset.insert_eq_cons] at this
  · obtain ⟨D, hD, hD2⟩ := twinOf_Q_two T1
    rw [hs'] at hD
    rcases mem_pair2 hD with rfl | rfl
    · omega
    · simp at hD2

theorem two_mem_shape {C : Multiset α} {u : α} (hCu : C.count u = 2) : 2 ∈ shape C := by
  have huC : u ∈ C := Multiset.count_pos.mp (by omega)
  unfold shape
  rw [← hCu]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_dedup.mpr huC)

theorem eq_uuc_of_XS {C : Multiset α} {u : α} (hCu : C.count u = 2) (hX : shape C ∈ XS) :
    ∃ c, c ≠ u ∧ C = {u, u, c} := by
  have h2 := two_mem_shape hCu
  have hsh : shape C = {2, 1} := by
    simp only [XS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hX
    rcases hX with h | h | h | h | h <;> rw [h] at h2 ⊢ <;> first | rfl | (simp at h2)
  have hcard := card_eq_sum_shape C
  rw [hsh] at hcard
  simp at hcard
  obtain ⟨E, hE⟩ := Multiset.le_iff_exists_add.mp (rep2_le (by omega : 2 ≤ C.count u))
  have hE1 : E.card = 1 := by
    have := congrArg Multiset.card hE
    simp at this; omega
  obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp hE1
  have hcu : c ≠ u := by
    intro h; subst h
    have := congrArg (Multiset.count c) hE
    simp [Multiset.insert_eq_cons] at this
    omega
  refine ⟨c, hcu, ?_⟩
  rw [hE]; rfl

/-- **Proposition 6.7 (crossing of type (4)).** If `x`, `y` are in normal form and `Φ` crosses
at `(⟨u⁴⟩, ⟨u³, u²⟩)`, then either the component of `x` containing `u⁴` is `⟨u⁵⟩` or
`⟨u⁴, u²⟩`, or `u⁴` and `u²c` (`c ≠ u`) are members of `x` and `Φ` also crosses at
`(⟨u²c⟩, ⟨u², uc⟩)`. -/
theorem prop67 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (p q : Set.Iic x) {u : α}
    (hp : nonunit p.1.blocks = {{u, u, u, u}}) (hq : nonunit q.1.blocks = {{u, u, u}, {u, u}})
    (hcr : TwinOf 2 (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    (∃ K : Multiset (Multiset α), (K = {{u, u, u, u, u}} ∨ K = {{u, u, u, u}, {u, u}}) ∧
      SplitOff (nonunit x.blocks) K) ∨
    (∃ c, c ≠ u ∧ ({u, u, u, u} : Multiset α) ∈ nonunit x.blocks ∧
      ({u, u, c} : Multiset α) ∈ nonunit x.blocks ∧
      ∃ p' q' : Set.Iic x, nonunit p'.1.blocks = {{u, u, c}} ∧
        nonunit q'.1.blocks = {{u, u}, {u, c}} ∧
        TwinOf 1 (nonunit (Φ q').1.blocks) (nonunit (Φ p').1.blocks)) := by
  obtain ⟨w, h1, h2⟩ : ∃ w : β, nonunit (Φ q).1.blocks = {{w, w, w, w}} ∧
      nonunit (Φ p).1.blocks = {{w, w, w}, {w, w}} := by
    rcases hcr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, w, h1, h2⟩
    · omega
    · omega
    · exact ⟨w, h1, h2⟩
  set Z := nonunit x.blocks with hZdef
  have hp' : nonunit p.1.blocks = {Multiset.replicate 4 u} := hp
  have hq0 : nonunit q.1.blocks = {Multiset.replicate 3 u, Multiset.replicate 2 u} := hq
  have hq' : nonunit q.1.blocks = {Multiset.replicate (4 - 1) u, Multiset.replicate 2 u} := hq
  have h1' : nonunit (Φ q).1.blocks = {Multiset.replicate 4 w} := h1
  have h2' : nonunit (Φ p).1.blocks = {Multiset.replicate (4 - 1) w, Multiset.replicate 2 w} := h2
  have h20 : nonunit (Φ p).1.blocks = {Multiset.replicate 3 w, Multiset.replicate 2 w} := h2
  have hpr : ∀ r : Set.Iic x, (∀ F ∈ nonunit r.1.blocks, F.card < 4) → ¬ p ≤ r := by
    intro r hr hle
    rw [iic_le_iff, hp'] at hle
    exact not_pack_big (by simpa using hr) hle
  -- exclusions
  have S1 : ¬ Pack {Multiset.replicate 3 u, Multiset.replicate 3 u} Z := by
    intro h
    obtain ⟨r, hr⟩ := exists_below _ (by intro E hE; rcases mem_pair2 hE with rfl | rfl <;> simp) h
    refine pure_excl hxN hyN Φ (u := u) (Or.inr rfl) p q r h2' h1' ?_ ?_ ?_ ?_ ?_
    · rw [hr]; intro B hB a ha
      rcases mem_pair2 hB with rfl | rfl <;> simpa using ha
    · rw [rk_of_nonunit r.1 hr]; simp [Multiset.insert_eq_cons]
    · rw [iic_le_iff, hq0, hr]; exact pack_pair' le_rfl (rep_le (by omega))
    · apply hpr; rw [hr]; intro F hF; rcases mem_pair2 hF with rfl | rfl <;> simp
    · unfold IsSimple; rw [hr]; simp [Multiset.insert_eq_cons]
  have S2 : ¬ Pack {Multiset.replicate 3 u, Multiset.replicate 2 u, Multiset.replicate 2 u} Z := by
    intro h
    have hN3 : ∀ E ∈ ({Multiset.replicate 3 u, Multiset.replicate 2 u,
        Multiset.replicate 2 u} : Multiset (Multiset α)), 2 ≤ E.card := by
      intro E hE
      simp [Multiset.insert_eq_cons] at hE
      rcases hE with rfl | rfl <;> simp
    obtain ⟨r, hr⟩ := exists_below _ hN3 h
    refine pure_excl hxN hyN Φ (u := u) (Or.inr rfl) p q r h2' h1' ?_ ?_ ?_ ?_ ?_
    · rw [hr]; intro B hB a ha
      simp [Multiset.insert_eq_cons] at hB
      rcases hB with rfl | rfl <;> simpa using ha
    · rw [rk_of_nonunit r.1 hr]; simp [Multiset.insert_eq_cons]
    · rw [iic_le_iff, hq0, hr]
      exact pack_of_le (pack_refl _)
        (Multiset.cons_le_cons _ (Multiset.le_cons_self _ _))
    · apply hpr; rw [hr]; intro F hF
      simp [Multiset.insert_eq_cons] at hF
      rcases hF with rfl | rfl <;> simp
    · unfold IsSimple; rw [hr]; simp [Multiset.insert_eq_cons]
  have S3 : ∀ c, c ≠ u → ¬ Pack {c ::ₘ Multiset.replicate 4 u} Z := fun c hc =>
    simple_excl hxN hyN Φ (Or.inr rfl) p q hp' hq' h2' h1' hc
  -- the member above `u⁴`
  have hpx : Pack {Multiset.replicate 4 u} Z := by
    rw [← hp']; exact (le_iff_pack _ _).mp p.2
  obtain ⟨P, hP, hP4⟩ := pack_single_iff.mp hpx
  have hPpure : ∀ a ∈ P, a = u := by
    intro a ha
    by_contra hau
    exact S3 a hau (pack_single_iff.mpr ⟨P, hP, cons_rep_le ha hau hP4⟩)
  have hPe := pure_eq hPpure
  set n := P.card with hn
  have hcP : P.count u = n := by rw [hPe]; simp [hn]
  have hn4 : 4 ≤ n := by have := Multiset.count_le_of_le u hP4; simp at this; omega
  have hn6 : n < 6 := by
    by_contra h6
    apply S1
    apply pack_into_member hP
    rw [sum_pair, ← Multiset.replicate_add, hPe]
    exact rep_le (by omega)
  have h3C : ∀ C ∈ Z.erase P, C.count u < 3 := by
    intro C hC
    by_contra h3
    exact S1 (pack_two_members hP hC (rep_le_count (by omega))
      (by rw [hPe]; exact rep_le (by omega)))
  rcases (by omega : n = 4 ∨ n = 5) with h4 | h5
  · -- `P = u⁴`: normality gives a second member of `u`-degree two
    have hmem : tb u u n 0 ∈ Z := by
      rw [tb, Multiset.replicate_zero, add_zero, ← hPe]; exact hP
    have hnm := hxN.1 u u n 0 (Or.inr h4) (Nat.zero_le 1) (Or.inl rfl) hmem
    rw [tb, Multiset.replicate_zero, add_zero, ← hPe] at hnm
    obtain ⟨C, hC, hC2⟩ := hnm
    have hCu : C.count u = 2 := by have := h3C C hC; omega
    have hR : ∀ A ∈ (Z.erase P).erase C, A.count u ≤ 1 := by
      intro A hA
      by_contra hA2
      apply S2
      exact pack_three_members hP hC hA (by rw [hPe, h4]; exact rep_le (by omega))
        (rep_le_count (by omega)) (rep_le_count (by omega))
    have hCZ : C ∈ Z := Multiset.mem_of_mem_erase hC
    have hC2' := two_le_of_nonunit x C hCZ
    by_cases hCc : C.card = 2
    · have hCe : C = {u, u} :=
        (Multiset.eq_of_le_of_card_le (rep2_le (by omega)) (by rw [hCc]; rfl)).symm
      left
      refine ⟨{P, C}, ?_, splitOff_of_pure (u := u) (eq_two_add P C Z hP hC)
        (pure_pair hPpure (by rw [hCe]; intro a ha; simpa using ha)) hR⟩
      right; rw [hPe, hCe, h4]; rfl
    · have hC3 : 3 ≤ C.card := by omega
      obtain ⟨e, he⟩ := exists_below {C} (by simp; omega)
        (pack_single_iff.mpr ⟨C, hCZ, le_rfl⟩)
      have hns := lemmaK67 hxN hyN Φ p q hp' hq0 h20 h1' hP (by rw [hPe, h4]) hC hCu hC3 e he
      by_cases hX : shape C ∈ XS
      · obtain ⟨c, hcu, hCe⟩ := eq_uuc_of_XS hCu hX
        have hmul : IsMulti (Φ e).1 := by
          rcases simple_or_multi (p := (Φ e).1) (by rw [rk_iso_iic, rk_single he]; omega) with h | h
          · exact absurd h hns
          · exact h
        rw [hCe] at he
        obtain ⟨q', k, T1, T2⟩ := theoremA_simple hxN hyN Φ e he hmul
        rw [he] at T1
        obtain ⟨rfl, hq'⟩ := twinOf_uuc hcu T1
        right
        refine ⟨c, hcu, ?_, ?_, e, q', he, hq', T2⟩
        · have : P = {u, u, u, u} := by rw [hPe, h4]; rfl
          rw [← this]; exact hP
        · rw [← hCe]; exact hCZ
      · exact absurd (simple_image_noXS Φ e he hX) hns
  · -- `P = u⁵`: no other member of `u`-degree two
    have hR : ∀ A ∈ Z.erase P, A.count u ≤ 1 := by
      intro A hA
      by_contra hA2
      apply S2
      have := pack_two_members_gen (N1 := {Multiset.replicate 3 u, Multiset.replicate 2 u})
        (N2 := {Multiset.replicate 2 u}) hP hA
        (by rw [sum_pair, ← Multiset.replicate_add, hPe, h5])
        (by rw [Multiset.sum_singleton]; exact rep_le_count (by omega))
      simpa [Multiset.insert_eq_cons] using this
    left
    refine ⟨{P}, ?_, splitOff_of_pure (u := u) (eq_one_add P Z hP) ?_ hR⟩
    · left; rw [hPe, h5]; rfl
    · intro B hB; rw [Multiset.mem_singleton.mp hB]; exact hPpure

end prop67

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.up_simple
#print axioms OMA.S_oeis_a369713.pure_excl
#print axioms OMA.S_oeis_a369713.simple_excl
#print axioms OMA.S_oeis_a369713.excl_uuc
#print axioms OMA.S_oeis_a369713.prop66
#print axioms OMA.S_oeis_a369713.lemmaK67
#print axioms OMA.S_oeis_a369713.eq_uuc_of_XS
#print axioms OMA.S_oeis_a369713.prop67
