import ClassificationLocal2
import ClassificationB

/-!
# Propositions 6.8 and 6.9 of the interval classification (crossings of type (2,1))

Proposition 6.8: if `x` is in normal form and `⟨u²v⟩ ≤ x` (`u ≠ v`) has a non-simple image under
`Φ : ↓x ≃o ↓y` (`y` arbitrary), no member of `x̄` is divisible by `u³v`; `u²v` is a member and no
other member is divisible by it.

Proposition 6.9: under the same hypotheses, `x̄ = K + R` with `K = {u²v, A}`,
`A ∈ {u², uv, uv², u²c, u²v}` (`c ∉ {u, v}`), and no member of `R` shares two or more elements with
a member of `K` (`SplitOff`).

The local computations are the 23 theorems `SrcNN.main` of `ClassificationLocal2` (Proposition 6.9)
and `lemma64_t1'` of `ClassificationA` (Proposition 6.8).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section prop69

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ### Multiset helpers -/

omit [DecidableEq β] in
theorem le_of_count_ge {X A : Multiset α} (h : ∀ z ∈ X, X.count z ≤ A.count z) : X ≤ A := by
  rw [Multiset.le_iff_count]
  intro z
  by_cases hz : z ∈ X
  · exact h z hz
  · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _

omit [DecidableEq β] in
theorem cnt_le_of_le3 {X A : Multiset α} (h : X ≤ A) (z : α) : X.count z ≤ A.count z :=
  Multiset.le_iff_count.mp h z

omit [DecidableEq β] in
/-- Two elements of a multiset of cardinality at least two. -/
theorem pair_le_of_two3 {M : Multiset α} (h : 2 ≤ M.card) : ∃ a b, ({a, b} : Multiset α) ≤ M := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M.card)
  have hc := Multiset.card_erase_of_mem ha
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hc, Nat.pred_eq_sub_one]; omega : 0 < (M.erase a).card)
  refine ⟨a, b, ?_⟩
  rw [← Multiset.cons_erase ha, Multiset.insert_eq_cons]
  exact Multiset.cons_le_cons a (Multiset.singleton_le.mpr hb)

omit [DecidableEq β] in
theorem pair_le_facts {a b : α} {A : Multiset α} (h : ({a, b} : Multiset α) ≤ A) :
    a ∈ A ∧ b ∈ A ∧ (a = b → 2 ≤ A.count a) := by
  refine ⟨Multiset.mem_of_le h (by simp), Multiset.mem_of_le h (by simp), ?_⟩
  rintro rfl
  have := cnt_le_of_le3 h a
  simpa using this

/-! ### Shapes outside `X` -/

omit [DecidableEq β] in
theorem not_XA_of_three {B : Multiset α} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) : shape B ∉ XA := by
  intro h
  have h3 : 3 ≤ (shape B).card := by
    unfold shape
    rw [Multiset.card_map]
    have hle : ({a, b, c} : Multiset α) ≤ B.dedup := by
      rw [Multiset.le_iff_subset (by simp [hab, hac, hbc])]
      intro z hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simpa
    simpa using Multiset.card_le_card hle
  simp only [XA, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  rcases h with h | h | h | h | h | h <;> rw [h] at h3 <;> simp at h3

omit [DecidableEq β] in
theorem not_XA_of_two_doubles {B : Multiset α} {a b : α} (hab : a ≠ b) (ha : 2 ≤ B.count a)
    (hb : 2 ≤ B.count b) : shape B ∉ XA := by
  intro h
  have h2 : 2 ≤ ((shape B).filter (fun n => 2 ≤ n)).card := by
    unfold shape
    rw [Multiset.filter_map, Multiset.card_map]
    have hle : ({a, b} : Multiset α) ≤ B.dedup.filter ((fun n => 2 ≤ n) ∘ fun z => B.count z) := by
      rw [Multiset.le_iff_subset (by simp [hab])]
      intro z hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp only [Multiset.mem_filter, Multiset.mem_dedup, Function.comp]
        exact ⟨Multiset.count_pos.mp (by omega), ha⟩
      · simp only [Multiset.mem_filter, Multiset.mem_dedup, Function.comp]
        exact ⟨Multiset.count_pos.mp (by omega), hb⟩
    simpa using Multiset.card_le_card hle
  simp only [XA, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  rcases h with h | h | h | h | h | h <;> rw [h] at h2 <;> exact absurd h2 (by decide)

/-! ### Counting lemmas for `u²v` -/

omit [DecidableEq β] in
theorem uuv_le_of_counts {u v : α} (huv : u ≠ v) {B : Multiset α} (hu : 2 ≤ B.count u)
    (hv : 1 ≤ B.count v) : ({u, u, v} : Multiset α) ≤ B := by
  apply le_of_count_ge
  intro z hz
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> simp [Multiset.count_cons, huv, huv.symm] <;> omega

omit [DecidableEq β] in
theorem uuuv_le_of_counts {u v : α} (huv : u ≠ v) {B : Multiset α} (hu : 3 ≤ B.count u)
    (hv : 1 ≤ B.count v) : ({u, u, u, v} : Multiset α) ≤ B := by
  apply le_of_count_ge
  intro z hz
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [Multiset.count_cons, huv, huv.symm] <;> omega

omit [DecidableEq β] in
/-- A member of shape in `X` divisible by `u²v` but not by `u³v` is `u²v`. -/
theorem eq_uuv_of_XA {u v : α} (huv : u ≠ v) {B : Multiset α} (hX : shape B ∈ XA)
    (hle : ({u, u, v} : Multiset α) ≤ B) (h3 : ¬ ({u, u, u, v} : Multiset α) ≤ B) :
    B = {u, u, v} := by
  have hu2 : 2 ≤ B.count u := by have := cnt_le_of_le3 hle u; simpa [huv] using this
  have hv1 : 1 ≤ B.count v := by have := cnt_le_of_le3 hle v; simpa [huv, huv.symm] using this
  have hu : B.count u = 2 := by
    by_contra hne
    exact h3 (uuuv_le_of_counts huv (by omega) hv1)
  have hv : B.count v = 1 := by
    by_contra hne
    exact not_XA_of_two_doubles huv hu2 (by omega) hX
  have ho : ∀ z, z ≠ u → z ≠ v → z ∉ B := by
    intro z hzu hzv hz
    exact not_XA_of_three huv (Ne.symm hzu) (Ne.symm hzv)
      (Multiset.count_pos.mp (by omega)) (Multiset.count_pos.mp (by omega)) hz hX
  ext z
  by_cases hzu : z = u
  · subst hzu; simp [Multiset.count_cons, huv, hu]
  by_cases hzv : z = v
  · subst hzv; simp [Multiset.count_cons, hzu, hv]
  rw [Multiset.count_eq_zero.mpr (ho z hzu hzv)]
  simp [Multiset.count_cons, hzu, hzv]

omit [DecidableEq β] in
/-- A multiset sharing at least two elements with `u²v` contains `u²` or `uv`. -/
theorem nbr_of_inter {u v : α} (huv : u ≠ v) {C : Multiset α}
    (h : 2 ≤ (C ∩ {u, u, v}).card) :
    ({u, u} : Multiset α) ≤ C ∨ ({u, v} : Multiset α) ≤ C := by
  obtain ⟨a, b, hab⟩ := pair_le_of_two3 h
  have hC : ({a, b} : Multiset α) ≤ C := hab.trans (Multiset.inter_le_left)
  obtain ⟨ha, hb, hdup⟩ := pair_le_facts (hab.trans (Multiset.inter_le_right))
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact Or.inl hC
    | exact Or.inr hC
    | exact Or.inr (by rw [Multiset.pair_comm]; exact hC)
    | (exfalso; have := hdup rfl; simp [Multiset.count_cons, huv, huv.symm] at this)

/-! ### Classification of a neighbour -/

omit [DecidableEq β] in
/-- A member `A` divisible by `u²` or `uv`, none of whose divisors `u³`, `uvc`, `u²c²`, `uv³`,
`u²cd` (`c, d ∉ {u, v}`, `c ≠ d`) is allowed and which is `u²v` if divisible by it, is one of
`u², uv, uv², u²c, u²v`. -/
theorem nbr_cases {u v : α} (huv : u ≠ v) {A : Multiset α}
    (h1 : ¬ ({u, u, u} : Multiset α) ≤ A)
    (h2 : ∀ c, c ≠ u → c ≠ v → ¬ ({u, v, c} : Multiset α) ≤ A)
    (h3 : ∀ c, c ≠ u → c ≠ v → ¬ ({u, u, c, c} : Multiset α) ≤ A)
    (h4 : ¬ ({u, v, v, v} : Multiset α) ≤ A)
    (h5 : ∀ c d, c ≠ u → c ≠ v → d ≠ u → d ≠ v → c ≠ d → ¬ ({u, u, c, d} : Multiset α) ≤ A)
    (h6 : ({u, u, v} : Multiset α) ≤ A → A = {u, u, v})
    (hn : ({u, u} : Multiset α) ≤ A ∨ ({u, v} : Multiset α) ≤ A) :
    A = {u, u} ∨ A = {u, v} ∨ A = {u, v, v} ∨ (∃ c, c ≠ u ∧ c ≠ v ∧ A = {u, u, c}) ∨
      A = {u, u, v} := by
  have hu3 : A.count u ≤ 2 := by
    by_contra hlt
    apply h1
    apply le_of_count_ge
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp <;> omega
  have hu1 : 1 ≤ A.count u := by
    rcases hn with h | h
    · have := cnt_le_of_le3 h u; simp at this; omega
    · have := cnt_le_of_le3 h u; simp [huv] at this; omega
  by_cases hu2 : A.count u = 2
  · by_cases hv : 1 ≤ A.count v
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h6 (uuv_le_of_counts huv (by omega) hv)))))
    have hv0 : A.count v = 0 := by omega
    by_cases hO : ∃ c ∈ A, c ≠ u ∧ c ≠ v
    · obtain ⟨c, hc, hcu, hcv⟩ := hO
      have hc1 : A.count c = 1 := by
        by_contra hne
        have hc0 := Multiset.count_pos.mpr hc
        apply h3 c hcu hcv
        apply le_of_count_ge
        intro z hz
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          simp [Multiset.count_cons, hcu, hcu.symm] <;> omega
      have hd : ∀ d ∈ A, d ≠ u → d ≠ v → d = c := by
        intro d hd hdu hdv
        by_contra hdc
        apply h5 c d hcu hcv hdu hdv (Ne.symm hdc)
        have hd0 := Multiset.count_pos.mpr hd
        apply le_of_count_ge
        intro z hz
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          simp [Multiset.count_cons, hcu, hcu.symm, hdu, hdu.symm, hdc, Ne.symm hdc] <;> omega
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hcu, hcv, ?_⟩)))
      ext z
      by_cases hzu : z = u
      · subst hzu; simp [Multiset.count_cons, Ne.symm hcu, hu2]
      by_cases hzc : z = c
      · subst hzc; simp [Multiset.count_cons, hcu, hc1]
      have hzA : z ∉ A := by
        intro hz
        by_cases hzv : z = v
        · subst hzv; have := Multiset.count_pos.mpr hz; omega
        · exact hzc (hd z hz hzu hzv)
      rw [Multiset.count_eq_zero.mpr hzA]
      simp [Multiset.count_cons, hzu, hzc]
    · push_neg at hO
      refine Or.inl ?_
      ext z
      by_cases hzu : z = u
      · subst hzu; simp [Multiset.count_cons, hu2]
      have hzA : z ∉ A := by
        intro hz
        by_cases hzv : z = v
        · subst hzv; have := Multiset.count_pos.mpr hz; omega
        · exact hzv (hO z hz hzu)
      rw [Multiset.count_eq_zero.mpr hzA]
      simp [Multiset.count_cons, hzu]
  · have hu1' : A.count u = 1 := by omega
    have hv1 : 1 ≤ A.count v := by
      rcases hn with h | h
      · have := cnt_le_of_le3 h u; simp at this; omega
      · have := cnt_le_of_le3 h v; simp [huv, huv.symm] at this; omega
    have hv3 : A.count v ≤ 2 := by
      by_contra hlt
      apply h4
      apply le_of_count_ge
      intro z hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [Multiset.count_cons, huv, huv.symm] <;> omega
    have hO : ∀ z ∈ A, z = u ∨ z = v := by
      intro z hz
      by_contra hne
      push_neg at hne
      apply h2 z hne.1 hne.2
      have hz0 := Multiset.count_pos.mpr hz
      apply le_of_count_ge
      intro w hw
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;>
        simp [Multiset.count_cons, huv, huv.symm, hne.1, hne.1.symm, hne.2, hne.2.symm] <;> omega
    have hext : ∀ z, z ≠ u → z ≠ v → A.count z = 0 := by
      intro z hzu hzv
      rw [Multiset.count_eq_zero]
      intro hz
      rcases hO z hz with h | h <;> contradiction
    rcases (by omega : A.count v = 1 ∨ A.count v = 2) with hv | hv
    · refine Or.inr (Or.inl ?_)
      ext z
      by_cases hzu : z = u
      · subst hzu; simp [Multiset.count_cons, huv, hu1']
      by_cases hzv : z = v
      · subst hzv; simp [Multiset.count_cons, hzu, hv]
      rw [hext z hzu hzv]; simp [Multiset.count_cons, hzu, hzv]
    · refine Or.inr (Or.inr (Or.inl ?_))
      ext z
      by_cases hzu : z = u
      · subst hzu; simp [Multiset.count_cons, huv, hu1']
      by_cases hzv : z = v
      · subst hzv; simp [Multiset.count_cons, hzu, hv]
      rw [hext z hzu hzv]; simp [Multiset.count_cons, hzu, hzv]

/-! ### Exclusion by a local computation -/

omit [DecidableEq β] in
theorem inj4L {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- If `t = T.map G` packs into `x̄`, `⟨(G 0)² (G 1)⟩ ≤ x` has a non-simple image, and every
isomorphism from `↓t` keeps `⟨(G 0)² (G 1)⟩` simple (`hmain`, one of the `SrcNN.main`), then
contradiction: restrict `Φ` to `↓t`. -/
theorem excl_src {m : ℕ} [NeZero m] (T : List (Multiset (Fin m))) (G : Fin m → α)
    (hmain : ∀ {s : Multiset α} (x : MultisetPartition s),
      nonunit x.blocks = (T : Multiset (Multiset (Fin m))).map (Multiset.map G) →
      ∀ {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x),
      nonunit z.1.blocks = {{G 0, G 0, G 1}} → IsSimple (Φ z).1)
    (hT2 : ∀ E ∈ T, 2 ≤ E.card) (hT0 : ({0, 0, 1} : Multiset (Fin m)) ∈ T)
    {N : Multiset (Multiset α)} (hN : (T : Multiset (Multiset (Fin m))).map (Multiset.map G) = N)
    {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Iic x ≃o Set.Iic y) (p : Set.Iic x) (hp : nonunit p.1.blocks = {{G 0, G 0, G 1}})
    (hns : ¬ IsSimple (Φ p).1) (hpack : Pack N (nonunit x.blocks)) : False := by
  subst hN
  obtain ⟨w, hw⟩ := exists_below _ (by
    intro E hE
    obtain ⟨E', hE', rfl⟩ := Multiset.mem_map.mp hE
    rw [Multiset.card_map]; exact hT2 E' (Multiset.mem_coe.mp hE')) hpack
  have hpw : p.1 ≤ w.1 := by
    rw [le_iff_pack, hp, hw]
    exact pack_single_of_le (Multiset.mem_map_of_mem _ (Multiset.mem_coe.mpr hT0)) (by simp)
  exact hns (hmain w.1 hw (Φ w).1 (restrictIso Φ w) ⟨p.1, hpw⟩ hp)

omit [DecidableEq β] in
theorem pk12 {Z : Multiset (Multiset α)} {a b c : Multiset α} (h : Pack {a, b, c} Z) :
    Pack {b, a, c} Z := by
  change Pack (a ::ₘ b ::ₘ {c}) Z at h
  rw [Multiset.cons_swap] at h
  exact h

omit [DecidableEq β] in
theorem pk23 {Z : Multiset (Multiset α)} {a b c : Multiset α} (h : Pack {a, b, c} Z) :
    Pack {a, c, b} Z := by
  change Pack (a ::ₘ {b, c}) Z at h
  rw [Multiset.pair_comm] at h
  exact h

omit [DecidableEq β] in
theorem pk2 {Z : Multiset (Multiset α)} {a b : Multiset α} (h : Pack {a, b} Z) :
    Pack {b, a} Z := by
  rw [Multiset.pair_comm] at h
  exact h

/-- The five possible neighbours of `u²v` in Proposition 6.9. -/
def Kind69 (u v : α) (A : Multiset α) : Prop :=
  A = {u, u} ∨ A = {u, v} ∨ A = {u, v, v} ∨ (∃ c, c ≠ u ∧ c ≠ v ∧ A = {u, u, c}) ∨
    A = {u, u, v}

/-- **Proposition 6.8 (core).** If `x` is in normal form and `⟨u²v⟩ ≤ x` (`u ≠ v`) has a
non-simple image under `Φ`, no member of `x̄` is divisible by `u³v`; `u²v` is a member, and every
member divisible by `u²v` equals `u²v`. -/
theorem prop68_core {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (p : Set.Iic x) {u v : α} (huv : u ≠ v) (hp : nonunit p.1.blocks = {{u, u, v}})
    (hns : ¬ IsSimple (Φ p).1) :
    (∀ B ∈ nonunit x.blocks, ¬ ({u, u, u, v} : Multiset α) ≤ B) ∧
    ({u, u, v} : Multiset α) ∈ nonunit x.blocks ∧
    ∀ B ∈ nonunit x.blocks, ({u, u, v} : Multiset α) ≤ B → B = {u, u, v} := by
  have hXA : ∀ B ∈ nonunit x.blocks, ({u, u, v} : Multiset α) ≤ B → shape B ∈ XA := by
    intro B hB hle
    by_contra hBX
    exact hns (lemmaP Φ ⟨two_le_of_nonunit x B hB, B, Multiset.mem_of_mem_filter hB, le_rfl⟩
      hBX p hp hle)
  have h3 : ∀ B ∈ nonunit x.blocks, ¬ ({u, u, u, v} : Multiset α) ≤ B := by
    intro B hB hle
    have hle2 : ({u, u, v} : Multiset α) ≤ B := (Multiset.le_cons_self _ u).trans hle
    have hX := hXA B hB hle2
    have hu3 : 3 ≤ B.count u := by have := cnt_le_of_le3 hle u; simpa [huv] using this
    have hv1 : 1 ≤ B.count v := by
      have := cnt_le_of_le3 hle v; simpa [huv, huv.symm] using this
    have hv : B.count v = 1 := by
      by_contra hne
      exact not_XA_of_two_doubles huv (by omega) (by omega) hX
    have ho : ∀ z, z ≠ u → z ≠ v → z ∉ B := by
      intro z hzu hzv hz
      exact not_XA_of_three huv (Ne.symm hzu) (Ne.symm hzv)
        (Multiset.count_pos.mp (by omega)) (Multiset.count_pos.mp (by omega)) hz hX
    have hcard : B.count u + B.count v ≤ B.card := by
      have hle' : Multiset.replicate (B.count u) u + Multiset.replicate (B.count v) v ≤ B := by
        apply le_of_count_ge
        intro z hz
        rcases Multiset.mem_add.mp hz with hz | hz
        · rw [Multiset.eq_of_mem_replicate hz]
          simp [Multiset.count_replicate, huv, huv.symm]
        · rw [Multiset.eq_of_mem_replicate hz]
          simp [Multiset.count_replicate, huv, huv.symm]
      simpa using Multiset.card_le_card hle'
    have h5 := card_le_of_XA hX
    obtain ⟨k, hk, hBk⟩ : ∃ k, (k = 3 ∨ k = 4) ∧ B = tb u v k 1 := by
      refine ⟨B.count u, by omega, ?_⟩
      ext z
      by_cases hzu : z = u
      · rw [hzu]; simp [tb, Multiset.count_replicate, huv, huv.symm]
      by_cases hzv : z = v
      · rw [hzv]; simp [tb, Multiset.count_replicate, huv, huv.symm, hv]
      rw [Multiset.count_eq_zero.mpr (ho z hzu hzv)]
      simp [tb, Multiset.count_replicate, hzu, hzv, Ne.symm hzu, Ne.symm hzv]
    obtain ⟨C, hC, hCa⟩ := hxN.1 u v k 1 hk le_rfl (Or.inr huv) (by rw [← hBk]; exact hB)
    rw [← hBk] at hC
    obtain ⟨w, hw⟩ := exists_below {{u, u}, {u, u, u, v}}
      (by
        intro E hE
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
        rcases hE with rfl | rfl <;> simp)
      (pack_two_members hB hC (rep2_le hCa) hle)
    have hpw : p.1 ≤ w.1 := by
      rw [le_iff_pack, hp, hw]
      exact pack_single_of_le (E := {u, u, u, v}) (by simp) (Multiset.le_cons_self _ u)
    exact hns ((lemma64_t1' u v huv w.1 hw (Φ w).1 (restrictIso Φ w) ⟨p.1, hpw⟩).1 hp)
  have hmax : ∀ B ∈ nonunit x.blocks, ({u, u, v} : Multiset α) ≤ B → B = {u, u, v} :=
    fun B hB hle => eq_uuv_of_XA huv (hXA B hB hle) hle (h3 B hB)
  refine ⟨h3, ?_, hmax⟩
  obtain ⟨B, hB, hle⟩ := block_le_of_le p.2
    (show ({u, u, v} : Multiset α) ∈ nonunit p.1.blocks by rw [hp]; simp)
  rw [← hmax B hB hle]
  exact hB

/-- Neighbours: classification by the exclusions of Proposition 6.9 (a), (b). -/
theorem nbr_kind {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (p : Set.Iic x) {u v : α} (huv : u ≠ v) (hp : nonunit p.1.blocks = {{u, u, v}})
    (hns : ¬ IsSimple (Φ p).1) {A : Multiset α}
    (hA : A ∈ (nonunit x.blocks).erase {u, u, v})
    (hn : ({u, u} : Multiset α) ≤ A ∨ ({u, v} : Multiset α) ≤ A) : Kind69 u v A := by
  obtain ⟨-, hC0, hmax⟩ := prop68_core hxN Φ p huv hp hns
  have pk : ∀ T', T' ≤ A → Pack {T', {u, u, v}} (nonunit x.blocks) :=
    fun T' h => pack_two_members hC0 hA h le_rfl
  apply nbr_cases huv
  · intro h
    exact excl_src Src01.T ![u, v] (Src01.main _ (inj2 huv)) (by decide) (by decide) rfl
      Φ p hp hns (pk _ h)
  · intro c hcu hcv h
    exact excl_src Src02.T ![u, v, c] (Src02.main _ (inj3 huv (Ne.symm hcu) (Ne.symm hcv)))
      (by decide) (by decide) rfl Φ p hp hns (pk2 (pk _ h))
  · intro c hcu hcv h
    exact excl_src Src03.T ![u, v, c] (Src03.main _ (inj3 huv (Ne.symm hcu) (Ne.symm hcv)))
      (by decide) (by decide) rfl Φ p hp hns (pk2 (pk _ h))
  · intro h
    exact excl_src Src04.T ![u, v] (Src04.main _ (inj2 huv)) (by decide) (by decide) rfl
      Φ p hp hns (pk2 (pk _ h))
  · intro c d hcu hcv hdu hdv hcd h
    exact excl_src Src05.T ![u, v, c, d]
      (Src05.main _ (inj4L huv (Ne.symm hcu) (Ne.symm hdu) (Ne.symm hcv) (Ne.symm hdv) hcd))
      (by decide) (by decide) rfl Φ p hp hns (pk2 (pk _ h))
  · exact fun h => hmax A (Multiset.mem_of_mem_erase hA) h
  · exact hn

/-- Proposition 6.9 (c): two neighbours are excluded (the 15 pairs and `{u²c, u²d}`). -/
theorem pair_excl {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (p : Set.Iic x) {u v : α}
    (huv : u ≠ v) (hp : nonunit p.1.blocks = {{u, u, v}}) (hns : ¬ IsSimple (Φ p).1)
    {A B : Multiset α} (hA : Kind69 u v A) (hB : Kind69 u v B)
    (hpack : Pack {{u, u, v}, A, B} (nonunit x.blocks)) : False := by
  have i2 := inj2 huv
  rcases hA with rfl | rfl | rfl | ⟨c, hcu, hcv, rfl⟩ | rfl <;>
    rcases hB with rfl | rfl | rfl | ⟨d, hdu, hdv, rfl⟩ | rfl
  -- A = u²
  · exact excl_src Src06.T ![u, v] (Src06.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk23 (pk12 hpack))
  · exact excl_src Src07.T ![u, v] (Src07.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk12 hpack)
  · exact excl_src Src08.T ![u, v] (Src08.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk12 hpack)
  · exact excl_src Src09.T ![u, v, d] (Src09.main _ (inj3 huv (Ne.symm hdu) (Ne.symm hdv)))
      (by decide) (by decide) rfl Φ p hp hns (pk12 hpack)
  · exact excl_src Src10.T ![u, v] (Src10.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk12 hpack)
  -- A = uv
  · exact excl_src Src07.T ![u, v] (Src07.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk12 (pk23 hpack))
  · exact excl_src Src11.T ![u, v] (Src11.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      hpack
  · exact excl_src Src12.T ![u, v] (Src12.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      hpack
  · exact excl_src Src13.T ![u, v, d] (Src13.main _ (inj3 huv (Ne.symm hdu) (Ne.symm hdv)))
      (by decide) (by decide) rfl Φ p hp hns (pk23 hpack)
  · exact excl_src Src14.T ![u, v] (Src14.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk23 hpack)
  -- A = uv²
  · exact excl_src Src08.T ![u, v] (Src08.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk12 (pk23 hpack))
  · exact excl_src Src12.T ![u, v] (Src12.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk23 hpack)
  · exact excl_src Src15.T ![u, v] (Src15.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      hpack
  · exact excl_src Src16.T ![u, v, d] (Src16.main _ (inj3 huv (Ne.symm hdu) (Ne.symm hdv)))
      (by decide) (by decide) rfl Φ p hp hns (pk23 hpack)
  · exact excl_src Src17.T ![u, v] (Src17.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk23 hpack)
  -- A = u²c
  · exact excl_src Src09.T ![u, v, c] (Src09.main _ (inj3 huv (Ne.symm hcu) (Ne.symm hcv)))
      (by decide) (by decide) rfl Φ p hp hns (pk12 (pk23 hpack))
  · exact excl_src Src13.T ![u, v, c] (Src13.main _ (inj3 huv (Ne.symm hcu) (Ne.symm hcv)))
      (by decide) (by decide) rfl Φ p hp hns hpack
  · exact excl_src Src16.T ![u, v, c] (Src16.main _ (inj3 huv (Ne.symm hcu) (Ne.symm hcv)))
      (by decide) (by decide) rfl Φ p hp hns hpack
  · by_cases hcd : c = d
    · subst hcd
      exact excl_src Src18.T ![u, v, c] (Src18.main _ (inj3 huv (Ne.symm hcu) (Ne.symm hcv)))
        (by decide) (by decide) rfl Φ p hp hns hpack
    · exact excl_src Src21.T ![u, v, c, d]
        (Src21.main _ (inj4L huv (Ne.symm hcu) (Ne.symm hdu) (Ne.symm hcv) (Ne.symm hdv) hcd))
        (by decide) (by decide) rfl Φ p hp hns hpack
  · exact excl_src Src19.T ![u, v, c] (Src19.main _ (inj3 huv (Ne.symm hcu) (Ne.symm hcv)))
      (by decide) (by decide) rfl Φ p hp hns (pk23 hpack)
  -- A = u²v
  · exact excl_src Src10.T ![u, v] (Src10.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      (pk12 (pk23 (pk12 hpack)))
  · exact excl_src Src14.T ![u, v] (Src14.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      hpack
  · exact excl_src Src17.T ![u, v] (Src17.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      hpack
  · exact excl_src Src19.T ![u, v, d] (Src19.main _ (inj3 huv (Ne.symm hdu) (Ne.symm hdv)))
      (by decide) (by decide) rfl Φ p hp hns hpack
  · exact excl_src Src20.T ![u, v] (Src20.main _ i2) (by decide) (by decide) rfl Φ p hp hns
      hpack

omit [DecidableEq β] in
/-- Proposition 6.9 (d), combinatorial part: a multiset sharing two elements with a neighbour
`A` contains `u²` or `uv`, or `v²` with `A = uv²`, or `uc` with `A = u²c`. -/
theorem inter_kind {u v : α} (huv : u ≠ v) {A E : Multiset α} (hA : Kind69 u v A)
    (h : 2 ≤ (E ∩ A).card) :
    (({u, u} : Multiset α) ≤ E ∨ ({u, v} : Multiset α) ≤ E) ∨
      (A = {u, v, v} ∧ ({v, v} : Multiset α) ≤ E) ∨
      (∃ c, c ≠ u ∧ c ≠ v ∧ A = {u, u, c} ∧ ({u, c} : Multiset α) ≤ E) := by
  obtain ⟨a, b, hab⟩ := pair_le_of_two3 h
  have hE : ({a, b} : Multiset α) ≤ E := hab.trans Multiset.inter_le_left
  obtain ⟨ha, hb, hdup⟩ := pair_le_facts (hab.trans Multiset.inter_le_right)
  rcases hA with rfl | rfl | rfl | ⟨c, hcu, hcv, rfl⟩ | rfl <;>
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha hb
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact Or.inl (Or.inl hE)
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exfalso; have := hdup rfl; simp [Multiset.count_cons, huv, huv.symm] at this
    · exact Or.inl (Or.inr hE)
    · exact Or.inl (Or.inr (by rw [Multiset.pair_comm]; exact hE))
    · exfalso; have := hdup rfl; simp [Multiset.count_cons, huv, huv.symm] at this
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact Or.inl (Or.inr hE)
      | exact Or.inl (Or.inr (by rw [Multiset.pair_comm]; exact hE))
      | exact Or.inr (Or.inl ⟨rfl, hE⟩)
      | (exfalso; have := hdup rfl; simp [Multiset.count_cons, huv, huv.symm] at this)
  · rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hE hdup
    all_goals first
      | exact Or.inl (Or.inl hE)
      | exact Or.inr (Or.inr ⟨c, hcu, hcv, rfl, hE⟩)
      | exact Or.inr (Or.inr ⟨c, hcu, hcv, rfl, by rw [Multiset.pair_comm]; exact hE⟩)
      | (exfalso; have := hdup rfl; simp [Multiset.count_cons, hcu, hcu.symm] at this)
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact Or.inl (Or.inl hE)
      | exact Or.inl (Or.inr hE)
      | exact Or.inl (Or.inr (by rw [Multiset.pair_comm]; exact hE))
      | (exfalso; have := hdup rfl; simp [Multiset.count_cons, huv, huv.symm] at this)

/-- **Proposition 6.9 (core).** If `x` is in normal form and `⟨u²v⟩ ≤ x` (`u ≠ v`) has a
non-simple image under `Φ : ↓x ≃o ↓y` (`y` arbitrary), then `x̄ = K + R` with `K = {u²v, A}`,
`A ∈ {u², uv, uv², u²c, u²v}` (`c ∉ {u, v}`), and no member of `R` shares two or more elements with
a member of `K`. -/
theorem prop69_core {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (p : Set.Iic x) {u v : α} (huv : u ≠ v) (hp : nonunit p.1.blocks = {{u, u, v}})
    (hns : ¬ IsSimple (Φ p).1) :
    ∃ A : Multiset α, Kind69 u v A ∧ SplitOff (nonunit x.blocks) {{u, u, v}, A} := by
  obtain ⟨-, hC0, -⟩ := prop68_core hxN Φ p huv hp hns
  -- (c) at most one neighbour
  have hP : ∀ A ∈ (nonunit x.blocks).erase {u, u, v}, ∀ B ∈ ((nonunit x.blocks).erase
      {u, u, v}).erase A, (({u, u} : Multiset α) ≤ A ∨ ({u, v} : Multiset α) ≤ A) →
      (({u, u} : Multiset α) ≤ B ∨ ({u, v} : Multiset α) ≤ B) → False := by
    intro A hA B hB nA nB
    exact pair_excl Φ p huv hp hns (nbr_kind hxN Φ p huv hp hns hA nA)
      (nbr_kind hxN Φ p huv hp hns (Multiset.mem_of_mem_erase hB) nB)
      (pack_three_members hC0 hA hB le_rfl le_rfl le_rfl)
  -- (e) there is a neighbour (normality (ii))
  obtain ⟨A, hA, hAi⟩ := hxN.2 u v huv hC0
  have nA := nbr_of_inter huv hAi
  have kA := nbr_kind hxN Φ p huv hp hns hA nA
  refine ⟨A, kA, ((nonunit x.blocks).erase {u, u, v}).erase A,
    eq_two_add _ _ _ hC0 hA, ?_⟩
  -- (d) nothing beyond
  intro E hE B hB
  by_contra hlt
  have h2 : 2 ≤ (E ∩ B).card := by omega
  rcases mem_pair2 hB with rfl | rfl
  · exact hP _ hA E hE nA (nbr_of_inter huv h2)
  · rcases inter_kind huv kA h2 with nE | ⟨rfl, hvv⟩ | ⟨c, hcu, hcv, rfl, huc⟩
    · exact hP _ hA E hE nA nE
    · exact excl_src Src22.T ![u, v] (Src22.main _ (inj2 huv)) (by decide) (by decide) rfl
        Φ p hp hns (pack_three_members hC0 hA hE le_rfl le_rfl hvv)
    · exact excl_src Src23.T ![u, v, c] (Src23.main _ (inj3 huv (Ne.symm hcu) (Ne.symm hcv)))
        (by decide) (by decide) rfl Φ p hp hns (pack_three_members hC0 hA hE le_rfl le_rfl huc)

omit [DecidableEq α] in
/-- A crossing at `(p, q)` of type `(2,1)` makes `Φ p` non-simple. -/
theorem not_simple_of_twin {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (p q : Set.Iic x) {k : ℕ}
    (hcr : TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    ¬ IsSimple (Φ p).1 := by
  unfold IsSimple
  rw [twinOf_Q_card hcr]
  decide

/-- **Proposition 6.8 (type (2,1), first part).** If `x` is in normal form and `Φ` crosses at
`(⟨u²v⟩, ⟨u², uv⟩)`, no member is divisible by `u³v`; `u²v` is a member and no member is a proper
multiple of it. (`y` arbitrary; `q` and its image are not used beyond the crossing.) -/
theorem prop68 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (p q : Set.Iic x) {u v : α} (huv : u ≠ v) (hp : nonunit p.1.blocks = {{u, u, v}})
    (hcr : TwinOf 1 (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    (∀ B ∈ nonunit x.blocks, ¬ ({u, u, u, v} : Multiset α) ≤ B) ∧
    ({u, u, v} : Multiset α) ∈ nonunit x.blocks ∧
    ∀ B ∈ nonunit x.blocks, ({u, u, v} : Multiset α) ≤ B → B = {u, u, v} :=
  prop68_core hxN Φ p huv hp (not_simple_of_twin Φ p q hcr)

/-- **Proposition 6.9 (type (2,1), second part).** If `x` is in normal form and `Φ` crosses at
`(⟨u²v⟩, ⟨u², uv⟩)`, the component of `u²v` is `⟨u²v, A⟩` with `A ∈ {u², uv, uv², u²c, u²v}`
(`c ∉ {u, v}`): `x̄ = {u²v, A} + R` and no member of `R` shares two or more elements with `u²v`
or `A`. -/
theorem prop69 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (p q : Set.Iic x) {u v : α} (huv : u ≠ v) (hp : nonunit p.1.blocks = {{u, u, v}})
    (hcr : TwinOf 1 (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    ∃ A : Multiset α, (A = {u, u} ∨ A = {u, v} ∨ A = {u, v, v} ∨
      (∃ c, c ≠ u ∧ c ≠ v ∧ A = {u, u, c}) ∨ A = {u, u, v}) ∧
      SplitOff (nonunit x.blocks) {{u, u, v}, A} :=
  prop69_core hxN Φ p huv hp (not_simple_of_twin Φ p q hcr)

end prop69

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.prop68
#print axioms OMA.S_oeis_a369713.prop69
#print axioms OMA.S_oeis_a369713.prop68_core
#print axioms OMA.S_oeis_a369713.prop69_core
