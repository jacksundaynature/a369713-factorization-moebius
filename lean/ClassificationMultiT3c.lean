import ClassificationMultiT3b
import ClassificationMultiB3
import ClassificationMultiS3

/-!
# Three different blocks: steps 2 and 3 of the induction

* `t3c_types_ge3`: if `x` has at least three different blocks and a repeated block, then so does
  `y` (at least three different blocks), by counting upper covers.
* `t3c_qnew` (new 1): with `π (a + b) = p + q`, `π a = p`, `b ∉ X` and only the block values
  `a, b, c`, the block `q` is new, so `p ≠ q`.
* `caseA3T'`, `caseB3T`: steps 2 and 3 with the single further value `c`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

set_option hygiene false in
local macro "t3cperm" : tactic =>
  `(tactic| first | done | rfl | (simp only [← Multiset.singleton_add]; abel))

section multiT3c

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-! ### Counting pairs -/

theorem t3c_np_mono {γ : Type*} [DecidableEq γ] {X W : Multiset γ} (h : X ≤ W) :
    npairs X ≤ npairs W := by
  unfold npairs
  apply Finset.card_le_card
  intro P hP
  rw [mem_pairs] at hP ⊢
  exact ⟨hP.1.trans h, hP.2⟩

theorem t3c_np_two {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u v : γ}
    (h : ∀ w ∈ W, w = u ∨ w = v) : npairs W ≤ 3 := by
  unfold npairs
  have hsub : (W.powersetCard 2).toFinset ⊆
      ({u ::ₘ {u}, u ::ₘ {v}, v ::ₘ {v}} : Finset (Multiset γ)) := by
    intro P hP
    rw [mem_pairs] at hP
    obtain ⟨r, s', rfl⟩ := Multiset.card_eq_two.mp hP.2
    have hr : r ∈ W := Multiset.mem_of_le hP.1 (by simp)
    have hs : s' ∈ W := Multiset.mem_of_le hP.1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Multiset.insert_eq_cons]
    rcases h r hr with rfl | rfl <;> rcases h s' hs with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (pair_swapC _ _))
    · exact Or.inr (Or.inr rfl)
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-- A repeated block and three different blocks give at least four pairs. -/
theorem t3c_np_ge4 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h3 : 3 ≤ W.toFinset.card)
    (hnd : ¬ W.Nodup) : 4 ≤ npairs W := by
  obtain ⟨u, hu⟩ : ∃ u, 2 ≤ W.count u := by
    by_contra H
    push Not at H
    exact hnd (Multiset.nodup_iff_count_le_one.mpr (fun z => by have := H z; omega))
  obtain ⟨v, hv, hvu, -⟩ := exists_oth3 h3 u u
  obtain ⟨w, hw, hwu, hwv⟩ := exists_oth3 h3 u v
  have hle : u ::ₘ u ::ₘ v ::ₘ w ::ₘ (0 : Multiset γ) ≤ W := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hzu : z = u
    · subst hzu
      simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne (Ne.symm hvu),
        Multiset.count_cons_of_ne (Ne.symm hwu), Multiset.count_zero]
      omega
    by_cases hzv : z = v
    · subst hzv
      simp only [Multiset.count_cons_of_ne hvu, Multiset.count_cons_self,
        Multiset.count_cons_of_ne (Ne.symm hwv), Multiset.count_zero]
      exact Multiset.count_pos.mpr hv
    by_cases hzw : z = w
    · subst hzw
      simp only [Multiset.count_cons_of_ne hwu, Multiset.count_cons_of_ne hwv,
        Multiset.count_cons_self, Multiset.count_zero]
      exact Multiset.count_pos.mpr hw
    simp only [Multiset.count_cons_of_ne hzu, Multiset.count_cons_of_ne hzv,
      Multiset.count_cons_of_ne hzw, Multiset.count_zero]
    omega
  have := t3c_np_mono hle
  rw [t3_np_aabc (Ne.symm hvu) (Ne.symm hwu) (Ne.symm hwv)] at this
  exact this

/-- **`y` keeps at least three block values** (new 1, the counting part). -/
theorem t3c_types_ge3 (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (h3 : 3 ≤ x.blocks.toFinset.card) (hnd : ¬ x.blocks.Nodup) :
    ∀ u v : Multiset β, ¬ ∀ w ∈ y.blocks, w = u ∨ w = v := by
  intro u v h
  have hbot : Φ ⟨x, le_refl x⟩ = ⟨y, le_refl y⟩ := fI_zero y _ (by rw [fI_iso]; simp [fI])
  have e := npairs_iso Φ ⟨x, le_refl x⟩
  rw [hbot] at e
  have h4 := t3c_np_ge4 h3 hnd
  have h2 := t3c_np_two h
  simp only at e
  omega

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

/-- The three-term relations of `W_α = (a + b) :: X` are kept by `π`, both ways (`relH`). -/
def RelW : Prop := ∀ {u v w : Multiset α} {R : Multiset (Multiset α)},
  (G.a + G.b) ::ₘ G.X = u ::ₘ v ::ₘ R → w ∈ R → (w = u + v ↔ G.π w = G.π u + G.π v)

section caseA3T

variable (h1 : G.π (G.a + G.b) = G.p + G.q) (hmax : ∀ w ∈ x.blocks, w.card ≤ G.b.card)
  (haX : G.a ∈ G.X)

include h1 hmax haX in
/-- With `b ∈ X`: `π a ∈ {p, q}`, from `π b ∈ {p, q}` and the relation `a + b = a + b` of `W_α`. -/
theorem t3c_pa_bX (hR : G.RelW) (hMX : G.b ∈ G.X) {c : Multiset α} (mc : c ∈ G.X)
    (ca : c ≠ G.a) (cb : c ≠ G.b) : G.π G.a = G.p ∨ G.π G.a = G.q := by
  obtain ⟨Z, hZ⟩ := G.pairX hMX mc (Ne.symm cb)
  have A := G.pure h1 hZ (G.bigM hmax (G.nz mc) G.a_mem) (GS.ne_self_add (G.nz mc)) (by
    rintro (⟨e, -⟩ | ⟨-, e⟩)
    · exact G.hab e.symm
    · exact ca e)
  have hb := G.g3 h1 (Or.inr rfl) hMX mc ca cb A
  obtain ⟨R, hR'⟩ := G.pairX haX hMX G.hab
  have e : G.π (G.a + G.b) = G.π G.a + G.π G.b :=
    (hR (u := G.a) (v := G.b) (w := G.a + G.b) (R := (G.a + G.b) ::ₘ R)
      (by rw [hR', Multiset.cons_swap (G.a + G.b) G.a, Multiset.cons_swap (G.a + G.b) G.b])
      (Multiset.mem_cons_self _ _)).mp rfl
  rw [h1] at e
  rcases hb with hb | hb
  · right
    rw [hb, add_comm (G.π G.a)] at e
    exact (add_left_cancel e).symm
  · left
    rw [hb] at e
    exact (add_right_cancel e).symm

include h1 hmax haX in
/-- **Case A with three block values** (given `π a = p`). -/
theorem caseA3T' (hpa : G.π G.a = G.p) {c : Multiset α} (mc : c ∈ G.X) (ca : c ≠ G.a)
    (cb : c ≠ G.b) (hty : ∀ w ∈ x.blocks, w = G.a ∨ w = G.b ∨ w = c)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hnd : ¬ x.blocks.Nodup) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  by_cases hMX : G.b ∈ G.X
  · have hMq := G.A_Mq h1 hmax haX hpa hMX mc ca cb
    have hpq : G.p ≠ G.q := fun e => G.hab (G.injX haX hMX (hpa.trans (e.trans hMq.symm)))
    have hq : ∀ c ∈ G.X, c ≠ G.b → G.π c ≠ G.q := fun c hc hcM e =>
      hcM (G.injX hc hMX (e.trans hMq.symm))
    have hMd : ∀ d ∈ G.X, d ≠ G.a → d ≠ G.b → AR x y Φ G.b d G.q (G.π d) := by
      intro d hd hda hdM
      obtain ⟨Z, hZ⟩ := G.pairX hMX hd (Ne.symm hdM)
      have A := G.pure h1 hZ (G.bigM hmax (G.nz hd) G.a_mem) (GS.ne_self_add (G.nz hd)) (by
        rintro (⟨e, -⟩ | ⟨-, e⟩)
        · exact G.hab e.symm
        · exact hda e)
      rw [hMq] at A
      exact A
    exact G.caseA_fin h1 hmax haX hpa hpq hq hMd (fun _ => G.A_MM h1 hmax hMX hpq hMq)
      (fun _ => hMq)
  · -- new 1: `q` is a new block value, so `p ≠ q`
    have hY : G.X.map G.π = G.Y := by
      have := G.hπ
      rw [Multiset.map_cons, h1, Multiset.cons_inj_right] at this
      exact this
    have hpq : G.p ≠ G.q := by
      intro hpq
      apply t3c_types_ge3 x y Φ h3 hnd (G.π G.a) (G.π c)
      intro w hw
      rw [G.hy, ← hY] at hw
      rcases Multiset.mem_cons.mp hw with rfl | hw
      · exact Or.inl hpa.symm
      rcases Multiset.mem_cons.mp hw with rfl | hw
      · exact Or.inl (hpq.symm.trans hpa.symm)
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hw
      rcases hty u (G.memX hu) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hu hMX
      · exact Or.inr rfl
    have hqX := G.s4_qX h1 haX hMX hpa hpq
    exact G.caseA_fin h1 hmax haX hpa hpq (fun c hc _ => hqX c hc)
      (fun d hd hda _ => G.A4 h1 hmax haX hpa hMX hpq hqX d hd hda) (fun h => absurd h hMX)
      (fun h => absurd h hMX)

include h1 hmax haX in
/-- **Case A with three block values.** The case `b ∉ X`, `a + c = b` is the hypothesis `hn2`
(new 2). -/
theorem caseA3T (hR : G.RelW) {c : Multiset α} (mc : c ∈ G.X) (ca : c ≠ G.a)
    (cb : c ≠ G.b) (hty : ∀ w ∈ x.blocks, w = G.a ∨ w = G.b ∨ w = c)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hnd : ¬ x.blocks.Nodup)
    (hn2 : G.b ∉ G.X → G.a + c = G.b → G.π G.a = G.p ∨ G.π G.a = G.q) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  have hor : G.π G.a = G.p ∨ G.π G.a = G.q := by
    by_cases hMX : G.b ∈ G.X
    · exact G.t3c_pa_bX h1 hmax haX hR hMX mc ca cb
    by_cases hs : G.a + c = G.b
    · exact hn2 hMX hs
    · exact G.A3 h1 haX mc ca cb hs
  rcases hor with hpa | hqa
  · exact G.caseA3T' h1 hmax haX hpa mc ca cb hty h3 hnd
  · exact G.swap.caseA3T' (show G.π (G.a + G.b) = G.q + G.p by rw [h1, add_comm]) hmax haX hqa
      mc ca cb hty h3 hnd

end caseA3T

end GS

/-! ### Small facts on block values -/

theorem t3c_three_le {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u v w : γ} (hu : u ∈ W)
    (hv : v ∈ W) (hw : w ∈ W) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : 3 ≤ W.toFinset.card := by
  have sub : ({u, v, w} : Finset γ) ⊆ W.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have hc3 : ({u, v, w} : Finset γ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [uv, uw]), Finset.card_pair vw]
  have := Finset.card_le_card sub
  omega

theorem t3c_four_le {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u v w r : γ} (hu : u ∈ W)
    (hv : v ∈ W) (hw : w ∈ W) (hr : r ∈ W) (uv : u ≠ v) (uw : u ≠ w) (ur : u ≠ r) (vw : v ≠ w)
    (vr : v ≠ r) (wr : w ≠ r) : 4 ≤ W.toFinset.card := by
  have sub : ({u, v, w, r} : Finset γ) ⊆ W.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simpa
  have hc4 : ({u, v, w, r} : Finset γ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [uv, uw, ur]),
      Finset.card_insert_of_notMem (by simp [vw, vr]), Finset.card_pair wr]
  have := Finset.card_le_card sub
  omega

/-- Five blocks with three block values: `(3,1,1)` or `(2,2,1)`. -/
theorem t3c_shape5 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (hc : W.card = 5)
    (ht : W.toFinset.card = 3) :
    (∃ u v w, W = u ::ₘ u ::ₘ u ::ₘ v ::ₘ w ::ₘ 0 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) ∨
      (∃ u v w, W = u ::ₘ u ::ₘ v ::ₘ v ::ₘ w ::ₘ 0 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero (s := W) (fun h => by rw [h] at hc; simp at hc)
  obtain ⟨v, hv, hvu, -⟩ := exists_oth3 (show 3 ≤ W.toFinset.card by omega) u u
  obtain ⟨w, hw, hwu, hwv⟩ := exists_oth3 (show 3 ≤ W.toFinset.card by omega) u v
  have hall := types3 ht hu hv hw (Ne.symm hvu) (Ne.symm hwu) (Ne.symm hwv)
  have hW : W = Multiset.replicate (W.count u) u + Multiset.replicate (W.count v) v +
      Multiset.replicate (W.count w) w := by
    ext z
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases hzu : z = u
    · subst hzu; simp [Ne.symm hvu, Ne.symm hwu, hvu, hwu]
    by_cases hzv : z = v
    · subst hzv; simp [hvu, Ne.symm hvu, Ne.symm hwv, hwv]
    by_cases hzw : z = w
    · subst hzw; simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
    rw [Multiset.count_eq_zero.mpr (fun h => by rcases hall z h with e | e | e <;> contradiction)]
    simp [Ne.symm hzu, Ne.symm hzv, Ne.symm hzw]
  have cu := Multiset.count_pos.mpr hu
  have cv := Multiset.count_pos.mpr hv
  have cw := Multiset.count_pos.mpr hw
  have hsum : W.count u + W.count v + W.count w = 5 := by
    have := congrArg Multiset.card hW
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    omega
  have key : (W.count u = 3 ∧ W.count v = 1 ∧ W.count w = 1) ∨
      (W.count u = 1 ∧ W.count v = 3 ∧ W.count w = 1) ∨
      (W.count u = 1 ∧ W.count v = 1 ∧ W.count w = 3) ∨
      (W.count u = 2 ∧ W.count v = 2 ∧ W.count w = 1) ∨
      (W.count u = 2 ∧ W.count v = 1 ∧ W.count w = 2) ∨
      (W.count u = 1 ∧ W.count v = 2 ∧ W.count w = 2) := by omega
  rcases key with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩ <;> rw [e1, e2, e3] at hW <;> simp only [Multiset.replicate_succ,
        Multiset.replicate_zero, Multiset.cons_add, Multiset.zero_add] at hW
  · exact Or.inl ⟨u, v, w, hW, Ne.symm hvu, Ne.symm hwu, Ne.symm hwv⟩
  · exact Or.inl ⟨v, u, w, by rw [hW]; t3cperm, hvu, Ne.symm hwv, Ne.symm hwu⟩
  · exact Or.inl ⟨w, u, v, by rw [hW]; t3cperm, hwu, hwv, Ne.symm hvu⟩
  · exact Or.inr ⟨u, v, w, hW, Ne.symm hvu, Ne.symm hwu, Ne.symm hwv⟩
  · exact Or.inr ⟨u, w, v, by rw [hW]; t3cperm, Ne.symm hwu, Ne.symm hvu, hwv⟩
  · exact Or.inr ⟨v, w, u, by rw [hW]; t3cperm, Ne.symm hwv, hvu, hwu⟩

/-! ### The step of the induction -/

/-- The data `GS` for an atom `{a, b}` from the induction hypothesis with three block values, and
the three-term relations of `W_α` (`relH`). -/
theorem build3T (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {a b : Multiset α} {X : Multiset (Multiset α)} (hx : x.blocks = a ::ₘ b ::ₘ X) (hab : a ≠ b)
    (htX : a + b ∉ X) (hrep : a ∈ X ∨ b ∈ X)
    (IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
      x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
      3 ≤ x'.blocks.toFinset.card → ¬ Exc x'.blocks → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
      ∃ π : Multiset α → Multiset β, x'.blocks.map π = y'.blocks ∧
        (∀ u ∈ x'.blocks, ∀ v ∈ x'.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x') (a b : Multiset α), IsAt x' e.1 a b → IsAt y' (Φ' e).1 (π a) (π b))
    (h3e : 3 ≤ ((a + b) ::ₘ X).toFinset.card) (hEe : ¬ Exc ((a + b) ::ₘ X))
    (hk : 5 ≤ x.blocks.card) :
    ∃ G : GS x y Φ, G.a = a ∧ G.b = b ∧ G.X = X ∧ G.RelW := by
  obtain ⟨e, he, heb⟩ := isAt_exists x hx
  let E : Set.Ici x := ⟨e, he.cov.le⟩
  obtain ⟨p, q, Y, hy, hE'⟩ := isAt_of_cov (push_atom x y Φ E he.cov)
  have hcx : x.blocks.card = X.card + 2 := by rw [hx]; simp
  have hfe : e.blocks.toFinset.card = X.toFinset.card + 1 := by
    rw [heb, Multiset.toFinset_cons, Finset.card_insert_of_notMem]
    rwa [Multiset.mem_toFinset]
  have hfx : x.blocks.toFinset.card ≤ X.toFinset.card + 1 := by
    rw [hx, Multiset.toFinset_cons, Multiset.toFinset_cons]
    rcases hrep with h | h
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h))]
      exact Finset.card_insert_le _ _
    · rw [Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr h)]
      exact Finset.card_insert_le _ _
  have hXle := Multiset.toFinset_card_le X
  have hce : e.blocks.card = X.card + 1 := by rw [heb]; simp
  obtain ⟨π, hπ, hinj, hat⟩ := IH e (Φ E).1 (by omega) (by rw [heb]; exact h3e)
    (by rw [heb]; exact hEe) (restrM Φ E)
  have hπ' : ((a + b) ::ₘ X).map π = (p + q) ::ₘ Y := by rw [← heb, ← hE']; exact hπ
  have hinj' : ∀ u ∈ (a + b) ::ₘ X, ∀ v ∈ (a + b) ::ₘ X, π u = π v → u = v := by
    rw [← heb]; exact hinj
  have hat' : ∀ Z : Set.Ici x, E ≤ Z → ∀ u v, IsAt E.1 Z.1 u v →
      IsAt (Φ E).1 (Φ Z).1 (π u) (π v) := fun Z hEZ u v h => hat ⟨Z.1, hEZ⟩ u v h
  let C : TB e (Φ E).1 (restrM Φ E) := ⟨π, hπ, hinj, hat⟩
  have hrel : TB.RelH C := TB.relH C (by rw [heb]; exact h3e) (by omega)
  refine ⟨GS.mk a b X hx E heb p q Y hy hE' π hπ' hinj' hat' hab htX, rfl, rfl, rfl, ?_⟩
  intro u v w R h hw
  exact hrel (by rw [heb]; exact h) hw

/-- **Step 1** (hypothesis): the merged block goes to the merged block. -/
def Step1T3 (α β : Type*) [DecidableEq α] [DecidableEq β] : Prop :=
  ∀ (s : Multiset α) (t : Multiset β) (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (G : GS x y Φ), x.blocks.toFinset.card = 3 →
    5 ≤ x.blocks.card → G.RelW → G.a ∈ G.X →
    ((∀ w ∈ x.blocks, w.card ≤ G.b.card) ∨ ((∀ w ∈ x.blocks, w.card ≤ G.a.card) ∧ G.b ∉ G.X ∧
      ∀ w ∈ G.X, w ≠ G.a → G.X.count w ≤ 1)) →
    G.π (G.a + G.b) = G.p + G.q

/-- **New 2** (hypothesis): with `b ∉ X` and `a + c = b`, `π a ∈ {p, q}`. -/
def New2T3 (α β : Type*) [DecidableEq α] [DecidableEq β] : Prop :=
  ∀ (s : Multiset α) (t : Multiset β) (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (G : GS x y Φ), x.blocks.toFinset.card = 3 →
    5 ≤ x.blocks.card → G.RelW → G.a ∈ G.X → (∀ w ∈ x.blocks, w.card ≤ G.b.card) →
    G.b ∉ G.X → G.π (G.a + G.b) = G.p + G.q → ∀ c ∈ G.X, c ≠ G.a → G.a + c = G.b →
    G.π G.a = G.p ∨ G.π G.a = G.q

/-- **The choice of `α` with five blocks** (hypothesis): if both choices give an exception, the
blocks are `{a, a, 2a, 2a, 3a}`. -/
def K5T3 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (u v w : Multiset α), u ≠ v → u ≠ w → v ≠ w → u ≠ 0 → v ≠ 0 → w ≠ 0 →
    u.card ≤ w.card → v.card ≤ w.card →
    Exc ((u + w) ::ₘ u ::ₘ v ::ₘ v ::ₘ 0) → Exc ((v + w) ::ₘ v ::ₘ u ::ₘ u ::ₘ 0) →
    (u + u = v ∧ u + v = w) ∨ (v + v = u ∧ v + u = w)

section assemble

variable (S1 : Step1T3 α β) (N2 : New2T3 α β)

include S1 N2 in
/-- The step with `α = {a, M}`, `a` repeated, `M` of largest size. -/
theorem t3c_stepA (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
      x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
      3 ≤ x'.blocks.toFinset.card → ¬ Exc x'.blocks → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
      ∃ π : Multiset α → Multiset β, x'.blocks.map π = y'.blocks ∧
        (∀ u ∈ x'.blocks, ∀ v ∈ x'.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x') (a b : Multiset α), IsAt x' e.1 a b → IsAt y' (Φ' e).1 (π a) (π b))
    (ht : x.blocks.toFinset.card = 3) (hk : 5 ≤ x.blocks.card) {a M : Multiset α}
    {X : Multiset (Multiset α)} (hx : x.blocks = a ::ₘ M ::ₘ X) (haM : a ≠ M) (haX : a ∈ X)
    (hmax : ∀ w ∈ x.blocks, w.card ≤ M.card) (hEα : ¬ Exc ((a + M) ::ₘ X)) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  have big : ∀ v, v ≠ 0 → ∀ w ∈ x.blocks, M + v ≠ w := fun v hv w hw h => by
    have := hmax w hw
    rw [← h, Multiset.card_add] at this
    have := cpos hv
    omega
  have hMx : M ∈ x.blocks := by rw [hx]; simp
  have hax : a ∈ x.blocks := by rw [hx]; simp
  have htX : a + M ∉ X := fun h => big a (x.blocks_ne_zero a hax) _
    (by rw [hx]; simp [h]) (add_comm M a)
  obtain ⟨c, hcx, hca, hcM⟩ := exists_oth3 (show 3 ≤ x.blocks.toFinset.card by omega) a M
  have hcX : c ∈ X := by
    rw [hx] at hcx
    rcases Multiset.mem_cons.mp hcx with e | h
    · exact absurd e hca
    rcases Multiset.mem_cons.mp h with e | h
    · exact absurd e hcM
    · exact h
  have htc : a + M ≠ c := fun e => htX (e ▸ hcX)
  have hta : a + M ≠ a := GS.ne_self_add (x.blocks_ne_zero M hMx)
  have h3e : 3 ≤ ((a + M) ::ₘ X).toFinset.card :=
    t3c_three_le (Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem haX)
      (Multiset.mem_cons_of_mem hcX) hta htc hca.symm
  obtain ⟨G, rfl, rfl, rfl, hR⟩ := build3T x y Φ hx haM htX (Or.inl haX) IH h3e hEα hk
  have hty := types3 ht hax hMx hcx haM hca.symm hcM.symm
  have hnd : ¬ x.blocks.Nodup := by
    intro h
    have h2 := Multiset.count_eq_one_of_mem h hax
    have := congrArg (Multiset.count G.a) G.hx
    rw [Multiset.count_cons_self, Multiset.count_cons_of_ne haM, h2] at this
    have := Multiset.count_pos.mpr haX
    omega
  have h1 := S1 s t x y Φ G ht hk hR haX (Or.inl hmax)
  exact G.caseA3T h1 hmax haX hR hcX hca hcM hty (by omega) hnd
    (fun hbX hs => N2 s t x y Φ G ht hk hR haX hmax hbX h1 c hcX hca hs)

include S1 in
/-- The step with `α = {M, b}`, only `M` repeated. -/
theorem t3c_stepB (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
      x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
      3 ≤ x'.blocks.toFinset.card → ¬ Exc x'.blocks → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
      ∃ π : Multiset α → Multiset β, x'.blocks.map π = y'.blocks ∧
        (∀ u ∈ x'.blocks, ∀ v ∈ x'.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x') (a b : Multiset α), IsAt x' e.1 a b → IsAt y' (Φ' e).1 (π a) (π b))
    (ht : x.blocks.toFinset.card = 3) (hk : 6 ≤ x.blocks.card) {M b : Multiset α}
    {X : Multiset (Multiset α)} (hx : x.blocks = M ::ₘ b ::ₘ X) (hMb : M ≠ b) (hMX : M ∈ X)
    (hbX : b ∉ X) (hmax : ∀ w ∈ x.blocks, w.card ≤ M.card)
    (honly : ∀ w ∈ x.blocks, 2 ≤ x.blocks.count w → w = M) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  have big : ∀ v, v ≠ 0 → ∀ w ∈ x.blocks, M + v ≠ w := fun v hv w hw h => by
    have := hmax w hw
    rw [← h, Multiset.card_add] at this
    have := cpos hv
    omega
  have hMx : M ∈ x.blocks := by rw [hx]; simp
  have hbx : b ∈ x.blocks := by rw [hx]; simp
  have htX : M + b ∉ X := fun h => big b (x.blocks_ne_zero b hbx) _ (by rw [hx]; simp [h]) rfl
  obtain ⟨c, hcx, hcM, hcb⟩ := exists_oth3 (show 3 ≤ x.blocks.toFinset.card by omega) M b
  have hcX : c ∈ X := by
    rw [hx] at hcx
    rcases Multiset.mem_cons.mp hcx with e | h
    · exact absurd e hcM
    rcases Multiset.mem_cons.mp h with e | h
    · exact absurd e hcb
    · exact h
  have htc : M + b ≠ c := fun e => htX (e ▸ hcX)
  have htM : M + b ≠ M := GS.ne_self_add (x.blocks_ne_zero b hbx)
  have h3e : 3 ≤ ((M + b) ::ₘ X).toFinset.card :=
    t3c_three_le (Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hMX)
      (Multiset.mem_cons_of_mem hcX) htM htc hcM.symm
  have hEα : ¬ Exc ((M + b) ::ₘ X) := not_exc_of_card (by
    have := congrArg Multiset.card hx
    simp only [Multiset.card_cons] at this ⊢
    omega)
  obtain ⟨G, rfl, rfl, rfl, hR⟩ := build3T x y Φ hx hMb htX (Or.inl hMX) IH h3e hEα (by omega)
  have h1 := S1 s t x y Φ G ht (by omega) hR hMX (Or.inr ⟨hmax, hbX, fun w hw hwM => by
    by_contra h
    apply hwM (honly w (by rw [hx]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hw)) ?_)
    rw [hx, Multiset.count_cons, Multiset.count_cons]
    omega⟩)
  exact G.caseB4T h1 hmax hbX hMX hcX hcM

end assemble

/-! ### The choice of `α` with five blocks -/

theorem t3c_exc_aa {p q r : Multiset α} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (h : Exc (r ::ₘ q ::ₘ p ::ₘ p ::ₘ 0)) :
    p = q + r ∨ r = q + p ∨ q = r + p ∨ r = p + p ∨ q = p + p := by
  obtain ⟨e, f, g, hW, hr⟩ := exc_cases h
  have hep : e = p := by
    by_contra hne
    have := congrArg (Multiset.count e) hW
    simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_zero] at this
    split_ifs at this <;> simp_all
  subst hep
  have h2 : r ::ₘ q ::ₘ 0 = f ::ₘ g ::ₘ 0 := by
    have : e ::ₘ e ::ₘ (r ::ₘ q ::ₘ 0) = e ::ₘ e ::ₘ (f ::ₘ g ::ₘ 0) := by
      calc e ::ₘ e ::ₘ (r ::ₘ q ::ₘ 0) = r ::ₘ q ::ₘ e ::ₘ e ::ₘ 0 := by t3cperm
        _ = e ::ₘ e ::ₘ f ::ₘ {g} := hW
        _ = e ::ₘ e ::ₘ (f ::ₘ g ::ₘ 0) := by simp [Multiset.singleton_eq_cons_iff]
    exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp this)
  have hf : f ∈ r ::ₘ q ::ₘ 0 := by rw [h2]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hf
  rcases hf with rfl | rfl
  · have hg : q = g := by
      have := (Multiset.cons_inj_right _).mp h2
      simpa using this
    subst hg
    rcases hr with h | h | h
    · exact Or.inl (h.trans (add_comm _ _))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · have hg : r = g := by
      have h3 : f ::ₘ r ::ₘ 0 = f ::ₘ g ::ₘ 0 := by rw [← h2]; t3cperm
      have := (Multiset.cons_inj_right _).mp h3
      simpa using this
    subst hg
    rcases hr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem t3c_k5_one {u v w : Multiset α} (huv : u ≠ v) (hvw : v ≠ w) (u0 : u ≠ 0) (w0 : w ≠ 0)
    (hv : v.card ≤ w.card) (E : Exc ((u + w) ::ₘ u ::ₘ v ::ₘ v ::ₘ 0)) :
    u + w = v + v ∨ u = v + v := by
  have cu := cpos u0
  have cw := cpos w0
  have n1 : v ≠ u + w := fun e => by
    have := congrArg Multiset.card e; rw [Multiset.card_add] at this; omega
  have n2 : u ≠ u + w := fun e => by
    have := congrArg Multiset.card e; rw [Multiset.card_add] at this; omega
  rcases t3c_exc_aa huv.symm n1 n2 E with h | h | h | h | h
  · have := congrArg Multiset.card h; simp only [Multiset.card_add] at this; omega
  · exact absurd (add_left_cancel h) hvw.symm
  · have := congrArg Multiset.card h; simp only [Multiset.card_add] at this; omega
  · exact Or.inl h
  · exact Or.inr h

theorem k5T3 : K5T3 α := by
  intro u v w huv huw hvw u0 v0 w0 hu hv E1 E2
  have A := t3c_k5_one huv hvw u0 w0 hv E1
  have B := t3c_k5_one huv.symm huw v0 w0 hu E2
  have cnt : ∀ {a b c d : Multiset α}, a + b = c + d → ∀ z, a.count z + b.count z = c.count z + d.count z :=
    fun h z => by rw [← Multiset.count_add, ← Multiset.count_add, h]
  have cnt1 : ∀ {a c d : Multiset α}, a = c + d → ∀ z, a.count z = c.count z + d.count z :=
    fun h z => by rw [← Multiset.count_add, h]
  rcases A with A | A <;> rcases B with B | B
  · exact absurd (Multiset.ext.mpr fun z => by have := cnt A z; have := cnt B z; omega) huv
  · refine Or.inl ⟨B.symm, Multiset.ext.mpr fun z => ?_⟩
    have := cnt A z; have := cnt1 B z; rw [Multiset.count_add]; omega
  · refine Or.inr ⟨A.symm, Multiset.ext.mpr fun z => ?_⟩
    have := cnt1 A z; have := cnt B z; rw [Multiset.count_add]; omega
  · exact absurd (Multiset.ext.mpr fun z => by
      have := cnt1 A z; have := cnt1 B z; simp only [Multiset.count_zero]; omega) u0

section final

variable (S1 : Step1T3 α β) (N2 : New2T3 α β) (K5 : K5T3 α)

include S1 N2 K5 in
theorem multiA3T_aux : ∀ n (x : MultisetPartition s) (y : MultisetPartition t),
    x.blocks.card - x.blocks.toFinset.card = n → 3 ≤ x.blocks.toFinset.card → ¬ Exc x.blocks →
    ∀ Φ : Set.Ici x ≃o Set.Ici y,
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn h3 hE Φ
    by_cases h4 : 4 ≤ x.blocks.toFinset.card
    · exact multiA4T x y h4 Φ
    have ht : x.blocks.toFinset.card = 3 := by omega
    have hle := Multiset.toFinset_card_le x.blocks
    by_cases hnd : x.blocks.Nodup
    · exact multiA_nodup x y hnd (by omega) Φ
    have hlt : x.blocks.toFinset.card < x.blocks.card := lt_of_le_of_ne hle
      (fun h => hnd (Multiset.toFinset_card_eq_card_iff_nodup.mp h))
    by_cases hc4 : x.blocks.card = 4
    · exact multiA_k4T3 x y hc4 ht hE Φ
    have hk : 5 ≤ x.blocks.card := by omega
    have IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
        x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
        3 ≤ x'.blocks.toFinset.card → ¬ Exc x'.blocks → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
        ∃ π : Multiset α → Multiset β, x'.blocks.map π = y'.blocks ∧
          (∀ u ∈ x'.blocks, ∀ v ∈ x'.blocks, π u = π v → u = v) ∧
          ∀ (e : Set.Ici x') (a b : Multiset α), IsAt x' e.1 a b →
            IsAt y' (Φ' e).1 (π a) (π b) :=
      fun x' y' h1 h2 h3' Φ' => ih _ (by omega) x' y' rfl h2 h3' Φ'
    have hne : x.blocks.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨M0, hM0, hmax0⟩ := Finset.exists_max_image x.blocks.toFinset Multiset.card hne
    have hmax : ∀ w ∈ x.blocks, w.card ≤ M0.card := fun w hw =>
      hmax0 w (Multiset.mem_toFinset.mpr hw)
    have hM0' : M0 ∈ x.blocks := Multiset.mem_toFinset.mp hM0
    have big : ∀ v, v ≠ 0 → ∀ w ∈ x.blocks, M0 + v ≠ w := fun v hv w hw h => by
      have := hmax w hw
      rw [← h, Multiset.card_add] at this
      have := cpos hv
      omega
    have h0 := x.blocks_ne_zero
    by_cases hk5 : x.blocks.card = 5
    · rcases t3c_shape5 hk5 ht with ⟨u, v, w, hx, huv, huw, hvw⟩ | ⟨u, v, w, hx, huv, huw, hvw⟩
      · exact multiA_aaabc x y hx huv huw hvw Φ
      have mu : u ∈ x.blocks := by rw [hx]; simp
      have mv : v ∈ x.blocks := by rw [hx]; simp
      have mw : w ∈ x.blocks := by rw [hx]; simp
      have u0 := h0 u mu
      have v0 := h0 v mv
      have w0 := h0 w mw
      have hM : M0 = u ∨ M0 = v ∨ M0 = w := by
        rw [hx] at hM0'; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hM0'
        tauto
      rcases hM with rfl | rfl | rfl
      · -- `M0 = u`: `α = {v, u}`, four block values in `W_α`
        have hx' : x.blocks = v ::ₘ M0 ::ₘ (M0 ::ₘ v ::ₘ w ::ₘ 0) := by rw [hx]; t3cperm
        refine t3c_stepA S1 N2 x y Φ IH ht hk hx' (Ne.symm huv) (by simp) hmax ?_
        apply not_exc_of_types
        have e1 : v + M0 ≠ M0 := by rw [add_comm]; exact GS.ne_self_add v0
        have e2 : v + M0 ≠ v := GS.ne_self_add u0
        have e3 : v + M0 ≠ w := by rw [add_comm]; exact big v v0 w mw
        exact t3c_four_le (Multiset.mem_cons_self _ _) (by simp) (by simp) (by simp) e1 e2 e3
          huv huw hvw
      · -- `M0 = v`: `α = {u, v}`
        have hx' : x.blocks = u ::ₘ M0 ::ₘ (u ::ₘ M0 ::ₘ w ::ₘ 0) := by rw [hx]; t3cperm
        refine t3c_stepA S1 N2 x y Φ IH ht hk hx' huv (by simp) hmax ?_
        apply not_exc_of_types
        have e1 : u + M0 ≠ u := GS.ne_self_add v0
        have e2 : u + M0 ≠ M0 := by rw [add_comm]; exact GS.ne_self_add u0
        have e3 : u + M0 ≠ w := by rw [add_comm]; exact big u u0 w mw
        exact t3c_four_le (Multiset.mem_cons_self _ _) (by simp) (by simp) (by simp) e1 e2 e3
          huv huw hvw
      · -- `M0 = w`, the single block
        by_cases E1 : Exc ((u + M0) ::ₘ u ::ₘ v ::ₘ v ::ₘ 0)
        · by_cases E2 : Exc ((v + M0) ::ₘ v ::ₘ u ::ₘ u ::ₘ 0)
          · rcases K5 u v M0 huv huw hvw u0 v0 w0 (hmax u mu) (hmax v mv) E1 E2 with
              ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact multiA_aa22c x y hx e1 e2 Φ
            · exact multiA_aa22c x y (by rw [hx]; t3cperm) e1 e2 Φ
          · have hx' : x.blocks = v ::ₘ M0 ::ₘ (v ::ₘ u ::ₘ u ::ₘ 0) := by rw [hx]; t3cperm
            exact t3c_stepA S1 N2 x y Φ IH ht hk hx' hvw (by simp) hmax E2
        · have hx' : x.blocks = u ::ₘ M0 ::ₘ (u ::ₘ v ::ₘ v ::ₘ 0) := by rw [hx]; t3cperm
          exact t3c_stepA S1 N2 x y Φ IH ht hk hx' huw (by simp) hmax E1
    have hk6 : 6 ≤ x.blocks.card := by omega
    by_cases hA : ∃ a ∈ x.blocks, 2 ≤ x.blocks.count a ∧ a ≠ M0
    · -- case A
      obtain ⟨a, ha, ha2, haM⟩ := hA
      obtain ⟨X, hX⟩ := decomp2 ha hM0' haM
      have haX : a ∈ X := by
        have := congrArg (Multiset.count a) hX
        rw [Multiset.count_cons_self, Multiset.count_cons_of_ne haM] at this
        exact Multiset.count_pos.mp (by omega)
      refine t3c_stepA S1 N2 x y Φ IH ht hk hX haM haX hmax (not_exc_of_card ?_)
      have := congrArg Multiset.card hX
      simp only [Multiset.card_cons] at this ⊢
      omega
    · -- case B
      push Not at hA
      obtain ⟨r, hr⟩ : ∃ r, 1 < x.blocks.count r := by
        by_contra H
        push Not at H
        exact hnd (Multiset.nodup_iff_count_le_one.mpr H)
      have hrM : r = M0 := by
        by_contra h
        have := hA r (Multiset.count_pos.mp (by omega)) (by omega)
        exact h this
      rw [hrM] at hr
      obtain ⟨b, hb, hbM⟩ : ∃ b ∈ x.blocks, b ≠ M0 := by
        obtain ⟨d, hd, hd1, -⟩ := exists_oth3 (show 3 ≤ x.blocks.toFinset.card by omega) M0 M0
        exact ⟨d, hd, hd1⟩
      have hb1 : x.blocks.count b ≤ 1 := by
        by_contra h
        exact hbM (hA b hb (by omega))
      obtain ⟨X, hX⟩ := decomp2 hM0' hb (Ne.symm hbM)
      have hMX : M0 ∈ X := by
        have := congrArg (Multiset.count M0) hX
        rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (Ne.symm hbM)] at this
        exact Multiset.count_pos.mp (by omega)
      have hbX : b ∉ X := by
        intro h
        have := congrArg (Multiset.count b) hX
        rw [Multiset.count_cons_of_ne hbM, Multiset.count_cons_self] at this
        have := Multiset.count_pos.mpr h
        omega
      exact t3c_stepB S1 x y Φ IH ht hk6 hX (Ne.symm hbM) hMX hbX hmax hA

include S1 N2 K5 in
/-- **(A) with three block values, given step 1, new 2 and the choice for five blocks.** -/
theorem multiA3T_of (x : MultisetPartition s) (y : MultisetPartition t)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hE : ¬ Exc x.blocks) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) :=
  multiA3T_aux S1 N2 K5 _ x y rfl h3 hE Φ

end final

/-- **(A) with three block values, given step 1 and new 2.** -/
theorem multiA3T_of2 (S1 : Step1T3 α β) (N2 : New2T3 α β) (x : MultisetPartition s) (y : MultisetPartition t)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hE : ¬ Exc x.blocks) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) :=
  multiA3T_aux S1 N2 k5T3 _ x y rfl h3 hE Φ

end multiT3c

end OMA.S_oeis_a369713
