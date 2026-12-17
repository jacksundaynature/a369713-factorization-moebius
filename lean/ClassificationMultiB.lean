import ClassificationMultiA1
import ClassificationUpper5
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Classification `(B)` with repeated blocks

Assuming `(A)` (the hypothesis `HA`: for every `x` with at least four different blocks and every
isomorphism `Φ` of upper intervals, a renaming `π` of the blocks with the multiplicities and
the atoms), at least four different blocks give `Φ (upMap x A) = upMap y (ren π A)` for every
partition `A` of the blocks (`multiB`).

Parts: tactics; the lower-cover differences (`split_D`, `split_D3`); same atoms give the same
rank-two element (`tri_unique`, `same_tri`, `same_pair`); the three-term relation (`rel3`, `rel`);
the atoms of `T` and `P` move along `π` (`atT`, `atP`); the exceptions die on `[β, 1̂]`
(`ex_loop`, `ex_non`; there `a + b` is a new block, `noPendT`, `noPendP`, so `[β, 1̂]` keeps all
different blocks); `(B2)` with four different blocks (`b2T`, `b2P`, `b2P_any`, `good_le2`); the
lower-cover lemma (`lc_bound`, `lc_types`, `lc_or`); the route through `K` (`pitilde`, `croute_T`,
`croute_P`), with `K` chosen so that `u` keeps all but one different block (`expose`, `expose4`);
with four or five different blocks, the strong lower-cover lemma (`lc_C`) and `K` keeping all
different blocks (`two_out`, `path_core`, `star_core`, `core5`, `good_of_exc5`, `star_core4`,
`core4`, `good_of_exc4`); the induction (`good_all`, `multiB`).
-/

-- ===== part MBtac =====

section mbtac

/-!
# A closing tactic for equalities of multisets

`mcc` proves a goal `a = b` between multisets, or closes any goal through a hypothesis `a ≠ b`,
by comparing the counts of one element on both sides of all equalities in the context
(the counts are additive, so `omega` finishes).
-/

open Lean Meta Elab Tactic

namespace OMA.S_oeis_a369713.MBtac

/-- Try to prove the goal `g : a = b` (multisets) by counts. -/
def proveByCount (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let gs ← evalTacticAt (← `(tactic| ext $(mkIdent `xx):ident)) g
    let [g1] := gs | throwError "ext"
    let g2 ← g1.withContext do
      let lctx ← getLCtx
      let some xd := lctx.findFromUserName? `xx | throwError "no xx"
      let xT ← inferType xd.toExpr
      let mut gcur := g1
      for d in lctx do
        if d.isImplementationDetail then continue
        let ty := (← instantiateMVars d.type).consumeMData
        if let some (t, _, _) := ty.eq? then
          if t.isAppOfArity ``Multiset 1 then
            if ← isDefEq t.appArg! xT then
              let f ← mkAppM ``Multiset.count #[xd.toExpr]
              let pf ← mkAppM ``congrArg #[f, d.toExpr]
              let pty ← inferType pf
              let (_, gnew) ← (← gcur.assert `hcnt pty pf).intro1P
              gcur := gnew
      pure gcur
    let rest ← evalTacticAt (← `(tactic| ((try simp only [Multiset.count_add, Multiset.count_zero] at *); omega))) g2
    if rest.isEmpty then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

elab "mcc0" : tactic => do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if let some (t, _, _) := ty.eq? then
    if t.isAppOfArity ``Multiset 1 then
      if ← proveByCount g then
        replaceMainGoal []
        return
  let found ← g.withContext do
    let lctx ← getLCtx
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let ty ← whnfR ty
      if let some (p) := ty.not? then
        if let some (t, a, b) := p.eq? then
          if t.isAppOfArity ``Multiset 1 then
            let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
            if ← proveByCount m.mvarId! then
              return some (m, d.toExpr)
      else if ty.isArrow then
        let p := ty.bindingDomain!
        if ty.bindingBody!.isConstOf ``False then
          if let some (t, a, b) := p.eq? then
            if t.isAppOfArity ``Multiset 1 then
              let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
              if ← proveByCount m.mvarId! then
                return some (m, d.toExpr)
    return none
  match found with
  | some (m, h) =>
    g.withContext do
      let m ← instantiateMVars m
      let fls := mkApp h m
      let pf ← mkAppOptM ``False.elim #[← g.getType, fls]
      g.assign pf
      replaceMainGoal []
  | none => throwError "mcc failed {g}"

/-- `mcc0`, after introducing the hypothesis of a goal `a ≠ b`. -/
macro "mcc" : tactic => `(tactic| first | assumption | mcc0 | (intro; mcc0))

/-- Split the six cases of `belowT`. -/
macro "rcT" h:ident : tactic => `(tactic| rcases $h:ident with (⟨e1, e2⟩ | ⟨e1, e2⟩) |
  (⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩) | ⟨⟨e1, e2⟩ | ⟨e1, e2⟩, em⟩ |
  ⟨⟨e1, e2⟩ | ⟨e1, e2⟩, em⟩ | ⟨⟨e1, e2⟩ | ⟨e1, e2⟩, em⟩)

/-- Split the two cases of `belowP`. -/
macro "rcP" h:ident : tactic => `(tactic| rcases $h:ident with (⟨e1, e2⟩ | ⟨e1, e2⟩) |
  (⟨e1, e2⟩ | ⟨e1, e2⟩))

end OMA.S_oeis_a369713.MBtac

example (p q r : Multiset ℕ) (hq : q ≠ 0) (h : p = p + q) : False := by mcc
example (p q r t : Multiset ℕ) (h1 : p = q + r) (h2 : p = r + t) : q = t := by mcc
example (p q r t : Multiset ℕ) (hrq : r ≠ q) (h1 : p = q + r) (h2 : p = r + t) (h3 : r = t) :
    1 = 2 := by mcc

end mbtac

-- ===== part MB1 =====

/-!
# Repeated blocks, (B) part 1: the lower-cover lemma

`D = M - Y` where `M` is the multiset of group sums of `A` and `Y` is a value covering the group sums
of every lower cover of `A`. Every block value `c` of a group with at least two members lies in
`Y - M`, or `c + d ∈ M - Y` for some `d ∈ Y - M`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb1

variable {α : Type*} [DecidableEq α]

theorem tsub_of_add_eq {γ : Type*} [DecidableEq γ] {Y X M Z : Multiset γ} (h : Y + X = M + Z) :
    Y - M = Z - X := by
  ext v
  have := congrArg (Multiset.count v) h
  simp only [Multiset.count_add] at this
  simp only [Multiset.count_sub]
  omega

theorem ne_add_left'' {a b : Multiset α} (hb : b ≠ 0) : a + b ≠ a := fun e => by
  have := congrArg Multiset.card e
  rw [Multiset.card_add] at this
  have := Multiset.card_pos.mpr hb
  omega

/-- One lower cover: the block `a` lies in `Y - M`, or `b ∈ Y - M` and `a + b ∈ M - Y`. -/
theorem split_D {Y M : Multiset (Multiset α)} {t1 t2 a b : Multiset α}
    (E : Y + (t1 ::ₘ t2 ::ₘ {a + b}) = M + ((t1 + t2) ::ₘ a ::ₘ {b}))
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : Y ≠ M) :
    a ∈ Y - M ∨ (b ∈ Y - M ∧ a + b ∈ M - Y) := by
  have nab : a + b ≠ a := ne_add_left'' hb
  have nba : a + b ≠ b := by rw [add_comm]; exact ne_add_left'' ha
  have key : ∀ t : Multiset α, Y + (a ::ₘ t ::ₘ {a + b}) = M + ((a + t) ::ₘ a ::ₘ {b}) →
      b ∈ Y - M ∧ a + b ∈ M - Y := by
    intro t E'
    have E2 : Y + (t ::ₘ {a + b}) = M + ((a + t) ::ₘ {b}) := by
      ext v
      have := congrArg (Multiset.count v) E'
      simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton] at this ⊢
      split_ifs at this ⊢ <;> omega
    have hbt : b ≠ t := by
      rintro rfl
      apply hne
      have : Y + (b ::ₘ {a + b}) = M + (b ::ₘ {a + b}) := by
        rw [E2]; congr 1; exact Multiset.cons_swap _ _ _
      exact add_right_cancel this
    have nat : a + t ≠ a + b := fun e => hbt (add_left_cancel e).symm
    have h1 := tsub_of_add_eq E2
    have h2 := tsub_of_add_eq E2.symm
    refine ⟨?_, ?_⟩
    · rw [h1, ← Multiset.count_pos, Multiset.count_sub]
      simp only [Multiset.count_cons, Multiset.count_singleton]
      simp [hbt, nba.symm, Ne.symm nba] <;> split_ifs <;> omega
    · rw [h2, ← Multiset.count_pos, Multiset.count_sub]
      simp only [Multiset.count_cons, Multiset.count_singleton]
      simp [nat.symm, nat, nba, nba.symm]
  by_cases hA : a ∈ Y - M
  · exact Or.inl hA
  right
  have h1 := tsub_of_add_eq E
  rw [h1, ← Multiset.count_pos, Multiset.count_sub] at hA
  simp only [Multiset.count_cons, Multiset.count_singleton] at hA
  have ht : a = t1 ∨ a = t2 := by
    by_contra c
    push Not at c
    simp only [c.1, c.2, nab.symm, if_false, if_true] at hA
    split_ifs at hA <;> omega
  rcases ht with rfl | rfl
  · exact key t2 E
  · apply key t1
    rw [show t1 ::ₘ a ::ₘ ({a + b} : Multiset (Multiset α)) = a ::ₘ t1 ::ₘ {a + b} from
      Multiset.cons_swap _ _ _, add_comm t1 a] at E
    exact E

/-- `Y - M` has at most three members, and with three members it is `{t₁+t₂, a, b}`. -/
theorem split_D3 {Y M : Multiset (Multiset α)} {t1 t2 a b : Multiset α}
    (E : Y + (t1 ::ₘ t2 ::ₘ {a + b}) = M + ((t1 + t2) ::ₘ a ::ₘ {b})) :
    (Y - M).card ≤ 3 ∧ ((Y - M).card = 3 → a ∈ Y - M) := by
  have h1 := tsub_of_add_eq E
  have hle : Y - M ≤ (t1 + t2) ::ₘ a ::ₘ {b} := by rw [h1]; exact Multiset.sub_le_self _ _
  have hc : ((t1 + t2) ::ₘ a ::ₘ ({b} : Multiset (Multiset α))).card = 3 := by simp
  refine ⟨hc ▸ Multiset.card_le_card hle, fun h3 => ?_⟩
  have : Y - M = (t1 + t2) ::ₘ a ::ₘ {b} :=
    Multiset.eq_of_le_of_card_le hle (by rw [hc, h3])
  rw [this]; simp

end mb1

end OMA.S_oeis_a369713

-- ===== part MB2 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 2: the triangle with three different blocks

A rank-two value above the three pairs of three different blocks is the merge of the three.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb2

variable {α : Type*} [DecidableEq α]

theorem nz_of {W : Multiset (Multiset α)} (h0 : ∀ x ∈ W, x ≠ 0) {g : Multiset α} (h : g ∈ W) :
    g ≠ 0 := h0 g h

/-- Three different blocks: the value above their three pairs is their merge. -/
theorem tri_unique {W M R : Multiset (Multiset α)} {p q r : Multiset α} (h0 : ∀ x ∈ W, x ≠ 0)
    (hW : W = p ::ₘ q ::ₘ r ::ₘ R) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : PB W M p q) (h2 : PB W M p r) (h3 : PB W M q r) : M = (p + q + r) ::ₘ R := by
  have np : p ≠ 0 := h0 p (by rw [hW]; simp)
  have nq : q ≠ 0 := h0 q (by rw [hW]; simp)
  have nr : r ≠ 0 := h0 r (by rw [hW]; simp)
  rcases dich2 h1 with ⟨r', R', hW', hM⟩ | ⟨r', t', R', hW', hM, s1, s2, s3, s4⟩ |
      ⟨r', t', R', hW', hM, e⟩ | ⟨r', t', R', hW', hM, e⟩
  · have nr' : r' ≠ 0 := h0 r' (by rw [hW']; simp)
    have b2 := belowT h0 hW' hM h2
    have b3 := belowT h0 hW' hM h3
    by_cases hrr : r = r'
    · subst hrr
      rw [hW] at hW'
      have : R = R' := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp
        ((Multiset.cons_inj_right _).mp hW'))
      rw [hM, this]
    exfalso
    rcT b2 <;>
    first
    | mcc
    | rcT b3 <;>
      mcc
  · have nr' : r' ≠ 0 := h0 r' (by rw [hW']; simp)
    have nt' : t' ≠ 0 := h0 t' (by rw [hW']; simp)
    have b2 := belowP h0 hW' hM s1 s2 s3 s4 h2
    have b3 := belowP h0 hW' hM s1 s2 s3 s4 h3
    exfalso
    rcP b2 <;>
    first
    | mcc
    | rcP b3 <;> mcc
  · have nr' : r' ≠ 0 := h0 r' (by rw [hW']; simp)
    have nt' : t' ≠ 0 := h0 t' (by rw [hW']; simp)
    have b2 := belowT h0 hW' hM h2
    exfalso
    rcT b2 <;>
    mcc
  · have nr' : r' ≠ 0 := h0 r' (by rw [hW']; simp)
    have nt' : t' ≠ 0 := h0 t' (by rw [hW']; simp)
    have b3 := belowT h0 hW' hM h3
    exfalso
    rcT b3 <;>
    mcc

end mb2

end OMA.S_oeis_a369713

-- ===== part MB3 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 3: rank-two values with the same pairs below, triangle case

`T(p,p,q)` (`q = p` allowed) is the only rank-two value with its pairs below, except
`P(pp|pq)`, and `T(p,p,2p)` when `q = p`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb3

variable {α : Type*} [DecidableEq α]

/-- The three inner pairs of a triangle are below it. -/
theorem tri_in {W M R : Multiset (Multiset α)} {u v w : Multiset α}
    (hW : W = u ::ₘ v ::ₘ w ::ₘ R) (hM : M = (u + v + w) ::ₘ R) :
    PB W M u v ∧ PB W M u w ∧ PB W M v w := by
  refine ⟨⟨w ::ₘ R, hW, u + v, w, R, rfl, hM⟩, ⟨v ::ₘ R, ?_, u + w, v, R, rfl, ?_⟩,
    ⟨u ::ₘ R, ?_, v + w, u, R, rfl, ?_⟩⟩
  · rw [hW, Multiset.cons_swap v w]
  · rw [hM, add_right_comm]
  · rw [hW, Multiset.cons_swap u v, Multiset.cons_swap u w]
  · rw [hM]; congr 1; abel

/-- Same pairs below as `PB` of two values. -/
def AtEq (W M1 M2 : Multiset (Multiset α)) : Prop := ∀ u v, PB W M1 u v ↔ PB W M2 u v

theorem cons2_cancel {p q r r' : Multiset α} {R R' : Multiset (Multiset α)}
    (h : p ::ₘ q ::ₘ r ::ₘ R = p ::ₘ q ::ₘ r' ::ₘ R') (e : r = r') : R = R' := by
  subst e
  exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp
    ((Multiset.cons_inj_right _).mp h))

/-- Values of the same shape over the same multiset agree. -/
theorem tri_same {W R R' : Multiset (Multiset α)} {u v w : Multiset α}
    (h1 : W = u ::ₘ v ::ₘ w ::ₘ R) (h2 : W = u ::ₘ v ::ₘ w ::ₘ R') : R = R' :=
  cons2_cancel (h1.symm.trans h2) rfl

theorem pt_cases {p q r : Multiset α} {R R1 : Multiset (Multiset α)}
    (h : p ::ₘ p ::ₘ q ::ₘ R = p ::ₘ p ::ₘ r ::ₘ R1) (hqr : q ≠ r) :
    ∃ X, R = r ::ₘ X ∧ R1 = q ::ₘ X := by
  have h' : q ::ₘ R = r ::ₘ R1 :=
    (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h)
  rcases Multiset.cons_eq_cons.mp h' with ⟨e, -⟩ | ⟨-, X, hR, hR1⟩
  · exact absurd e hqr
  · exact ⟨X, hR, hR1⟩

/-- **Same pairs, triangle `T(p,p,q)`.** -/
theorem same_tri {W M1 M2 R : Multiset (Multiset α)} {p q : Multiset α} (h0 : ∀ x ∈ W, x ≠ 0)
    (hW : W = p ::ₘ p ::ₘ q ::ₘ R) (hM2 : M2 = (p + p + q) ::ₘ R) (hE : AtEq W M1 M2) :
    M1 = M2 ∨ (∃ X, R = p ::ₘ X ∧ M1 = (p + p) ::ₘ (p + q) ::ₘ X) ∨
      (q = p ∧ ∃ X, R = (p + p) ::ₘ X ∧ M1 = (p + p + (p + p)) ::ₘ p ::ₘ X) := by
  have np : p ≠ 0 := h0 p (by rw [hW]; simp)
  have nq : q ≠ 0 := h0 q (by rw [hW]; simp)
  obtain ⟨i1, i2, -⟩ := tri_in hW hM2
  have hpp : PB W M1 p p := (hE p p).mpr i1
  have hpq : PB W M1 p q := (hE p q).mpr i2
  rcases dich2 hpp with ⟨r, R1, hW1, hM1⟩ | ⟨r, t, R1, hW1, hM1, s1, s2, s3, s4⟩ |
      ⟨r, t, R1, hW1, hM1, e⟩ | ⟨r, t, R1, hW1, hM1, e⟩
  · -- `M1 = T(p,p,r)`
    have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    by_cases hrq : r = q
    · left
      subst hrq
      rw [hM1, hM2, tri_same hW1 hW]
    obtain ⟨-, j2, -⟩ := tri_in hW1 hM1
    have b := belowT h0 hW hM2 ((hE p r).mp j2)
    have c := belowT h0 hW1 hM1 hpq
    have key : (r = p ∧ q = p + p) ∨ (q = p ∧ r = p + p) := by
      rcT b <;> (try mcc) <;> (rcT c <;> first | mcc | (left; exact ⟨by mcc, by mcc⟩) |
        (right; exact ⟨by mcc, by mcc⟩))
    right
    rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left
      have hqp : q ≠ p := by mcc
      subst e1
      obtain ⟨X, hR, hR1⟩ := pt_cases (hW.symm.trans hW1) hqp
      refine ⟨X, hR, ?_⟩
      rw [hM1, hR1, Multiset.cons_swap, e2, add_assoc]
    · right
      have hqr : q ≠ r := by mcc
      obtain ⟨X, hR, hR1⟩ := pt_cases (hW.symm.trans hW1) hqr
      refine ⟨e1, X, by rw [hR, e2], ?_⟩
      rw [hM1, hR1, e1, e2]
  · -- `M1 = P(pp|rt)`
    have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have nt : t ≠ 0 := h0 t (by rw [hW1]; simp)
    have b := belowP h0 hW1 hM1 s1 s2 s3 s4 hpq
    have c := belowT h0 hW hM2 ((hE r t).mp (pbP hW1 hM1).2)
    have key : (r = p ∧ t = q) ∨ (t = p ∧ r = q) := by
      rcP b <;> first | (left; exact ⟨by mcc, by mcc⟩) | (right; exact ⟨by mcc, by mcc⟩) |
        (rcT c <;> first | mcc | (left; exact ⟨by mcc, by mcc⟩) | (right; exact ⟨by mcc, by mcc⟩))
    right; left
    refine ⟨R1, ?_, ?_⟩
    · rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2] at hW1
        have := hW.symm.trans hW1
        rw [Multiset.cons_swap p q R1] at this
        exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp
          ((Multiset.cons_inj_right _).mp this))
      · rw [e1, e2] at hW1
        have := hW.symm.trans hW1
        exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp
          ((Multiset.cons_inj_right _).mp this))
    · rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hM1, e1, e2]
      · rw [hM1, e1, e2, add_comm q p]
  · -- `M1 = T(p,r,t)` with `p = r + t`
    exfalso
    have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have nt : t ≠ 0 := h0 t (by rw [hW1]; simp)
    obtain ⟨j1, j2, j3⟩ := tri_in hW1 hM1
    have b1 := belowT h0 hW hM2 ((hE p r).mp j1)
    have b2 := belowT h0 hW hM2 ((hE p t).mp j2)
    have b3 := belowT h0 hW hM2 ((hE r t).mp j3)
    rcT b1 <;> (try mcc) <;> (rcT b2 <;> (try mcc) <;> (rcT b3 <;> mcc))
  · exfalso
    have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have nt : t ≠ 0 := h0 t (by rw [hW1]; simp)
    obtain ⟨j1, j2, j3⟩ := tri_in hW1 hM1
    have b1 := belowT h0 hW hM2 ((hE p r).mp j1)
    have b2 := belowT h0 hW hM2 ((hE p t).mp j2)
    have b3 := belowT h0 hW hM2 ((hE r t).mp j3)
    rcT b1 <;> (try mcc) <;> (rcT b2 <;> (try mcc) <;> (rcT b3 <;> mcc))

end mb3

end OMA.S_oeis_a369713

-- ===== part MB4 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 4: rank-two values with the same pairs below, two-pair case

A pure `P(ab|cd)` is the only rank-two value with its pairs below, except `T(aad)` for
`P(aa|ad)` and the like.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb4

variable {α : Type*} [DecidableEq α]

theorem cons_cancel3 {a b c : Multiset α} {R R' : Multiset (Multiset α)}
    (h : a ::ₘ b ::ₘ c ::ₘ R = a ::ₘ b ::ₘ c ::ₘ R') : R = R' :=
  (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp
    ((Multiset.cons_inj_right _).mp h))

theorem L34 {u1 u2 u3 v1 v2 v3 v4 : Multiset α} {R1 R : Multiset (Multiset α)}
    (h : u1 ::ₘ u2 ::ₘ u3 ::ₘ R1 = v1 ::ₘ v2 ::ₘ v3 ::ₘ v4 ::ₘ R) (e1 : u1 = v1) (e2 : u2 = v2)
    (e3 : u3 = v3) : R1 = v4 ::ₘ R := by
  subst e1 e2 e3; exact cons_cancel3 h

theorem L34' {u1 u2 u3 v1 v2 v3 v4 : Multiset α} {R1 R : Multiset (Multiset α)}
    (h : u1 ::ₘ u2 ::ₘ u3 ::ₘ R1 = v1 ::ₘ v2 ::ₘ v3 ::ₘ v4 ::ₘ R) (e1 : u1 = v1) (e2 : u2 = v2)
    (e3 : u3 = v4) : R1 = v3 ::ₘ R := by
  subst e1 e2 e3; rw [Multiset.cons_swap v3 u3] at h; exact cons_cancel3 h

theorem L44 {u1 u2 u3 u4 v3 v4 : Multiset α} {R1 R : Multiset (Multiset α)}
    (h : u1 ::ₘ u2 ::ₘ u3 ::ₘ u4 ::ₘ R1 = u1 ::ₘ u2 ::ₘ v3 ::ₘ v4 ::ₘ R) (e3 : u3 = v3)
    (e4 : u4 = v4) : R1 = R := by
  subst e3 e4; exact (Multiset.cons_inj_right _).mp (cons_cancel3 h)

theorem L44' {u1 u2 u3 u4 v3 v4 : Multiset α} {R1 R : Multiset (Multiset α)}
    (h : u1 ::ₘ u2 ::ₘ u3 ::ₘ u4 ::ₘ R1 = u1 ::ₘ u2 ::ₘ v3 ::ₘ v4 ::ₘ R) (e3 : u3 = v4)
    (e4 : u4 = v3) : R1 = R := by
  subst e3 e4; rw [Multiset.cons_swap u4 u3] at h
  exact (Multiset.cons_inj_right _).mp (cons_cancel3 h)

set_option maxHeartbeats 4000000 in
/-- **Same pairs, pure two-pair value.** -/
theorem same_pair {W M1 M2 R : Multiset (Multiset α)} {a b c d : Multiset α}
    (h0 : ∀ x ∈ W, x ≠ 0) (hW : W = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R)
    (hM2 : M2 = (a + b) ::ₘ (c + d) ::ₘ R) (s1 : c ≠ a + b) (s2 : d ≠ a + b) (s3 : a ≠ c + d)
    (s4 : b ≠ c + d) (hE : AtEq W M1 M2) :
    M1 = M2 ∨ (a = b ∧ c = a ∧ M1 = (a + a + d) ::ₘ c ::ₘ R) ∨
      (a = b ∧ d = a ∧ M1 = (a + a + c) ::ₘ d ::ₘ R) ∨
      (c = d ∧ a = c ∧ M1 = (c + c + b) ::ₘ a ::ₘ R) ∨
      (c = d ∧ b = c ∧ M1 = (c + c + a) ::ₘ b ::ₘ R) := by
  have na : a ≠ 0 := h0 a (by rw [hW]; simp)
  have nb : b ≠ 0 := h0 b (by rw [hW]; simp)
  have nc : c ≠ 0 := h0 c (by rw [hW]; simp)
  have nd : d ≠ 0 := h0 d (by rw [hW]; simp)
  obtain ⟨i1, i2⟩ := pbP hW hM2
  have hab : PB W M1 a b := (hE a b).mpr i1
  have hcd : PB W M1 c d := (hE c d).mpr i2
  rcases dich2 hab with ⟨r, R1, hW1, hM1⟩ | ⟨r, t, R1, hW1, hM1, t1, t2, t3, t4⟩ |
      ⟨r, t, R1, hW1, hM1, e⟩ | ⟨r, t, R1, hW1, hM1, e⟩
  · have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    obtain ⟨-, j2, j3⟩ := tri_in hW1 hM1
    have ba := belowP h0 hW hM2 s1 s2 s3 s4 ((hE a r).mp j2)
    have bb := belowP h0 hW hM2 s1 s2 s3 s4 ((hE b r).mp j3)
    have bc := belowT h0 hW1 hM1 hcd
    have key : (a = b ∧ r = a ∧ c = a ∧ d = a) ∨ (r = b ∧ c = b ∧ d = b) ∨
        (r = a ∧ c = a ∧ d = a) ∨ (a = b ∧ c = a ∧ d = r) ∨ (a = b ∧ d = a ∧ c = r) := by
      rcP ba <;> rcP bb <;> (try mcc) <;> (rcT bc <;> first
        | mcc
        | (refine Or.inl ⟨?_, ?_, ?_, ?_⟩ <;> mcc)
        | (refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> mcc)
        | (refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)) <;> mcc)
        | (refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))) <;> mcc)
        | (refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))) <;> mcc))
    right
    have hh := hW1.symm.trans hW
    rcases key with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
        ⟨e1, e2, e3⟩
    · refine Or.inl ⟨e1, e3, ?_⟩
      rw [hM1, L34 hh rfl rfl (e2.trans e3.symm)]
      congr 1
      · mcc
      · congr 1 <;> try mcc
    · refine Or.inr (Or.inr (Or.inr ⟨e2.trans e3.symm, e2.symm, ?_⟩))
      rw [hM1, L34 hh rfl rfl (e1.trans e2.symm)]
      congr 1
      · mcc
      · congr 1 <;> try mcc
    · refine Or.inr (Or.inr (Or.inl ⟨e2.trans e3.symm, e2.symm, ?_⟩))
      rw [hM1, L34 hh rfl rfl (e1.trans e2.symm)]
      congr 1
      · mcc
      · congr 1 <;> try mcc
    · refine Or.inl ⟨e1, e2, ?_⟩
      rw [hM1, L34' hh rfl rfl e3.symm]
      congr 1
      mcc
    · refine Or.inr (Or.inl ⟨e1, e2, ?_⟩)
      rw [hM1, L34 hh rfl rfl e3.symm]
      congr 1
      mcc
  · have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have nt : t ≠ 0 := h0 t (by rw [hW1]; simp)
    have b1 := belowP h0 hW1 hM1 t1 t2 t3 t4 hcd
    have b2 := belowP h0 hW hM2 s1 s2 s3 s4 ((hE r t).mp (pbP hW1 hM1).2)
    have key : (r = c ∧ t = d) ∨ (r = d ∧ t = c) := by
      rcP b1 <;> (try (left; exact ⟨by mcc, by mcc⟩)) <;> (try (right; exact ⟨by mcc, by mcc⟩))
        <;> (rcP b2 <;> first | mcc | (left; exact ⟨by mcc, by mcc⟩) |
          (right; exact ⟨by mcc, by mcc⟩))
    left
    have hh := hW1.symm.trans hW
    rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [hM1, hM2, L44 hh e1 e2]
      congr 2; mcc
    · rw [hM1, hM2, L44' hh e1 e2]
      congr 2; mcc
  · exfalso
    have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have nt : t ≠ 0 := h0 t (by rw [hW1]; simp)
    obtain ⟨j1, j2, j3⟩ := tri_in hW1 hM1
    have b1 := belowP h0 hW hM2 s1 s2 s3 s4 ((hE b r).mp j1)
    have b2 := belowP h0 hW hM2 s1 s2 s3 s4 ((hE b t).mp j2)
    have b3 := belowP h0 hW hM2 s1 s2 s3 s4 ((hE r t).mp j3)
    rcP b1 <;> (try mcc) <;> (rcP b2 <;> (try mcc) <;> (rcP b3 <;> mcc))
  · exfalso
    have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have nt : t ≠ 0 := h0 t (by rw [hW1]; simp)
    obtain ⟨j1, j2, j3⟩ := tri_in hW1 hM1
    have b1 := belowP h0 hW hM2 s1 s2 s3 s4 ((hE a r).mp j1)
    have b2 := belowP h0 hW hM2 s1 s2 s3 s4 ((hE a t).mp j2)
    have b3 := belowP h0 hW hM2 s1 s2 s3 s4 ((hE r t).mp j3)
    rcP b1 <;> (try mcc) <;> (rcP b2 <;> (try mcc) <;> (rcP b3 <;> mcc))

end mb4

end OMA.S_oeis_a369713

-- ===== part MB5 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 5: three-term relations seen by pairs below rank-two values

* `rel3`: for different blocks, `c = p + q` iff the pair `c d` is below `T(p,q,d)`.
* `loop1`, `loop2`: if `c ≠ 2p`, at most one `d` has a rank-two value above `pp`, `pd`, `cd`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb5

variable {α : Type*} [DecidableEq α]

/-- **Relation through a triangle.** -/
theorem rel3 {W M R : Multiset (Multiset α)} {p q d c : Multiset α} (h0 : ∀ x ∈ W, x ≠ 0)
    (hW : W = p ::ₘ q ::ₘ d ::ₘ R) (hM : M = (p + q + d) ::ₘ R) (hc : c ∈ R) (cp : c ≠ p)
    (cq : c ≠ q) (cd : c ≠ d) (dp : d ≠ p) (dq : d ≠ q) : PB W M c d ↔ c = p + q := by
  have np : p ≠ 0 := h0 p (by rw [hW]; simp)
  have nq : q ≠ 0 := h0 q (by rw [hW]; simp)
  have nd : d ≠ 0 := h0 d (by rw [hW]; simp)
  constructor
  · intro h
    have b := belowT h0 hW hM h
    rcT b <;> mcc
  · intro e
    rw [e] at hc ⊢
    exact pbT_ex hW hM hc

/-- One `d`: a rank-two value above `pp`, `pd`, `cd` with `c ≠ p, 2p`. -/
theorem loop1 {W M : Multiset (Multiset α)} {p c d : Multiset α} (h0 : ∀ x ∈ W, x ≠ 0)
    (hpp : PB W M p p) (hpd : PB W M p d) (hcd : PB W M c d) (cp : c ≠ p) (c2 : c ≠ p + p)
    (dp : d ≠ p) (dc : d ≠ c) :
    c + d = p ∨ ∃ r t, p = r + t ∧ d = r ∧ c = p + t ∧ t ≠ 0 := by
  have np : p ≠ 0 := h0 p hpp.mem_left
  have nc : c ≠ 0 := h0 c hcd.mem_left
  have nd : d ≠ 0 := h0 d hpd.mem_right
  rcases dich2 hpp with ⟨r, R1, hW1, hM1⟩ | ⟨r, t, R1, hW1, hM1, s1, s2, s3, s4⟩ |
      ⟨r, t, R1, hW1, hM1, e⟩ | ⟨r, t, R1, hW1, hM1, e⟩
  · exfalso
    have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have b1 := belowT h0 hW1 hM1 hpd
    have b2 := belowT h0 hW1 hM1 hcd
    rcT b1 <;> (try mcc) <;> (rcT b2 <;> mcc)
  · exfalso
    have b1 := belowP h0 hW1 hM1 s1 s2 s3 s4 hpd
    have b2 := belowP h0 hW1 hM1 s1 s2 s3 s4 hcd
    rcP b1 <;> (try mcc) <;> (rcP b2 <;> mcc)
  · have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have nt : t ≠ 0 := h0 t (by rw [hW1]; simp)
    have hW2 : W = p ::ₘ r ::ₘ t ::ₘ (p ::ₘ R1) := hW1
    have b1 := belowT h0 hW2 hM1 hpd
    have b2 := belowT h0 hW2 hM1 hcd
    rcT b1 <;> (try mcc) <;> (rcT b2 <;> first
      | mcc
      | (left; mcc)
      | (right; exact ⟨r, t, e, by mcc, by mcc, nt⟩)
      | (right; exact ⟨t, r, by mcc, by mcc, by mcc, nr⟩))
  · have nr : r ≠ 0 := h0 r (by rw [hW1]; simp)
    have nt : t ≠ 0 := h0 t (by rw [hW1]; simp)
    have b1 := belowT h0 hW1 hM1 hpd
    have b2 := belowT h0 hW1 hM1 hcd
    rcT b1 <;> (try mcc) <;> (rcT b2 <;> first
      | mcc
      | (left; mcc)
      | (right; exact ⟨r, t, e, by mcc, by mcc, nt⟩)
      | (right; exact ⟨t, r, by mcc, by mcc, by mcc, nr⟩))

/-- **At most one bad `d`.** -/
theorem loop2 {W M1 M2 : Multiset (Multiset α)} {p c d1 d2 : Multiset α} (h0 : ∀ x ∈ W, x ≠ 0)
    (h1 : PB W M1 p p) (h2 : PB W M1 p d1) (h3 : PB W M1 c d1)
    (k1 : PB W M2 p p) (k2 : PB W M2 p d2) (k3 : PB W M2 c d2)
    (cp : c ≠ p) (c2 : c ≠ p + p) (d1p : d1 ≠ p) (d1c : d1 ≠ c) (d2p : d2 ≠ p) (d2c : d2 ≠ c)
    (d12 : d1 ≠ d2) : False := by
  have nd1 : d1 ≠ 0 := h0 d1 h2.mem_right
  have nd2 : d2 ≠ 0 := h0 d2 k2.mem_right
  rcases loop1 h0 h1 h2 h3 cp c2 d1p d1c with e1 | ⟨r1, t1, f1, g1, l1, n1⟩ <;>
  rcases loop1 h0 k1 k2 k3 cp c2 d2p d2c with e2 | ⟨r2, t2, f2, g2, l2, n2⟩ <;> mcc

end mb5

end OMA.S_oeis_a369713

-- ===== part MB6 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 6: the data of (A) and the transfer of three-term relations

`TB x y Φ` holds the conclusion of (A): a renaming `π` of the blocks, injective on the blocks,
with `x.blocks.map π = y.blocks`, sending the atom merging `a, b` to the atom merging `π a, π b`.
From it: pairs below rank-two values go along `π` (`push`, `pull`), and with at least four
different blocks, `c = p + q ↔ π c = π p + π q` for entries `p, q, c` (`rel`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb6

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The conclusion of (A). -/
structure TB (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y) where
  π : Multiset α → Multiset β
  map : x.blocks.map π = y.blocks
  inj : ∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v
  hat : ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b)

/-- The value of a triangle is an element. -/
theorem tri_elem (x : MultisetPartition s) {u v w : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) : ∃ Z : Set.Ici x, Z.1.blocks = (u + v + w) ::ₘ R := by
  obtain ⟨e, he, heb⟩ := isAt_exists x hW
  obtain ⟨z, hz, hzb⟩ := isAt_exists e heb
  exact ⟨⟨z, le_trans he.cov.le hz.cov.le⟩, hzb⟩

/-- Some block differs from three given ones. -/
theorem exists_oth {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h : 4 ≤ W.toFinset.card)
    (a b c : γ) : ∃ d ∈ W, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  by_contra hc
  push Not at hc
  have hsub : W.toFinset ⊆ {a, b, c} := by
    intro d hd
    have hd' := Multiset.mem_toFinset.mp hd
    by_cases e1 : d = a
    · simp [e1]
    by_cases e2 : d = b
    · simp [e2]
    simp [hc d hd' e1 e2]
  have := Finset.card_le_card hsub
  have h3 : ({a, b, c} : Finset γ).card ≤ 3 := Finset.card_le_three
  omega

/-- Two blocks differ from two given ones and from each other. -/
theorem exists_tw {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h : 4 ≤ W.toFinset.card)
    (a b : γ) : ∃ d1 ∈ W, ∃ d2 ∈ W, d1 ≠ a ∧ d1 ≠ b ∧ d2 ≠ a ∧ d2 ≠ b ∧ d1 ≠ d2 := by
  obtain ⟨d1, m1, e1, e2, -⟩ := exists_oth h a b a
  obtain ⟨d2, m2, f1, f2, f3⟩ := exists_oth h a b d1
  exact ⟨d1, m1, d2, m2, e1, e2, f1, f2, Ne.symm f3⟩

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

theorem mem {u : Multiset α} (h : u ∈ x.blocks) : C.π u ∈ y.blocks := by
  rw [← C.map]; exact Multiset.mem_map_of_mem _ h

theorem ar {c d : Multiset α} {Z : Set.Ici x} (h : PB x.blocks Z.1.blocks c d) :
    AR x y Φ c d (C.π c) (C.π d) := by
  obtain ⟨e, he, -⟩ := pb_atom x Z.1 h
  exact ⟨⟨e, he.cov.le⟩, he, C.hat _ _ _ he⟩

theorem push {Z : Set.Ici x} {c d : Multiset α} (h : PB x.blocks Z.1.blocks c d) :
    PB y.blocks (Φ Z).1.blocks (C.π c) (C.π d) :=
  push_pb x y Φ h (C.ar h)

theorem pull {Z : Set.Ici x} {u v : Multiset β} (h : PB y.blocks (Φ Z).1.blocks u v) :
    ∃ c d, PB x.blocks Z.1.blocks c d ∧ PEq u v (C.π c) (C.π d) := by
  obtain ⟨c, d, ⟨e, he, he'⟩, hp⟩ := pull_pb x y Φ h
  exact ⟨c, d, hp, he'.pair (C.hat _ _ _ he)⟩

/-- A pair of renamed blocks below the image comes from the pair below the element. -/
theorem pullPB {Z : Set.Ici x} {c d : Multiset α} (hc : c ∈ x.blocks) (hd : d ∈ x.blocks)
    (h : PB y.blocks (Φ Z).1.blocks (C.π c) (C.π d)) : PB x.blocks Z.1.blocks c d := by
  obtain ⟨c', d', hp, e⟩ := C.pull h
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [C.inj c hc c' hp.mem_left e1, C.inj d hd d' hp.mem_right e2]; exact hp
  · rw [C.inj c hc d' hp.mem_right e1, C.inj d hd c' hp.mem_left e2]; exact hp.swap

theorem pullPB' {Z : Set.Ici y} {c d : Multiset α} (hc : c ∈ x.blocks) (hd : d ∈ x.blocks)
    (h : PB y.blocks Z.1.blocks (C.π c) (C.π d)) : PB x.blocks (Φ.symm Z).1.blocks c d := by
  apply C.pullPB hc hd
  rw [OrderIso.apply_symm_apply]; exact h

theorem nz {u : Multiset α} (h : u ∈ x.blocks) : C.π u ≠ 0 := y.blocks_ne_zero _ (C.mem h)

theorem ne {u v : Multiset α} (hu : u ∈ x.blocks) (hv : v ∈ x.blocks) (h : u ≠ v) :
    C.π u ≠ C.π v := fun e => h (C.inj u hu v hv e)

theorem map_cons {u : Multiset α} {R : Multiset (Multiset α)} {R' : Multiset (Multiset β)}
    (h : x.blocks = u ::ₘ R) : (u ::ₘ R).map C.π = y.blocks := by rw [← h, C.map]

/-- **Three-term relations, two different blocks.** -/
theorem rel_ne (h4 : 4 ≤ x.blocks.toFinset.card) {p q c : Multiset α}
    {X : Multiset (Multiset α)} (hW : x.blocks = p ::ₘ q ::ₘ X) (hc : c ∈ X) (hpq : p ≠ q) :
    c = p + q ↔ C.π c = C.π p + C.π q := by
  have mp : p ∈ x.blocks := by rw [hW]; simp
  have mq : q ∈ x.blocks := by rw [hW]; simp
  have mc : c ∈ x.blocks := by rw [hW]; simp [hc]
  have np : p ≠ 0 := x.blocks_ne_zero p mp
  have nq : q ≠ 0 := x.blocks_ne_zero q mq
  have np' := C.nz mp
  have nq' := C.nz mq
  by_cases cp : c = p
  · rw [cp]
    constructor
    · intro e; exfalso; mcc
    · intro e; exfalso; mcc
  by_cases cq : c = q
  · rw [cq]
    constructor
    · intro e; exfalso; mcc
    · intro e; exfalso; mcc
  obtain ⟨d, md, dp, dq, dc⟩ := exists_oth h4 p q c
  have dX : d ∈ X := by
    rw [hW] at md; simpa [dp, dq] using md
  obtain ⟨X1, hX1⟩ := Multiset.exists_cons_of_mem dX
  have cX1 : c ∈ X1 := by
    rw [hX1] at hc; simpa [Ne.symm dc] using hc
  have hW' : x.blocks = p ::ₘ q ::ₘ d ::ₘ X1 := by rw [hW, ← hX1]
  obtain ⟨Z, hZ⟩ := tri_elem x hW'
  obtain ⟨i1, i2, i3⟩ := tri_in hW' hZ
  have hy : y.blocks = C.π p ::ₘ C.π q ::ₘ C.π d ::ₘ X1.map C.π := by
    rw [← C.map, hW']; simp
  have hZ' : (Φ Z).1.blocks = (C.π p + C.π q + C.π d) ::ₘ X1.map C.π :=
    tri_unique y.blocks_ne_zero hy (C.ne mp mq hpq) (C.ne mp md (Ne.symm dp))
      (C.ne mq md (Ne.symm dq)) (C.push i1) (C.push i2) (C.push i3)
  have r1 := rel3 x.blocks_ne_zero hW' hZ cX1 cp cq dc.symm dp dq
  have r2 := rel3 y.blocks_ne_zero hy hZ' (Multiset.mem_map_of_mem _ cX1) (C.ne mc mp cp)
    (C.ne mc mq cq) (C.ne mc md (Ne.symm dc)) (C.ne md mp dp) (C.ne md mq dq)
  rw [← r1, ← r2]
  exact ⟨fun h => C.push h, fun h => C.pullPB mc md h⟩

/-- **Three-term relations, two copies of one block.** -/
theorem rel_eq (h4 : 4 ≤ x.blocks.toFinset.card) {p c : Multiset α}
    {X : Multiset (Multiset α)} (hW : x.blocks = p ::ₘ p ::ₘ X) (hc : c ∈ X) :
    c = p + p ↔ C.π c = C.π p + C.π p := by
  have mp : p ∈ x.blocks := by rw [hW]; simp
  have mc : c ∈ x.blocks := by rw [hW]; simp [hc]
  have np : p ≠ 0 := x.blocks_ne_zero p mp
  have np' := C.nz mp
  by_cases cp : c = p
  · rw [cp]
    constructor
    · intro e; exfalso; mcc
    · intro e; exfalso; mcc
  obtain ⟨d1, m1, d2, m2, d1p, d1c, d2p, d2c, d12⟩ := exists_tw h4 p c
  -- the decomposition `W = p p d c ...` for each `d`
  have dec : ∀ d ∈ x.blocks, d ≠ p → d ≠ c → ∃ X1, x.blocks = p ::ₘ p ::ₘ d ::ₘ X1 ∧ c ∈ X1 := by
    intro d md dp dc
    have dX : d ∈ X := by rw [hW] at md; simpa [dp] using md
    obtain ⟨X1, hX1⟩ := Multiset.exists_cons_of_mem dX
    refine ⟨X1, by rw [hW, ← hX1], ?_⟩
    rw [hX1] at hc; simpa [Ne.symm dc] using hc
  constructor
  · intro e
    by_contra hne
    have side : ∀ d ∈ x.blocks, d ≠ p → d ≠ c → ∃ Z : Set.Ici x,
        PB y.blocks (Φ Z).1.blocks (C.π p) (C.π p) ∧ PB y.blocks (Φ Z).1.blocks (C.π p) (C.π d) ∧
        PB y.blocks (Φ Z).1.blocks (C.π c) (C.π d) := by
      intro d md dp dc
      obtain ⟨X1, hW1, cX1⟩ := dec d md dp dc
      obtain ⟨Z, hZ⟩ := tri_elem x hW1
      obtain ⟨i1, i2, -⟩ := tri_in hW1 hZ
      have i3 : PB x.blocks Z.1.blocks c d := by
        rw [e] at cX1 ⊢; exact pbT_ex hW1 hZ cX1
      exact ⟨Z, C.push i1, C.push i2, C.push i3⟩
    obtain ⟨Z1, a1, a2, a3⟩ := side d1 m1 d1p d1c
    obtain ⟨Z2, b1, b2, b3⟩ := side d2 m2 d2p d2c
    exact loop2 y.blocks_ne_zero a1 a2 a3 b1 b2 b3 (C.ne mc mp cp) hne (C.ne m1 mp d1p)
      (C.ne m1 mc d1c) (C.ne m2 mp d2p) (C.ne m2 mc d2c) (C.ne m1 m2 d12)
  · intro e
    by_contra hne
    have side : ∀ d ∈ x.blocks, d ≠ p → d ≠ c → ∃ Z : Set.Ici y,
        PB x.blocks (Φ.symm Z).1.blocks p p ∧ PB x.blocks (Φ.symm Z).1.blocks p d ∧
        PB x.blocks (Φ.symm Z).1.blocks c d := by
      intro d md dp dc
      obtain ⟨X1, hW1, cX1⟩ := dec d md dp dc
      have hy : y.blocks = C.π p ::ₘ C.π p ::ₘ C.π d ::ₘ X1.map C.π := by
        rw [← C.map, hW1]; simp
      obtain ⟨Z, hZ⟩ := tri_elem y hy
      obtain ⟨i1, i2, -⟩ := tri_in hy hZ
      have cX1' : C.π c ∈ X1.map C.π := Multiset.mem_map_of_mem _ cX1
      have i3 : PB y.blocks Z.1.blocks (C.π c) (C.π d) := by
        rw [e] at cX1' ⊢; exact pbT_ex hy hZ cX1'
      exact ⟨Z, C.pullPB' mp mp i1, C.pullPB' mp md i2, C.pullPB' mc md i3⟩
    obtain ⟨Z1, a1, a2, a3⟩ := side d1 m1 d1p d1c
    obtain ⟨Z2, b1, b2, b3⟩ := side d2 m2 d2p d2c
    exact loop2 x.blocks_ne_zero a1 a2 a3 b1 b2 b3 cp hne d1p d1c d2p d2c d12

/-- **Three-term relations.** -/
theorem rel (h4 : 4 ≤ x.blocks.toFinset.card) {p q c : Multiset α}
    {X : Multiset (Multiset α)} (hW : x.blocks = p ::ₘ q ::ₘ X) (hc : c ∈ X) :
    c = p + q ↔ C.π c = C.π p + C.π q := by
  by_cases hpq : p = q
  · subst hpq; exact C.rel_eq h4 hW hc
  · exact C.rel_ne h4 hW hc hpq

end TB

end mb6

end OMA.S_oeis_a369713

-- ===== part MB7 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 7: the pairs below a rank-two value go along `π`

For a triangle value `T(u,v,w)` and a pure two-pair value `P(ab|cd)` of `x`, the pairs below the
image under `Φ` are exactly the pairs below the renamed value `T(πu,πv,πw)`, `P(πaπb|πcπd)`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb7

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem pb_of_peq {γ : Type*} [DecidableEq γ] {W M : Multiset (Multiset γ)} {a b c d : Multiset γ}
    (h : PB W M a b) (e : PEq c d a b) : PB W M c d := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.swap

theorem peq_map {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (f : Multiset γ → Multiset δ)
    {a b c d : Multiset γ} (e : PEq c d a b) :
    PEq (f c) (f d) (f a) (f b) := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem peq_symm' {γ : Type*} [DecidableEq γ] {a b c d : Multiset γ} (e : PEq c d a b) :
    PEq a b c d := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

theorem map3 {u v w : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) :
    y.blocks = C.π u ::ₘ C.π v ::ₘ C.π w ::ₘ R.map C.π := by
  rw [← C.map, hW]; simp

theorem map4 {a b c d : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) :
    y.blocks = C.π a ::ₘ C.π b ::ₘ C.π c ::ₘ C.π d ::ₘ R.map C.π := by
  rw [← C.map, hW]; simp

/-- The sum of two entries is an entry of the rest iff it is so after renaming. -/
theorem memK (h4 : 4 ≤ x.blocks.toFinset.card) {u v w : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) :
    u + v ∈ R ↔ C.π u + C.π v ∈ R.map C.π := by
  constructor
  · intro h
    have e := (C.rel h4 hW (Multiset.mem_cons_of_mem h)).mp rfl
    rw [← e]; exact Multiset.mem_map_of_mem _ h
  · intro h
    obtain ⟨g, hg, e⟩ := Multiset.mem_map.mp h
    have := (C.rel h4 hW (Multiset.mem_cons_of_mem hg)).mpr e
    rw [← this]; exact hg

/-- A pendant pair of a triangle goes to the renamed pendant pair. -/
theorem pend_push (h4 : 4 ≤ x.blocks.toFinset.card) {u v w : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (u + v + w) ::ₘ R) (hm : u + v ∈ R) :
    PB y.blocks (Φ Z).1.blocks (C.π u + C.π v) (C.π w) := by
  have e := (C.rel h4 hW (Multiset.mem_cons_of_mem hm)).mp rfl
  rw [← e]
  exact C.push (pbT_ex hW hZ hm)

theorem tri_perm2 {u v w : Multiset α} {R : Multiset (Multiset α)} {W M : Multiset (Multiset α)}
    (hW : W = u ::ₘ v ::ₘ w ::ₘ R) (hM : M = (u + v + w) ::ₘ R) :
    W = u ::ₘ w ::ₘ v ::ₘ R ∧ M = (u + w + v) ::ₘ R := by
  refine ⟨by rw [hW, Multiset.cons_swap v w], by rw [hM, add_right_comm]⟩

theorem tri_perm3 {u v w : Multiset α} {R : Multiset (Multiset α)} {W M : Multiset (Multiset α)}
    (hW : W = u ::ₘ v ::ₘ w ::ₘ R) (hM : M = (u + v + w) ::ₘ R) :
    W = v ::ₘ w ::ₘ u ::ₘ R ∧ M = (v + w + u) ::ₘ R := by
  refine ⟨by rw [hW, Multiset.cons_swap u v, Multiset.cons_swap u w], ?_⟩
  rw [hM]; congr 1; abel

/-- **Pairs below a triangle go along `π`.** -/
theorem atT (h4 : 4 ≤ x.blocks.toFinset.card) {u v w : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) {Z : Set.Ici x} (hZ : Z.1.blocks = (u + v + w) ::ₘ R) :
    AtEq y.blocks (Φ Z).1.blocks ((C.π u + C.π v + C.π w) ::ₘ R.map C.π) := by
  have hy := C.map3 hW
  have hZ' : (C.π u + C.π v + C.π w) ::ₘ R.map C.π = (C.π u + C.π v + C.π w) ::ₘ R.map C.π := rfl
  obtain ⟨hW2, hZ2⟩ := tri_perm2 hW hZ
  obtain ⟨hW3, hZ3⟩ := tri_perm3 hW hZ
  obtain ⟨hy2, hZ2'⟩ := tri_perm2 hy hZ'
  obtain ⟨hy3, hZ3'⟩ := tri_perm3 hy hZ'
  obtain ⟨j1, j2, j3⟩ := tri_in hy hZ'
  obtain ⟨i1, i2, i3⟩ := tri_in hW hZ
  intro p q
  constructor
  · intro h
    obtain ⟨c, d, hp, hpe⟩ := C.pull h
    have b := belowT x.blocks_ne_zero hW hZ hp
    apply pb_of_peq _ hpe
    rcases b with e | e | e | ⟨e, hm⟩ | ⟨e, hm⟩ | ⟨e, hm⟩
    · exact pb_of_peq j1 (peq_map C.π e)
    · exact pb_of_peq j2 (peq_map C.π e)
    · exact pb_of_peq j3 (peq_map C.π e)
    · have k := (C.rel h4 hW (Multiset.mem_cons_of_mem hm)).mp rfl
      have := pbT_ex hy hZ' ((C.memK h4 hW).mp hm)
      have e' := peq_map C.π e
      rw [k] at e'
      exact pb_of_peq this e'
    · have k := (C.rel h4 hW2 (Multiset.mem_cons_of_mem hm)).mp rfl
      have := pbT_ex hy2 hZ2' ((C.memK h4 hW2).mp hm)
      have e' := peq_map C.π e
      rw [k] at e'
      exact pb_of_peq this e'
    · have k := (C.rel h4 hW3 (Multiset.mem_cons_of_mem hm)).mp rfl
      have := pbT_ex hy3 hZ3' ((C.memK h4 hW3).mp hm)
      have e' := peq_map C.π e
      rw [k] at e'
      exact pb_of_peq this e'
  · intro h
    have b := belowT y.blocks_ne_zero hy hZ' h
    rcases b with e | e | e | ⟨e, hm⟩ | ⟨e, hm⟩ | ⟨e, hm⟩
    · exact pb_of_peq (C.push i1) e
    · exact pb_of_peq (C.push i2) e
    · exact pb_of_peq (C.push i3) e
    · exact pb_of_peq (C.pend_push h4 hW hZ ((C.memK h4 hW).mpr hm)) e
    · exact pb_of_peq (C.pend_push h4 hW2 hZ2 ((C.memK h4 hW2).mpr hm)) e
    · exact pb_of_peq (C.pend_push h4 hW3 hZ3 ((C.memK h4 hW3).mpr hm)) e

/-- Purity goes along `π`. -/
theorem pure_map (h4 : 4 ≤ x.blocks.toFinset.card) {a b c d : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) (s1 : c ≠ a + b)
    (s2 : d ≠ a + b) (s3 : a ≠ c + d) (s4 : b ≠ c + d) :
    C.π c ≠ C.π a + C.π b ∧ C.π d ≠ C.π a + C.π b ∧ C.π a ≠ C.π c + C.π d ∧
      C.π b ≠ C.π c + C.π d := by
  have w1 : x.blocks = a ::ₘ b ::ₘ (c ::ₘ d ::ₘ R) := hW
  have w2 : x.blocks = c ::ₘ d ::ₘ (a ::ₘ b ::ₘ R) := by
    rw [hW]; simp only [← Multiset.singleton_add]; abel
  refine ⟨fun e => s1 ((C.rel h4 w1 (by simp)).mpr e), fun e => s2 ((C.rel h4 w1 (by simp)).mpr e),
    fun e => s3 ((C.rel h4 w2 (by simp)).mpr e), fun e => s4 ((C.rel h4 w2 (by simp)).mpr e)⟩

/-- **Pairs below a pure two-pair value go along `π`.** -/
theorem atP (h4 : 4 ≤ x.blocks.toFinset.card) {a b c d : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) (s1 : c ≠ a + b)
    (s2 : d ≠ a + b) (s3 : a ≠ c + d) (s4 : b ≠ c + d) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (a + b) ::ₘ (c + d) ::ₘ R) :
    AtEq y.blocks (Φ Z).1.blocks ((C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π) := by
  have hy := C.map4 hW
  obtain ⟨r1, r2, r3, r4⟩ := C.pure_map h4 hW s1 s2 s3 s4
  have hZ' : (C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π =
      (C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π := rfl
  obtain ⟨j1, j2⟩ := pbP hy hZ'
  obtain ⟨i1, i2⟩ := pbP hW hZ
  intro p q
  constructor
  · intro h
    obtain ⟨c0, d0, hp, hpe⟩ := C.pull h
    apply pb_of_peq _ hpe
    rcases belowP x.blocks_ne_zero hW hZ s1 s2 s3 s4 hp with e | e
    · exact pb_of_peq j1 (peq_map C.π e)
    · exact pb_of_peq j2 (peq_map C.π e)
  · intro h
    rcases belowP y.blocks_ne_zero hy hZ' r1 r2 r3 r4 h with e | e
    · exact pb_of_peq (C.push i1) e
    · exact pb_of_peq (C.push i2) e

end TB

end mb7

end OMA.S_oeis_a369713

-- ===== part MB8 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 8: rank two, `(B2)`

`HA α β` is the statement (A): for every isomorphism of upper intervals with at least four
different blocks below, the data `TB` exist. With it, a rank-two value of `x` goes to the
renamed value (`b2T`, `b2P`), when `x` has at least four different blocks.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb8

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The statement (A), taken as a hypothesis. -/
def HA (α β : Type*) [DecidableEq α] [DecidableEq β] : Prop :=
  ∀ (s' : Multiset α) (t' : Multiset β) (x' : MultisetPartition s') (y' : MultisetPartition t')
    (Φ' : Set.Ici x' ≃o Set.Ici y'), 4 ≤ x'.blocks.toFinset.card → Nonempty (TB x' y' Φ')

/-- One merge loses at most two different blocks. -/
theorem card_atom {x e : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b) :
    x.blocks.toFinset.card ≤ e.blocks.toFinset.card + 2 := by
  obtain ⟨X, h1, h2⟩ := h
  have s1 : x.blocks.toFinset ⊆ insert a (insert b e.blocks.toFinset) := by
    intro g hg
    rw [Multiset.mem_toFinset, h1] at hg
    simp only [Finset.mem_insert, Multiset.mem_toFinset, h2, Multiset.mem_cons]
    simp only [Multiset.mem_cons] at hg
    tauto
  have := Finset.card_le_card s1
  have k1 := Finset.card_insert_le a (insert b e.blocks.toFinset)
  have k2 := Finset.card_insert_le b e.blocks.toFinset
  omega

/-- One merge of `a, b` with another copy of `a` left loses at most one different block. -/
theorem card_atom1 {x e : MultisetPartition s} {a b : Multiset α} {X : Multiset (Multiset α)}
    (h1 : x.blocks = a ::ₘ b ::ₘ X) (h2 : e.blocks = (a + b) ::ₘ X) (ha : a ∈ X) :
    x.blocks.toFinset.card ≤ e.blocks.toFinset.card + 1 := by
  have s1 : x.blocks.toFinset ⊆ insert b e.blocks.toFinset := by
    intro g hg
    rw [Multiset.mem_toFinset, h1] at hg
    simp only [Finset.mem_insert, Multiset.mem_toFinset, h2, Multiset.mem_cons]
    simp only [Multiset.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · exact Or.inr (Or.inr ha)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hg)
  have := Finset.card_le_card s1
  have k2 := Finset.card_insert_le b e.blocks.toFinset
  omega

theorem isAt_blocks {y f : MultisetPartition t} {k l : Multiset β} {Y0 : Multiset (Multiset β)}
    (h : IsAt y f k l) (hy : y.blocks = k ::ₘ l ::ₘ Y0) : f.blocks = (k + l) ::ₘ Y0 := by
  obtain ⟨X, h1, h2⟩ := h
  rw [h2, (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (h1.symm.trans hy))]

/-- Step 6, a loop above `β0` going to a non-loop. -/
theorem ex_loop (hA : HA α β) {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Ici x ≃o Set.Ici y) (β0 Z : Set.Ici x) (h6 : 4 ≤ β0.1.blocks.toFinset.card)
    {g : Multiset α} {k l : Multiset β} (h1 : IsAt β0.1 Z.1 g g)
    (h2 : IsAt (Φ β0).1 (Φ Z).1 k l) (hkl : k ≠ l) : False := by
  obtain ⟨C'⟩ := hA _ _ β0.1 (Φ β0).1 (restr Φ β0) h6
  have h3 := C'.hat ⟨Z.1, h1.cov.le⟩ g g h1
  rw [restr_apply] at h3
  rcases h3.pair h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hkl (e1.symm.trans e2)
  · exact hkl (e2.symm.trans e1)

/-- Step 6, a non-loop above `β0` going to a loop. -/
theorem ex_non (hA : HA α β) {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Ici x ≃o Set.Ici y) (β0 Z : Set.Ici x) (h6 : 4 ≤ β0.1.blocks.toFinset.card)
    {g h : Multiset α} {k : Multiset β} (h1 : IsAt β0.1 Z.1 g h) (hgh : g ≠ h)
    (h2 : IsAt (Φ β0).1 (Φ Z).1 k k) : False := by
  obtain ⟨C'⟩ := hA _ _ β0.1 (Φ β0).1 (restr Φ β0) h6
  have h3 := C'.hat ⟨Z.1, h1.cov.le⟩ g h h1
  rw [restr_apply] at h3
  have mg : g ∈ β0.1.blocks := by obtain ⟨X, h4, -⟩ := h1; rw [h4]; simp
  have mh : h ∈ β0.1.blocks := by obtain ⟨X, h4, -⟩ := h1; rw [h4]; simp
  rcases h3.pair h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hgh (C'.inj g mg h mh (e1.trans e2.symm))
  · exact hgh (C'.inj g mg h mh (e1.trans e2.symm))

/-- An atom of `x` as an element of the interval, with its blocks. -/
theorem atom_elem (x : MultisetPartition s) {a b : Multiset α} {X : Multiset (Multiset α)}
    (h : x.blocks = a ::ₘ b ::ₘ X) :
    ∃ β0 : Set.Ici x, IsAt x β0.1 a b ∧ β0.1.blocks = (a + b) ::ₘ X := by
  obtain ⟨e, he, heb⟩ := isAt_exists x h
  exact ⟨⟨e, he.cov.le⟩, he, heb⟩

/-- A merge of `a, b` with another copy of `a` left and `a + b` not a block loses no block. -/
theorem card_atom0 {x e : MultisetPartition s} {a b : Multiset α} {X : Multiset (Multiset α)}
    (h1 : x.blocks = a ::ₘ b ::ₘ X) (h2 : e.blocks = (a + b) ::ₘ X) (ha : a ∈ X)
    (hn : a + b ∉ x.blocks) : x.blocks.toFinset.card ≤ e.blocks.toFinset.card := by
  have s1 : x.blocks.toFinset ⊆ insert b (e.blocks.toFinset.erase (a + b)) := by
    intro g hg
    rw [Multiset.mem_toFinset] at hg
    have hg' := hg
    rw [h1] at hg
    simp only [Finset.mem_insert, Finset.mem_erase, Multiset.mem_toFinset, h2, Multiset.mem_cons]
    simp only [Multiset.mem_cons] at hg
    have gne : g ≠ a + b := fun e => hn (e ▸ hg')
    rcases hg with rfl | rfl | hg
    · exact Or.inr ⟨gne, Or.inr ha⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨gne, Or.inr hg⟩
  have := Finset.card_le_card s1
  have k2 := Finset.card_insert_le b (e.blocks.toFinset.erase (a + b))
  have k3 := Finset.card_erase_of_mem (show a + b ∈ e.blocks.toFinset by
    rw [Multiset.mem_toFinset, h2]; simp)
  have k4 : 0 < e.blocks.toFinset.card :=
    Finset.card_pos.mpr ⟨a + b, by rw [Multiset.mem_toFinset, h2]; simp⟩
  omega

/-- A merge of two copies of `a` with a third copy left loses no block. -/
theorem card_atom_same {x e : MultisetPartition s} {a : Multiset α} {X : Multiset (Multiset α)}
    (h1 : x.blocks = a ::ₘ a ::ₘ X) (h2 : e.blocks = (a + a) ::ₘ X) (ha : a ∈ X) :
    x.blocks.toFinset.card ≤ e.blocks.toFinset.card := by
  have s1 : x.blocks.toFinset ⊆ e.blocks.toFinset := by
    intro g hg
    rw [Multiset.mem_toFinset, h1] at hg
    simp only [Multiset.mem_toFinset, h2, Multiset.mem_cons]
    simp only [Multiset.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · exact Or.inr ha
    · exact Or.inr ha
    · exact Or.inr hg
  exact Finset.card_le_card s1

end mb8

end OMA.S_oeis_a369713

-- ===== part MB9 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 9: rank two, `(B2)` for values

With (A) and at least four different blocks: `Φ` sends `T(u,v,w)` to `T(πu,πv,πw)` and a pure
`P(ab|cd)` to `P(πaπb|πcπd)`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

macro "mperm" : tactic => `(tactic| first | done | (simp only [← Multiset.singleton_add]; abel))

section mb9

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

theorem ne_add {u w : Multiset α} (hw : w ≠ 0) : u ≠ u + w := by
  intro h; apply hw; mcc

/-- In the exception of two pairs, the sum `b + d` is not a block. -/
theorem noPendP (h4 : 4 ≤ x.blocks.toFinset.card) {b d : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = b ::ₘ b ::ₘ b ::ₘ d ::ₘ R) (hd : d ≠ b + b) {M P2 : Multiset (Multiset β)}
    (hE : AtEq y.blocks M P2)
    (hP2 : P2 = (C.π b + C.π b) ::ₘ (C.π b + C.π d) ::ₘ R.map C.π)
    (hM : M = (C.π b + C.π b + C.π d) ::ₘ C.π b ::ₘ R.map C.π) : b + d ∉ x.blocks := by
  intro hm
  have mb : b ∈ x.blocks := by rw [hW]; simp
  have md : d ∈ x.blocks := by rw [hW]; simp
  have nb := x.blocks_ne_zero b mb
  have nd := x.blocks_ne_zero d md
  have nb' := C.nz mb
  have nd' := C.nz md
  have hbd : b + d ∈ R := by
    rw [hW] at hm
    simp only [Multiset.mem_cons] at hm
    rcases hm with h | h | h | h | h
    · exact absurd (by mcc) nd
    · exact absurd (by mcc) nd
    · exact absurd (by mcc) nd
    · exact absurd (by mcc) nb
    · exact h
  have w1 : x.blocks = b ::ₘ d ::ₘ (b ::ₘ b ::ₘ R) := by rw [hW]; mperm
  have k := (C.rel h4 w1 (by simp [hbd])).mp rfl
  have hy := C.map4 hW
  have mR : C.π b + C.π d ∈ C.π b ::ₘ R.map C.π := by
    rw [← k]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hbd)
  have pb : PB y.blocks M (C.π b + C.π d) (C.π b) :=
    pbT_ex (R := C.π b ::ₘ R.map C.π) (by rw [hy]; mperm) (by rw [hM, add_right_comm]) mR
  have pb2 := (hE _ _).mp pb
  rw [hP2] at pb2
  have w2 : x.blocks = b ::ₘ b ::ₘ (b ::ₘ d ::ₘ R) := hW
  have s2 : C.π d ≠ C.π b + C.π b := fun e => hd ((C.rel h4 w2 (by simp)).mpr e)
  have := belowP y.blocks_ne_zero hy rfl (ne_add nb') s2 (ne_add nd') (ne_add nd') pb2
  rcP this
  all_goals first | exact nd' (by mcc) | exact nb' (by mcc)

/-- In the exception of a triangle `u u w`, the sum `u + w` is not a block. -/
theorem noPendT (h4 : 4 ≤ x.blocks.toFinset.card) {u w : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ u ::ₘ w ::ₘ R) (hwu : w ≠ u) {M : Multiset (Multiset β)}
    {X : Multiset (Multiset β)}
    (hE : AtEq y.blocks M ((C.π u + C.π u + C.π w) ::ₘ R.map C.π))
    (hR : R.map C.π = C.π u ::ₘ X) (hM : M = (C.π u + C.π u) ::ₘ (C.π u + C.π w) ::ₘ X) :
    u + w ∉ x.blocks := by
  intro hm
  have mu : u ∈ x.blocks := by rw [hW]; simp
  have mw : w ∈ x.blocks := by rw [hW]; simp
  have nu := x.blocks_ne_zero u mu
  have nw := x.blocks_ne_zero w mw
  have nu' := C.nz mu
  have nw' := C.nz mw
  have huw : u + w ∈ R := by
    rw [hW] at hm
    simp only [Multiset.mem_cons] at hm
    rcases hm with h | h | h | h
    · exact absurd (by mcc) nw
    · exact absurd (by mcc) nw
    · exact absurd (by mcc) nu
    · exact h
  have w1 : x.blocks = u ::ₘ w ::ₘ (u ::ₘ R) := by rw [hW]; mperm
  have k := (C.rel h4 w1 (by simp [huw])).mp rfl
  have hy := C.map3 hW
  have mR : C.π u + C.π w ∈ R.map C.π := by
    rw [← k]; exact Multiset.mem_map_of_mem _ huw
  have pb : PB y.blocks ((C.π u + C.π u + C.π w) ::ₘ R.map C.π) (C.π u + C.π w) (C.π u) :=
    pbT_ex (R := R.map C.π) (by rw [hy]; mperm) (by rw [add_right_comm]) mR
  have pb2 := (hE _ _).mpr pb
  rw [hM] at pb2
  rw [hR] at hy
  have w2 : x.blocks = u ::ₘ u ::ₘ (w ::ₘ R) := hW
  by_cases hw2 : w = u + u
  · have e := (C.rel h4 w2 (by simp)).mp hw2
    have hy' : y.blocks = C.π u ::ₘ C.π u ::ₘ C.π u ::ₘ (C.π u + C.π u) ::ₘ X := by
      rw [hy, e]; mperm
    have hM' : (C.π u + C.π u) ::ₘ (C.π u + C.π w) ::ₘ X =
        (C.π u + C.π u + C.π u) ::ₘ ((C.π u + C.π u) ::ₘ X) := by
      rw [e, Multiset.cons_swap, ← add_assoc]
    rw [hM'] at pb2
    have := belowT y.blocks_ne_zero hy' rfl pb2
    rcT this
    all_goals first | exact nu' (by mcc) | exact nw' (by mcc)
  · have s2 : C.π w ≠ C.π u + C.π u := fun e => hw2 ((C.rel h4 w2 (by simp)).mpr e)
    have hy' : y.blocks = C.π u ::ₘ C.π u ::ₘ C.π u ::ₘ C.π w ::ₘ X := by rw [hy]; mperm
    have := belowP y.blocks_ne_zero hy' rfl (ne_add nu') s2 (ne_add nw') (ne_add nw') pb2
    rcP this
    all_goals first | exact nw' (by mcc) | exact nu' (by mcc)

theorem b2T' (hA : HA α β) (h6 : 4 ≤ x.blocks.toFinset.card) {u w : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = u ::ₘ u ::ₘ w ::ₘ R) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (u + u + w) ::ₘ R) :
    (Φ Z).1.blocks = (C.π u + C.π u + C.π w) ::ₘ R.map C.π := by
  have h4 : 4 ≤ x.blocks.toFinset.card := by omega
  have hy := C.map3 hW
  have hE := C.atT h4 hW hZ
  have mu : u ∈ x.blocks := by rw [hW]; simp
  have mw : w ∈ x.blocks := by rw [hW]; simp
  have nu : u ≠ 0 := x.blocks_ne_zero u mu
  have nw : w ≠ 0 := x.blocks_ne_zero w mw
  rcases same_tri y.blocks_ne_zero hy rfl hE with h | ⟨X, hR, hM⟩ | ⟨hq, X, hR, hM⟩
  · exact h
  · exfalso
    have hnp : w ≠ u → u + w ∉ x.blocks := fun wu => C.noPendT h4 hW wu hE hR hM
    have hm : C.π u ∈ R.map C.π := by rw [hR]; simp
    obtain ⟨g, hg, eg⟩ := Multiset.mem_map.mp hm
    have gu : g = u := C.inj g (by rw [hW]; simp [hg]) u mu eg
    rw [gu] at hg
    obtain ⟨R0, hR0⟩ := Multiset.exists_cons_of_mem hg
    have hX : X = R0.map C.π := by
      rw [hR0, Multiset.map_cons] at hR
      exact ((Multiset.cons_inj_right _).mp hR).symm
    have hx2 : x.blocks = u ::ₘ w ::ₘ (u ::ₘ u ::ₘ R0) := by rw [hW, hR0]; mperm
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 u (u + w) :=
      ⟨u ::ₘ R0, by rw [hβb]; mperm, by rw [hZ, hR0, add_assoc]⟩
    have hy2 : y.blocks = C.π u ::ₘ C.π w ::ₘ (C.π u ::ₘ C.π u ::ₘ R0.map C.π) := by
      rw [← C.map, hx2]; simp
    have hΦβ := isAt_blocks (C.hat β0 u w hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π u) (C.π u) :=
      ⟨(C.π u + C.π w) ::ₘ R0.map C.π, by rw [hΦβ]; mperm, by rw [hM, hX]⟩
    have h6' : 4 ≤ β0.1.blocks.toFinset.card := by
      by_cases wu : w = u
      · rw [wu] at hx2 hβb
        have := card_atom_same hx2 hβb (by simp); omega
      · have := card_atom0 hx2 hβb (by simp) (hnp wu); omega
    exact ex_non hA Φ β0 Z h6' h1 (ne_add nw) h2
  · exfalso
    have wu : w = u := C.inj w mw u mu hq
    have hm : C.π u + C.π u ∈ R.map C.π := by rw [hR]; simp
    obtain ⟨g, hg, eg⟩ := Multiset.mem_map.mp hm
    have hW' : x.blocks = u ::ₘ u ::ₘ (w ::ₘ R) := hW
    have gu : g = u + u := (C.rel h4 hW' (Multiset.mem_cons_of_mem hg)).mpr eg
    rw [gu] at hg eg
    obtain ⟨R0, hR0⟩ := Multiset.exists_cons_of_mem hg
    have hX : X = R0.map C.π := by
      rw [hR0, Multiset.map_cons, eg] at hR
      exact ((Multiset.cons_inj_right _).mp hR).symm
    have hx2 : x.blocks = u ::ₘ u ::ₘ (u ::ₘ (u + u) ::ₘ R0) := by rw [hW, hR0, wu]
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 (u + u) u :=
      ⟨(u + u) ::ₘ R0, by rw [hβb], by rw [hZ, hR0, wu]⟩
    have hy2 : y.blocks = C.π u ::ₘ C.π u ::ₘ (C.π u ::ₘ (C.π u + C.π u) ::ₘ R0.map C.π) := by
      rw [← C.map, hx2]; simp [eg]
    have hΦβ := isAt_blocks (C.hat β0 u u hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π u + C.π u) (C.π u + C.π u) :=
      ⟨C.π u ::ₘ R0.map C.π, by rw [hΦβ]; mperm, by rw [hM, hX]⟩
    have h6' : 4 ≤ β0.1.blocks.toFinset.card := by
      have := card_atom_same hx2 hβb (by simp); omega
    exact ex_non hA Φ β0 Z h6' h1 (Ne.symm (ne_add nu)) h2

/-- **(B2), triangle.** -/
theorem b2T (hA : HA α β) (h6 : 4 ≤ x.blocks.toFinset.card) {u v w : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (u + v + w) ::ₘ R) :
    (Φ Z).1.blocks = (C.π u + C.π v + C.π w) ::ₘ R.map C.π := by
  have mu : u ∈ x.blocks := by rw [hW]; simp
  have mv : v ∈ x.blocks := by rw [hW]; simp
  have mw : w ∈ x.blocks := by rw [hW]; simp
  by_cases e1 : u = v
  · subst e1; exact C.b2T' hA h6 hW hZ
  by_cases e2 : u = w
  · subst e2
    have hW' : x.blocks = u ::ₘ u ::ₘ v ::ₘ R := by rw [hW, Multiset.cons_swap v u]
    have hZ' : Z.1.blocks = (u + u + v) ::ₘ R := by rw [hZ, add_right_comm]
    rw [C.b2T' hA h6 hW' hZ', add_right_comm]
  by_cases e3 : v = w
  · subst e3
    have hW' : x.blocks = v ::ₘ v ::ₘ u ::ₘ R := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (v + v + u) ::ₘ R := by rw [hZ]; congr 1; abel
    rw [C.b2T' hA h6 hW' hZ']; congr 1; abel
  have hy := C.map3 hW
  obtain ⟨i1, i2, i3⟩ := tri_in hW hZ
  exact tri_unique y.blocks_ne_zero hy (C.ne mu mv e1) (C.ne mu mw e2) (C.ne mv mw e3)
    (C.push i1) (C.push i2) (C.push i3)

/-- **(B2), pure two pairs.** -/
theorem b2P (hA : HA α β) (h6 : 4 ≤ x.blocks.toFinset.card) {a b c d : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) (s1 : c ≠ a + b)
    (s2 : d ≠ a + b) (s3 : a ≠ c + d) (s4 : b ≠ c + d) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (a + b) ::ₘ (c + d) ::ₘ R) :
    (Φ Z).1.blocks = (C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π := by
  have h4 : 4 ≤ x.blocks.toFinset.card := by omega
  have hy := C.map4 hW
  obtain ⟨r1, r2, r3, r4⟩ := C.pure_map h4 hW s1 s2 s3 s4
  have hE := C.atP h4 hW s1 s2 s3 s4 hZ
  have ma : a ∈ x.blocks := by rw [hW]; simp
  have mb : b ∈ x.blocks := by rw [hW]; simp
  have mc : c ∈ x.blocks := by rw [hW]; simp
  have md : d ∈ x.blocks := by rw [hW]; simp
  have nb' := C.nz mb
  have nc' := C.nz mc
  have nd' := C.nz md
  have na' := C.nz ma
  rcases same_pair y.blocks_ne_zero hy rfl r1 r2 r3 r4 hE with h | ⟨f1, f2, hM⟩ |
      ⟨f1, f2, hM⟩ | ⟨f1, f2, hM⟩ | ⟨f1, f2, hM⟩
  · exact h
  · exfalso
    have e1 : b = a := C.inj b mb a ma f1.symm
    have e2 : b = c := C.inj b mb c mc (f1.symm.trans f2.symm)
    subst e1 e2
    have hx2 : x.blocks = b ::ₘ d ::ₘ (b ::ₘ b ::ₘ R) := by rw [hW]; mperm
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 b b := ⟨(b + d) ::ₘ R, by rw [hβb]; mperm, by rw [hZ]⟩
    have hy2 : y.blocks = C.π b ::ₘ C.π d ::ₘ (C.π b ::ₘ C.π b ::ₘ R.map C.π) := by
      rw [← C.map, hx2]; simp
    have hΦβ := isAt_blocks (C.hat β0 b d hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π b) (C.π b + C.π d) :=
      ⟨C.π b ::ₘ R.map C.π, by rw [hΦβ]; mperm, by rw [hM, add_assoc]⟩
    have h6' : 4 ≤ β0.1.blocks.toFinset.card := by
      have := card_atom0 hx2 hβb (by simp) (C.noPendP h4 (by rw [hW]) s2 hE rfl hM); omega
    exact ex_loop hA Φ β0 Z h6' h1 h2 (ne_add nd')
  · exfalso
    have e1 : b = a := C.inj b mb a ma f1.symm
    have e2 : b = d := C.inj b mb d md (f1.symm.trans f2.symm)
    subst e1 e2
    have hx2 : x.blocks = b ::ₘ c ::ₘ (b ::ₘ b ::ₘ R) := by rw [hW]; mperm
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 b b := ⟨(b + c) ::ₘ R, by rw [hβb]; mperm, by rw [hZ, add_comm c b]⟩
    have hy2 : y.blocks = C.π b ::ₘ C.π c ::ₘ (C.π b ::ₘ C.π b ::ₘ R.map C.π) := by
      rw [← C.map, hx2]; simp
    have hΦβ := isAt_blocks (C.hat β0 b c hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π b) (C.π b + C.π c) :=
      ⟨C.π b ::ₘ R.map C.π, by rw [hΦβ]; mperm, by rw [hM, add_assoc]⟩
    have h6' : 4 ≤ β0.1.blocks.toFinset.card := by
      have := card_atom0 hx2 hβb (by simp) (C.noPendP h4 (by rw [hW]; mperm) s1 hE (by rw [add_comm (C.π c) (C.π b)]) hM); omega
    exact ex_loop hA Φ β0 Z h6' h1 h2 (ne_add nc')
  · exfalso
    have e1 : d = c := C.inj d md c mc f1.symm
    have e2 : d = a := C.inj d md a ma (f1.symm.trans f2.symm)
    subst e1 e2
    have hx2 : x.blocks = d ::ₘ b ::ₘ (d ::ₘ d ::ₘ R) := by rw [hW]; mperm
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 d d := ⟨(d + b) ::ₘ R, by rw [hβb]; mperm, by rw [hZ]; mperm⟩
    have hy2 : y.blocks = C.π d ::ₘ C.π b ::ₘ (C.π d ::ₘ C.π d ::ₘ R.map C.π) := by
      rw [← C.map, hx2]; simp
    have hΦβ := isAt_blocks (C.hat β0 d b hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π d) (C.π d + C.π b) :=
      ⟨C.π d ::ₘ R.map C.π, by rw [hΦβ]; mperm, by rw [hM, add_assoc]⟩
    have h6' : 4 ≤ β0.1.blocks.toFinset.card := by
      have := card_atom0 hx2 hβb (by simp) (C.noPendP h4 (by rw [hW]; mperm) s4 hE (by rw [Multiset.cons_swap]) hM); omega
    exact ex_loop hA Φ β0 Z h6' h1 h2 (ne_add nb')
  · exfalso
    have e1 : d = c := C.inj d md c mc f1.symm
    have e2 : d = b := C.inj d md b mb (f1.symm.trans f2.symm)
    subst e1 e2
    have hx2 : x.blocks = d ::ₘ a ::ₘ (d ::ₘ d ::ₘ R) := by rw [hW]; mperm
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 d d :=
      ⟨(d + a) ::ₘ R, by rw [hβb]; mperm, by rw [hZ, add_comm a d]; mperm⟩
    have hy2 : y.blocks = C.π d ::ₘ C.π a ::ₘ (C.π d ::ₘ C.π d ::ₘ R.map C.π) := by
      rw [← C.map, hx2]; simp
    have hΦβ := isAt_blocks (C.hat β0 d a hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π d) (C.π d + C.π a) :=
      ⟨C.π d ::ₘ R.map C.π, by rw [hΦβ]; mperm, by rw [hM, add_assoc]⟩
    have h6' : 4 ≤ β0.1.blocks.toFinset.card := by
      have := card_atom0 hx2 hβb (by simp) (C.noPendP h4 (by rw [hW]; mperm) s3 hE (by rw [Multiset.cons_swap, add_comm (C.π a) (C.π d)]) hM); omega
    exact ex_loop hA Φ β0 Z h6' h1 h2 (ne_add na')

end TB

end mb9

end OMA.S_oeis_a369713

-- ===== part MB10 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 10: partitions of rank at most two

The shape of a partition `A` of the blocks with `card W - card A ≤ 2`, and the transfer
`Φ (upMap x A) = upMap y (ren π A)` for these `A` (`good_le2`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb10

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

omit [DecidableEq α] in
theorem sum_card_eq (S : Multiset (Multiset (Multiset α))) (h : ∀ G ∈ S, G ≠ 0) :
    (S.map Multiset.card).sum = S.card + (S.map (fun G => G.card - 1)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have ha := Multiset.card_pos.mpr (h a (Multiset.mem_cons_self _ _))
    have := ih (fun G hG => h G (Multiset.mem_cons_of_mem hG))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

omit [DecidableEq α] in
theorem all_single (S : Multiset (Multiset (Multiset α))) (h : ∀ G ∈ S, G ≠ 0)
    (h0 : (S.map (fun G => G.card - 1)).sum = 0) : S = S.sum.map (fun r => {r}) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons] at h0
    have ha := Multiset.card_pos.mpr (h a (Multiset.mem_cons_self _ _))
    have h1 : a.card = 1 := by omega
    obtain ⟨r, rfl⟩ := Multiset.card_eq_one.mp h1
    rw [ih (fun G hG => h G (Multiset.mem_cons_of_mem hG)) (by omega)]
    simp [Multiset.sum_cons]

omit [DecidableEq α] in
theorem exists_big (S : Multiset (Multiset (Multiset α)))
    (h : 0 < (S.map (fun G => G.card - 1)).sum) : ∃ G ∈ S, 2 ≤ G.card := by
  by_contra hc
  push Not at hc
  have : (S.map (fun G => G.card - 1)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro k hk
    obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hk
    have := hc G hG
    omega
  omega

/-- The excess of a partition. -/
def exc {W : Multiset (Multiset α)} (A : MultisetPartition W) : ℕ :=
  (A.blocks.map (fun G => G.card - 1)).sum

omit [DecidableEq α] in
theorem card_W {W : Multiset (Multiset α)} (A : MultisetPartition W) :
    W.card = A.blocks.card + exc A := by
  have e : W.card = A.blocks.sum.card := by rw [A.sum_blocks]
  rw [e, card_sum_eq, sum_card_eq _ A.blocks_ne_zero]; rfl

omit [DecidableEq α] in
theorem single_map (R : Multiset (Multiset α)) :
    (R.map (fun r => ({r} : Multiset (Multiset α)))).map Multiset.sum = R := by
  simp [Multiset.map_map]

theorem single_map_ren (π : Multiset α → Multiset β) (R : Multiset (Multiset α)) :
    ((R.map (fun r => ({r} : Multiset (Multiset α)))).map (Multiset.map π)).map Multiset.sum =
      R.map π := by
  induction R using Multiset.induction_on <;> simp_all

omit [DecidableEq α] in
theorem shape0 {W : Multiset (Multiset α)} (A : MultisetPartition W) (h : exc A = 0) :
    A.blocks = W.map (fun r => {r}) := by
  have := all_single A.blocks A.blocks_ne_zero h
  rwa [A.sum_blocks] at this

omit [DecidableEq α] in
theorem shape1 {W : Multiset (Multiset α)} (A : MultisetPartition W) (h : exc A = 1) :
    ∃ a b R, W = a ::ₘ b ::ₘ R ∧ A.blocks = (a ::ₘ {b}) ::ₘ R.map (fun r => {r}) := by
  obtain ⟨G, hG, h2⟩ := exists_big A.blocks (by unfold exc at h; omega)
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hG
  have hx : exc A = (G.card - 1) + (S'.map (fun G => G.card - 1)).sum := by
    unfold exc; rw [hS', Multiset.map_cons, Multiset.sum_cons]
  have hG2 : G.card = 2 := by omega
  have hs' := all_single S' (fun H hH => A.blocks_ne_zero H (by rw [hS']; simp [hH])) (by omega)
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hG2
  refine ⟨a, b, S'.sum, ?_, ?_⟩
  · rw [← A.sum_blocks, hS', Multiset.sum_cons]; simp
  · rw [hS', ← hs']; rfl

omit [DecidableEq α] in
theorem shape2 {W : Multiset (Multiset α)} (A : MultisetPartition W) (h : exc A = 2) :
    (∃ u v w R, W = u ::ₘ v ::ₘ w ::ₘ R ∧
        A.blocks = (u ::ₘ v ::ₘ {w}) ::ₘ R.map (fun r => {r})) ∨
      (∃ a b c d R, W = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R ∧
        A.blocks = (a ::ₘ {b}) ::ₘ (c ::ₘ {d}) ::ₘ R.map (fun r => {r})) := by
  obtain ⟨G, hG, h2⟩ := exists_big A.blocks (by unfold exc at h; omega)
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hG
  have hx : exc A = (G.card - 1) + (S'.map (fun G => G.card - 1)).sum := by
    unfold exc; rw [hS', Multiset.map_cons, Multiset.sum_cons]
  have n' : ∀ H ∈ S', H ≠ 0 := fun H hH => A.blocks_ne_zero H (by rw [hS']; simp [hH])
  by_cases h3 : G.card = 3
  · left
    have hs' := all_single S' n' (by omega)
    obtain ⟨u, v, w, rfl⟩ := Multiset.card_eq_three.mp h3
    refine ⟨u, v, w, S'.sum, ?_, ?_⟩
    · rw [← A.sum_blocks, hS', Multiset.sum_cons]; simp
    · rw [hS', ← hs']; rfl
  · right
    have hG2 : G.card = 2 := by omega
    obtain ⟨H, hH, h2'⟩ := exists_big S' (by omega)
    obtain ⟨S'', hS''⟩ := Multiset.exists_cons_of_mem hH
    have hx' : (S'.map (fun G => G.card - 1)).sum =
        (H.card - 1) + (S''.map (fun G => G.card - 1)).sum := by
      rw [hS'', Multiset.map_cons, Multiset.sum_cons]
    have hH2 : H.card = 2 := by omega
    have hs'' := all_single S'' (fun K hK => n' K (by rw [hS'']; simp [hK])) (by omega)
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hG2
    obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.mp hH2
    refine ⟨a, b, c, d, S''.sum, ?_, ?_⟩
    · rw [← A.sum_blocks, hS', hS'', Multiset.sum_cons, Multiset.sum_cons]
      simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    · rw [hS', hS'', ← hs'']; rfl

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- The statement `(B)` for one partition. -/
def Good (A : MultisetPartition x.blocks) : Prop := Φ (upMap x A) = upMap y (ren C.π C.map A)

theorem good_of_blocks {A : MultisetPartition x.blocks}
    (h : (Φ (upMap x A)).1.blocks = (A.blocks.map (Multiset.map C.π)).map Multiset.sum) :
    C.Good A := by
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [h]; rfl

/-- **(B2), any two pairs.** -/
theorem b2P_any (hA : HA α β) (h6 : 4 ≤ x.blocks.toFinset.card) {a b c d : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (a + b) ::ₘ (c + d) ::ₘ R) :
    (Φ Z).1.blocks = (C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π := by
  have h4 : 4 ≤ x.blocks.toFinset.card := by omega
  have w1 : x.blocks = a ::ₘ b ::ₘ (c ::ₘ d ::ₘ R) := hW
  have w2 : x.blocks = c ::ₘ d ::ₘ (a ::ₘ b ::ₘ R) := by rw [hW]; mperm
  by_cases s1 : c = a + b
  · have k := (C.rel h4 w1 (by simp)).mp s1
    have hW' : x.blocks = a ::ₘ b ::ₘ d ::ₘ (c ::ₘ R) := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (a + b + d) ::ₘ (c ::ₘ R) := by rw [hZ, s1]; mperm
    rw [C.b2T hA h6 hW' hZ', Multiset.map_cons, k]; mperm
  by_cases s2 : d = a + b
  · have k := (C.rel h4 w1 (by simp)).mp s2
    have hW' : x.blocks = a ::ₘ b ::ₘ c ::ₘ (d ::ₘ R) := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (a + b + c) ::ₘ (d ::ₘ R) := by
      rw [hZ, s2, add_comm c (a + b)]; mperm
    rw [C.b2T hA h6 hW' hZ', Multiset.map_cons, k, add_comm (C.π c) (C.π a + C.π b)]; mperm
  by_cases s3 : a = c + d
  · have k := (C.rel h4 w2 (by simp)).mp s3
    have hW' : x.blocks = c ::ₘ d ::ₘ b ::ₘ (a ::ₘ R) := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (c + d + b) ::ₘ (a ::ₘ R) := by rw [hZ, s3]; mperm
    rw [C.b2T hA h6 hW' hZ', Multiset.map_cons, k]; mperm
  by_cases s4 : b = c + d
  · have k := (C.rel h4 w2 (by simp)).mp s4
    have hW' : x.blocks = c ::ₘ d ::ₘ a ::ₘ (b ::ₘ R) := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (c + d + a) ::ₘ (b ::ₘ R) := by
      rw [hZ, s4, add_comm a (c + d)]; mperm
    rw [C.b2T hA h6 hW' hZ', Multiset.map_cons, k, add_comm (C.π a) (C.π c + C.π d)]; mperm
  exact C.b2P hA h6 hW s1 s2 s3 s4 hZ

/-- **`(B)` for rank at most two.** -/
theorem good_le2 (hA : HA α β) (h6 : 4 ≤ x.blocks.toFinset.card) (A : MultisetPartition x.blocks)
    (h : exc A ≤ 2) : C.Good A := by
  apply C.good_of_blocks
  rcases (show exc A = 0 ∨ exc A = 1 ∨ exc A = 2 by omega) with h0 | h1 | h2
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
  · rcases shape2 A h2 with ⟨u, v, w, R, hW, hAb⟩ | ⟨a, b, c, d, R, hW, hAb⟩
    · have hZ : (upMap x A).1.blocks = (u + v + w) ::ₘ R := by
        rw [upMap_blocks, hAb, Multiset.map_cons, single_map]; simp [add_assoc]
      rw [C.b2T hA h6 hW hZ, hAb, Multiset.map_cons, Multiset.map_cons, single_map_ren]
      simp [add_assoc]
    · have hZ : (upMap x A).1.blocks = (a + b) ::ₘ (c + d) ::ₘ R := by
        rw [upMap_blocks, hAb, Multiset.map_cons, Multiset.map_cons, single_map]; simp
      rw [C.b2P_any hA h6 hW hZ, hAb, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_cons, Multiset.map_cons, single_map_ren]
      simp

end TB

end mb10

end OMA.S_oeis_a369713

-- ===== part MB11 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 11: the lower-cover lemma with repetitions

`Y` covers the group sums of every lower cover of `A` and has as many entries as `A` has groups.
If `Y` is not the multiset of group sums of `A`, then all blocks lying in groups with at least two
members are among at most four values (`lc_bound`). So at least `s - 4` different blocks lie in
one-member groups (`lc_types`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb11

variable {α : Type*} [DecidableEq α]

theorem sub_swap_id {γ : Type*} [DecidableEq γ] (Y M : Multiset γ) :
    Y + (M - Y) = M + (Y - M) := by
  ext v; simp only [Multiset.count_add, Multiset.count_sub]; omega

omit [DecidableEq α] in
theorem sum_map_sum (S : Multiset (Multiset (Multiset α))) : (S.map Multiset.sum).sum = S.sum.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih]

/-- The members of one-member groups. -/
def single {W : Multiset (Multiset α)} (A : MultisetPartition W) : Finset (Multiset α) :=
  ((A.blocks.filter (fun G => G.card = 1)).sum).toFinset

theorem mem_single {W : Multiset (Multiset α)} {A : MultisetPartition W} {G : Multiset (Multiset α)}
    (hG : G ∈ A.blocks) (h1 : G.card = 1) {c : Multiset α} (hc : c ∈ G) : c ∈ single A := by
  unfold single
  rw [Multiset.mem_toFinset]
  exact mem_sum_of_mem (Multiset.mem_filter.mpr ⟨hG, h1⟩) hc

/-- **Lower-cover lemma.** -/
theorem lc_bound {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    (Y : Multiset (Multiset α))
    (hY : ∀ B : MultisetPartition W, B ⋖ A → ∃ t1 t2 R, B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧
      Y = (t1 + t2) ::ₘ R)
    (hcard : Y.card = A.blocks.card) (hsum : Y.sum = W.sum)
    (hne : Y ≠ A.blocks.map Multiset.sum) :
    ∃ (F : Finset (Multiset α)) (D : Multiset (Multiset α)), F.card ≤ 4 ∧
      (∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ F) ∧
      (∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ D ∨ (G.erase c).sum ∈ D) ∧
      (F.card ≤ 3 ∨ (D.card = 2 ∧ D.toFinset ⊆ F)) := by
  set M := A.blocks.map Multiset.sum with hM
  have fact : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G,
      (c ∈ Y - M ∨ ((G.erase c).sum ∈ Y - M ∧ c + (G.erase c).sum ∈ M - Y)) ∧
      ((Y - M).card = 3 → c ∈ Y - M) ∧ (Y - M).card ≤ 3 := by
    intro G hG h2 c hc
    have hQ : G.erase c ≠ 0 := by
      intro h; have := Multiset.card_erase_add_one hc; rw [h] at this; simp at this; omega
    have hP : ({c} : Multiset (Multiset α)) ≠ 0 := by simp
    have hPQ : G = {c} + G.erase c := by rw [Multiset.singleton_add, Multiset.cons_erase hc]
    obtain ⟨t1, t2, R, -, E⟩ := split_eq A Y hY hG hP hQ hPQ
    rw [Multiset.sum_singleton] at E
    have mc : c ∈ W := by rw [← A.sum_blocks]; exact mem_sum_of_mem hG hc
    have hqs : (G.erase c).sum ≠ 0 := by
      apply sum_ne_zero_of_ne_zero _ hQ
      intro B hB
      exact h0 B (by rw [← A.sum_blocks]; exact mem_sum_of_mem hG (Multiset.mem_of_mem_erase hB))
    obtain ⟨k1, k2⟩ := split_D3 E
    exact ⟨split_D E (h0 c mc) hqs hne, k2, k1⟩
  have dfact : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ Y - M ∨ (G.erase c).sum ∈ Y - M :=
    fun G hG h2 c hc => ((fact G hG h2 c hc).1).imp_right And.left
  by_cases hex : ∃ G ∈ A.blocks, 2 ≤ G.card
  swap
  · push Not at hex
    exact ⟨∅, Y - M, by simp, fun G hG h2 => absurd (hex G hG) (by omega), dfact, Or.inl (by simp)⟩
  obtain ⟨G0, hG0, h20⟩ := hex
  obtain ⟨c0, hc0⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G0.card by omega)
  have hle3 := (fact G0 hG0 h20 c0 hc0).2.2
  have hid := sub_swap_id Y M
  have hcm : (M - Y).card = (Y - M).card := by
    have := congrArg Multiset.card hid
    simp only [Multiset.card_add] at this
    have : M.card = Y.card := by rw [hM, Multiset.card_map, hcard]
    omega
  have hsm : (M - Y).sum = (Y - M).sum := by
    have := congrArg Multiset.sum hid
    simp only [Multiset.sum_add] at this
    have e : M.sum = Y.sum := by rw [hM, sum_map_sum, A.sum_blocks, hsum]
    rw [e] at this
    exact add_left_cancel this
  rcases (show (Y - M).card = 0 ∨ (Y - M).card = 1 ∨ (Y - M).card = 2 ∨ (Y - M).card = 3 by
    omega) with k | k | k | k
  · refine ⟨∅, Y - M, by simp, fun G hG h2 c hc => ?_, dfact, Or.inl (by simp)⟩
    have := (fact G hG h2 c hc).1
    rw [Multiset.card_eq_zero.mp k] at this
    simp at this
  · obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp k
    obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp (hcm.trans k)
    refine ⟨{r, p - r}, Y - M, Finset.card_le_two.trans (by omega), fun G hG h2 c hc => ?_, dfact,
      Or.inl (Finset.card_le_two.trans (by omega))⟩
    rcases (fact G hG h2 c hc).1 with h | ⟨h1, h3⟩
    · rw [hr, Multiset.mem_singleton] at h; simp [h]
    · rw [hr, Multiset.mem_singleton] at h1
      rw [hp, Multiset.mem_singleton, h1] at h3
      simp [← h3]
  · obtain ⟨r, r', hr⟩ := Multiset.card_eq_two.mp k
    obtain ⟨p, q, hp⟩ := Multiset.card_eq_two.mp (hcm.trans k)
    have hs : p + q = r + r' := by
      have := hsm; rw [hp, hr] at this; simpa using this
    refine ⟨{r, r', if r ≤ p then p - r else q - r', if r' ≤ p then p - r' else q - r}, Y - M,
      Finset.card_le_four, fun G hG h2 c hc => ?_, dfact, Or.inr ⟨k, ?_⟩⟩
    swap
    · intro z hz
      rw [hr, Multiset.mem_toFinset] at hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have mc : c ∈ W := by rw [← A.sum_blocks]; exact mem_sum_of_mem hG hc
    have nc : c ≠ 0 := h0 c mc
    rcases (fact G hG h2 c hc).1 with h | ⟨h1, h3⟩
    · rw [hr] at h; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at h
      rcases h with h | h <;> simp [h]
    · set d := (G.erase c).sum
      rw [hr] at h1; rw [hp] at h3
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h3
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right
      rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> rw [h1] at h3
      · left
        have hle : r ≤ p := by rw [← h3]; exact le_add_left le_rfl
        simp [← h3]
      · right
        by_cases hle : r' ≤ p
        · exfalso
          have e1 : p = (p - r') + r' := (tsub_add_cancel_of_le hle).symm
          apply nc; mcc
        · simp [hle, ← h3]
      · right
        have hle : r' ≤ p := by rw [← h3]; exact le_add_left le_rfl
        simp [← h3]
      · left
        by_cases hle : r ≤ p
        · exfalso
          have e1 : p = (p - r) + r := (tsub_add_cancel_of_le hle).symm
          apply nc; mcc
        · simp [hle, ← h3]
  · refine ⟨(Y - M).toFinset, Y - M, (Multiset.toFinset_card_le _).trans (by omega),
      fun G hG h2 c hc => ?_, dfact, Or.inl ((Multiset.toFinset_card_le _).trans (by omega))⟩
    exact Multiset.mem_toFinset.mpr ((fact G hG h2 c hc).2.1 k)

/-- **Many different blocks in one-member groups.** -/
theorem lc_types {W : Multiset (Multiset α)} (A : MultisetPartition W) (F : Finset (Multiset α))
    (hF : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ F) :
    W.toFinset.card ≤ (single A).card + F.card := by
  have hsub : W.toFinset ⊆ single A ∪ F := by
    intro c hc
    rw [Multiset.mem_toFinset, ← A.sum_blocks] at hc
    obtain ⟨G, hG, hcG⟩ := Multiset.mem_join.mp hc
    have hpos : 0 < G.card := Multiset.card_pos_iff_exists_mem.mpr ⟨c, hcG⟩
    rw [Finset.mem_union]
    by_cases h1 : G.card = 1
    · exact Or.inl (mem_single hG h1 hcG)
    · exact Or.inr (hF G hG (by omega) c hcG)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end mb11

end OMA.S_oeis_a369713

-- ===== part MB12 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 12: the route through a refinement `K` of rank two less

If `(B)` holds for `K` and for all merges of two groups of `K`, and `u = φ(K)` has at least four
different blocks, then the renaming `π_u` given by (A) on `[u, 1̂]` is the natural one on the groups
of `K` (`pitilde`). With it and `(B2)` on `[u, 1̂]`, `(B)` holds for `A` (`croute`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb12

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The value of two entries merged is an element. -/
theorem pair_elem (x : MultisetPartition s) {a b c d : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) :
    ∃ Z : Set.Ici x, Z.1.blocks = (a + b) ::ₘ (c + d) ::ₘ R := by
  obtain ⟨e, he, heb⟩ := isAt_exists x hW
  have heb' : e.blocks = c ::ₘ d ::ₘ ((a + b) ::ₘ R) := by rw [heb]; mperm
  obtain ⟨z, hz, hzb⟩ := isAt_exists e heb'
  exact ⟨⟨z, le_trans he.cov.le hz.cov.le⟩, by rw [hzb]; mperm⟩

/-- Merging two groups. -/
theorem merge_ex {W : Multiset (Multiset α)} (K : MultisetPartition W) {G H : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))} (hK : K.blocks = G ::ₘ H ::ₘ rest) :
    ∃ K' : MultisetPartition W, K'.blocks = (G + H) ::ₘ rest ∧ exc K' = exc K + 1 := by
  have hG : G ≠ 0 := K.blocks_ne_zero G (by rw [hK]; simp)
  let K' : MultisetPartition W :=
    ⟨(G + H) ::ₘ rest, by rw [← K.sum_blocks, hK]; simp [add_assoc], by
      intro B hB
      rw [Multiset.mem_cons] at hB
      rcases hB with rfl | hB
      · intro h; apply hG; mcc
      · exact K.blocks_ne_zero B (by rw [hK]; simp [hB])⟩
  refine ⟨K', rfl, ?_⟩
  have e1 := card_W K
  have e2 := card_W K'
  have : K'.blocks.card + 1 = K.blocks.card := by
    show ((G + H) ::ₘ rest).card + 1 = K.blocks.card
    rw [hK]; simp
  omega

theorem le_T (u v : MultisetPartition s) {a b c : Multiset α} {R : Multiset (Multiset α)}
    (hu : u.blocks = a ::ₘ b ::ₘ c ::ₘ R) (hv : v.blocks = (a + b + c) ::ₘ R) : u ≤ v := by
  obtain ⟨e, he, heb⟩ := isAt_exists u hu
  obtain ⟨z, hz, hzb⟩ := isAt_exists e heb
  have : z = v := MultisetPartition.ext (by rw [hzb, hv])
  rw [← this]; exact le_trans he.cov.le hz.cov.le

theorem le_P (u v : MultisetPartition s) {a b c d : Multiset α} {R : Multiset (Multiset α)}
    (hu : u.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) (hv : v.blocks = (a + b) ::ₘ (c + d) ::ₘ R) :
    u ≤ v := by
  obtain ⟨e, he, heb⟩ := isAt_exists u hu
  have heb' : e.blocks = c ::ₘ d ::ₘ ((a + b) ::ₘ R) := by rw [heb]; mperm
  obtain ⟨z, hz, hzb⟩ := isAt_exists e heb'
  have : z = v := MultisetPartition.ext (by rw [hzb, hv]; mperm)
  rw [← this]; exact le_trans he.cov.le hz.cov.le

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

theorem ren_sum (K : MultisetPartition x.blocks) :
    (upMap y (ren C.π C.map K)).1.blocks = K.blocks.map (sπ C.π) := by
  show (K.blocks.map (Multiset.map C.π)).map Multiset.sum = _
  rw [Multiset.map_map]; rfl

theorem good_iff (K : MultisetPartition x.blocks) :
    C.Good K ↔ (Φ (upMap x K)).1.blocks = K.blocks.map (sπ C.π) := by
  constructor
  · intro h; rw [h, C.ren_sum]
  · intro h; apply C.good_of_blocks; rw [h, Multiset.map_map]; rfl

/-- **The renaming on `[u, 1̂]` is the natural one.** -/
theorem pitilde (K : MultisetPartition x.blocks) (hK : C.Good K)
    (hKm : ∀ K' : MultisetPartition x.blocks, exc K' = exc K + 1 → C.Good K')
    (C' : TB (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)))
    (h4 : 4 ≤ (upMap x K).1.blocks.toFinset.card) :
    ∀ G ∈ K.blocks, C'.π G.sum = sπ C.π G := by
  intro G hG
  have hu : (upMap x K).1.blocks = K.blocks.map Multiset.sum := upMap_blocks x K
  have hK' := (C.good_iff K).mp hK
  obtain ⟨d1, m1, d2, m2, d1g, -, d2g, -, d12⟩ := exists_tw h4 G.sum G.sum
  -- the image of the merge of `G` and a group `H` with another sum
  have key : ∀ d ∈ (upMap x K).1.blocks, d ≠ G.sum →
      ∃ H ∈ K.blocks, H.sum = d ∧ PEq (C'.π G.sum) (C'.π d) (sπ C.π G) (sπ C.π H) := by
    intro d md dg
    rw [hu] at md
    obtain ⟨H, hH, rfl⟩ := Multiset.mem_map.mp md
    have hHG : H ≠ G := fun e => dg (by rw [e])
    obtain ⟨K1, hK1⟩ := Multiset.exists_cons_of_mem hG
    have hH1 : H ∈ K1 := by
      rw [hK1, Multiset.mem_cons] at hH; exact hH.resolve_left hHG
    obtain ⟨K2, hK2⟩ := Multiset.exists_cons_of_mem hH1
    have hKb : K.blocks = G ::ₘ H ::ₘ K2 := by rw [hK1, hK2]
    obtain ⟨K', hK'b, hK'e⟩ := merge_ex K hKb
    have gK' := (C.good_iff K').mp (hKm K' hK'e)
    have hat : IsAt (upMap x K).1 (upMap x K').1 G.sum H.sum :=
      ⟨K2.map Multiset.sum, by rw [hu, hKb]; simp, by
        rw [upMap_blocks, hK'b]; simp [Multiset.sum_add]⟩
    have h1 := C'.hat ⟨(upMap x K').1, hat.cov.le⟩ G.sum H.sum hat
    rw [restr_apply] at h1
    have h2 : IsAt (Φ (upMap x K)).1 (Φ (upMap x K')).1 (sπ C.π G) (sπ C.π H) :=
      ⟨K2.map (sπ C.π), by rw [hK', hKb]; simp, by rw [gK', hK'b]; simp [sπ_add]⟩
    exact ⟨H, hH, rfl, h1.pair h2⟩
  obtain ⟨H1, -, -, p1⟩ := key d1 m1 d1g
  obtain ⟨H2, -, -, p2⟩ := key d2 m2 d2g
  by_contra hne
  have q1 : C'.π d1 = sπ C.π G := by
    rcases p1 with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd e1 hne
    · exact e2
  have q2 : C'.π d2 = sπ C.π G := by
    rcases p2 with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd e1 hne
    · exact e2
  exact d12 (C'.inj d1 m1 d2 m2 (q1.trans q2.symm))

theorem map_pt {C' : Multiset α → Multiset β} {rest : Multiset (Multiset (Multiset α))}
    (pt : ∀ G ∈ rest, C' G.sum = sπ C.π G) :
    (rest.map Multiset.sum).map C' = rest.map (sπ C.π) := by
  rw [Multiset.map_map]; exact Multiset.map_congr rfl (fun G hG => pt G hG)

/-- **The route through `K`, three groups merged.** -/
theorem croute_T (hA : HA α β) (K A : MultisetPartition x.blocks) {G1 G2 G3 : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))} (hK : K.blocks = G1 ::ₘ G2 ::ₘ G3 ::ₘ rest)
    (hAb : A.blocks = (G1 + G2 + G3) ::ₘ rest) (gK : C.Good K)
    (hKm : ∀ K' : MultisetPartition x.blocks, exc K' = exc K + 1 → C.Good K')
    (h5 : 4 ≤ (upMap x K).1.blocks.toFinset.card) : C.Good A := by
  obtain ⟨C'⟩ := hA _ _ (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)) (by omega)
  have pt := C.pitilde K gK hKm C' (by omega)
  have hu : (upMap x K).1.blocks = G1.sum ::ₘ G2.sum ::ₘ G3.sum ::ₘ rest.map Multiset.sum := by
    rw [upMap_blocks, hK]; simp
  have hv : (upMap x A).1.blocks = (G1.sum + G2.sum + G3.sum) ::ₘ rest.map Multiset.sum := by
    rw [upMap_blocks, hAb]; simp [Multiset.sum_add]
  let Z : Set.Ici (upMap x K).1 := ⟨(upMap x A).1, le_T _ _ hu hv⟩
  have b := C'.b2T hA h5 hu (Z := Z) hv
  rw [restr_apply] at b
  rw [C.good_iff]
  change (Φ (upMap x A)).1.blocks = _ at b
  have mr : ∀ G ∈ rest, C'.π G.sum = sπ C.π G := fun G hG => pt G (by rw [hK]; simp [hG])
  rw [b, pt G1 (by rw [hK]; simp), pt G2 (by rw [hK]; simp), pt G3 (by rw [hK]; simp),
    C.map_pt mr, hAb, Multiset.map_cons, sπ_add, sπ_add]

/-- **The route through `K`, two pairs of groups merged.** -/
theorem croute_P (hA : HA α β) (K A : MultisetPartition x.blocks)
    {G1 G2 G3 G4 : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))} (hK : K.blocks = G1 ::ₘ G2 ::ₘ G3 ::ₘ G4 ::ₘ rest)
    (hAb : A.blocks = (G1 + G2) ::ₘ (G3 + G4) ::ₘ rest) (gK : C.Good K)
    (hKm : ∀ K' : MultisetPartition x.blocks, exc K' = exc K + 1 → C.Good K')
    (h5 : 4 ≤ (upMap x K).1.blocks.toFinset.card) : C.Good A := by
  obtain ⟨C'⟩ := hA _ _ (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)) (by omega)
  have pt := C.pitilde K gK hKm C' (by omega)
  have hu : (upMap x K).1.blocks =
      G1.sum ::ₘ G2.sum ::ₘ G3.sum ::ₘ G4.sum ::ₘ rest.map Multiset.sum := by
    rw [upMap_blocks, hK]; simp
  have hv : (upMap x A).1.blocks = (G1.sum + G2.sum) ::ₘ (G3.sum + G4.sum) ::ₘ
      rest.map Multiset.sum := by
    rw [upMap_blocks, hAb]; simp [Multiset.sum_add]
  let Z : Set.Ici (upMap x K).1 := ⟨(upMap x A).1, le_P _ _ hu hv⟩
  have b := C'.b2P_any hA h5 hu (Z := Z) hv
  rw [restr_apply] at b
  rw [C.good_iff]
  change (Φ (upMap x A)).1.blocks = _ at b
  have mr : ∀ G ∈ rest, C'.π G.sum = sπ C.π G := fun G hG => pt G (by rw [hK]; simp [hG])
  rw [b, pt G1 (by rw [hK]; simp), pt G2 (by rw [hK]; simp), pt G3 (by rw [hK]; simp),
    pt G4 (by rw [hK]; simp), C.map_pt mr, hAb, Multiset.map_cons, Multiset.map_cons, sπ_add,
    sπ_add]

end TB

end mb12

end OMA.S_oeis_a369713

-- ===== part MB13 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 13: the choice of `K`

Choosing `K` to bring two more different blocks to one-member groups (`expose`), and the
lower-cover lemma as a dichotomy (`lc_or`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb13

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

omit [DecidableEq α] in
/-- A partition from its groups. -/
def mkP {W : Multiset (Multiset α)} (B : Multiset (Multiset (Multiset α))) (hs : B.sum = W)
    (hn : ∀ G ∈ B, G ≠ 0) : MultisetPartition W := ⟨B, hs, hn⟩

omit [DecidableEq α] in
theorem exc_two {W : Multiset (Multiset α)} (A K : MultisetPartition W)
    (h : K.blocks.card = A.blocks.card + 2) : exc K + 2 = exc A := by
  have e1 := card_W A
  have e2 := card_W K
  omega

theorem mem_single_iff {W : Multiset (Multiset α)} {A : MultisetPartition W} {c : Multiset α} :
    c ∈ single A ↔ ∃ G ∈ A.blocks, G.card = 1 ∧ c ∈ G := by
  constructor
  · intro hc
    unfold single at hc
    rw [Multiset.mem_toFinset] at hc
    obtain ⟨G, hG, hcG⟩ := Multiset.mem_join.mp hc
    obtain ⟨hGA, h1⟩ := Multiset.mem_filter.mp hG
    exact ⟨G, hGA, h1, hcG⟩
  · rintro ⟨G, hG, h1, hc⟩
    exact mem_single hG h1 hc

/-- Splitting one member off a group. -/
theorem split_one {W : Multiset (Multiset α)} (A : MultisetPartition W) {G : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))} (hA : A.blocks = G ::ₘ rest) {c : Multiset α}
    (hc : c ∈ G) (h2 : 2 ≤ G.card) :
    ∃ A' : MultisetPartition W, A'.blocks = {c} ::ₘ G.erase c ::ₘ rest ∧
      single A ⊆ single A' ∧ c ∈ single A' := by
  have hs : ({c} ::ₘ G.erase c ::ₘ rest).sum = W := by
    rw [← A.sum_blocks, hA]
    simp only [Multiset.sum_cons, ← add_assoc, Multiset.singleton_add, Multiset.cons_erase hc]
  have hn : ∀ H ∈ ({c} ::ₘ G.erase c ::ₘ rest), H ≠ 0 := by
    intro H hH
    simp only [Multiset.mem_cons] at hH
    rcases hH with rfl | rfl | hH
    · simp
    · intro h0
      have := Multiset.card_erase_of_mem hc
      rw [h0] at this; simp at this; omega
    · exact A.blocks_ne_zero H (by rw [hA]; simp [hH])
  refine ⟨mkP _ hs hn, rfl, ?_, ?_⟩
  · intro c' hc'
    obtain ⟨H, hH, h1, hcH⟩ := mem_single_iff.mp hc'
    rw [hA, Multiset.mem_cons] at hH
    rcases hH with rfl | hH
    · omega
    · exact mem_single_iff.mpr ⟨H, by simp [mkP, hH], h1, hcH⟩
  · exact mem_single_iff.mpr ⟨{c}, by simp [mkP], by simp, by simp⟩

/-- A group to split, with a member chosen outside the one-member groups if possible. -/
theorem pick {W : Multiset (Multiset α)} (A : MultisetPartition W) (h1 : 1 ≤ exc A) :
    ∃ G ∈ A.blocks, 2 ≤ G.card ∧ ∃ f ∈ G, f ∉ single A ∨ W.toFinset ⊆ single A := by
  by_cases h : W.toFinset ⊆ single A
  · obtain ⟨G, hG, h2⟩ := exists_big A.blocks (by unfold exc at h1; omega)
    obtain ⟨f, hf⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
    exact ⟨G, hG, h2, f, hf, Or.inr h⟩
  · obtain ⟨f, hfW, hf⟩ := Finset.not_subset.mp h
    rw [Multiset.mem_toFinset, ← A.sum_blocks] at hfW
    obtain ⟨G, hG, hfG⟩ := Multiset.mem_join.mp hfW
    have hpos : 0 < G.card := Multiset.card_pos_iff_exists_mem.mpr ⟨f, hfG⟩
    have h2 : G.card ≠ 1 := fun e => hf (mem_single hG e hfG)
    exact ⟨G, hG, by omega, f, hfG, Or.inl hf⟩

omit [DecidableEq α] in
theorem exc_one {W : Multiset (Multiset α)} (A K : MultisetPartition W)
    (h : K.blocks.card = A.blocks.card + 1) : exc K + 1 = exc A := by
  have e1 := card_W A
  have e2 := card_W K
  omega

theorem count3 {T S0 S1 S2 : Finset (Multiset α)} {f1 f2 : Multiset α} (sub1 : S0 ⊆ S1)
    (m1 : f1 ∈ S1) (sub2 : S1 ⊆ S2) (m2 : f2 ∈ S2) (p1 : f1 ∉ S0 ∨ T ⊆ S0)
    (p2 : f2 ∉ S1 ∨ T ⊆ S1) : T.card ≤ S2.card ∨ S0.card + 2 ≤ S2.card := by
  rcases p1 with n1 | a1
  · rcases p2 with n2 | a2
    · right
      have k : insert f2 (insert f1 S0) ⊆ S2 := by
        intro g hg
        simp only [Finset.mem_insert] at hg
        rcases hg with rfl | rfl | hg
        · exact m2
        · exact sub2 m1
        · exact sub2 (sub1 hg)
      have n2' : f2 ∉ insert f1 S0 := by
        intro hh
        simp only [Finset.mem_insert] at hh
        rcases hh with rfl | hh
        · exact n2 m1
        · exact n2 (sub1 hh)
      have := Finset.card_le_card k
      rw [Finset.card_insert_of_notMem n2', Finset.card_insert_of_notMem n1] at this
      omega
    · left; exact Finset.card_le_card (a2.trans sub2)
  · left; exact Finset.card_le_card ((a1.trans sub1).trans sub2)

/-- **Two splits that bring members of many-member groups to one-member groups.** -/
theorem expose {W : Multiset (Multiset α)} (A : MultisetPartition W) (h2 : 2 ≤ exc A) :
    ∃ K : MultisetPartition W,
      ((∃ G1 G2 G3 rest, K.blocks = G1 ::ₘ G2 ::ₘ G3 ::ₘ rest ∧
          A.blocks = (G1 + G2 + G3) ::ₘ rest) ∨
        (∃ G1 G2 G3 G4 rest, K.blocks = G1 ::ₘ G2 ::ₘ G3 ::ₘ G4 ::ₘ rest ∧
          A.blocks = (G1 + G2) ::ₘ (G3 + G4) ::ₘ rest)) ∧
      (W.toFinset.card ≤ (single K).card ∨ (single A).card + 2 ≤ (single K).card) := by
  obtain ⟨G1, hG1, h21, f1, hf1, p1⟩ := pick A (by omega)
  obtain ⟨rest1, hr1⟩ := Multiset.exists_cons_of_mem hG1
  obtain ⟨A1, hA1b, sub1, m1⟩ := split_one A hr1 hf1 h21
  have e1 : exc A1 + 1 = exc A := exc_one A A1 (by rw [hA1b, hr1]; simp)
  obtain ⟨G2, hG2, h22, f2, hf2, p2⟩ := pick A1 (by omega)
  rw [hA1b, Multiset.mem_cons, Multiset.mem_cons] at hG2
  rcases hG2 with rfl | rfl | hG2
  · simp at h22
  · have hA1' : A1.blocks = G1.erase f1 ::ₘ ({f1} ::ₘ rest1) := by
      rw [hA1b, Multiset.cons_swap]
    obtain ⟨K, hKb, sub2, m2⟩ := split_one A1 hA1' hf2 h22
    refine ⟨K, Or.inl ⟨{f1}, {f2}, (G1.erase f1).erase f2, rest1, by rw [hKb]; mperm, ?_⟩,
      count3 sub1 m1 sub2 m2 p1 p2⟩
    have g1 : G1 = {f1} + {f2} + (G1.erase f1).erase f2 := by
      rw [add_assoc, Multiset.singleton_add, Multiset.singleton_add, Multiset.cons_erase hf2,
        Multiset.cons_erase hf1]
    rw [hr1, ← g1]
  · obtain ⟨rest2, hr2⟩ := Multiset.exists_cons_of_mem hG2
    have hA1' : A1.blocks = G2 ::ₘ ({f1} ::ₘ G1.erase f1 ::ₘ rest2) := by
      rw [hA1b, hr2]; mperm
    obtain ⟨K, hKb, sub2, m2⟩ := split_one A1 hA1' hf2 h22
    refine ⟨K, Or.inr ⟨{f1}, G1.erase f1, {f2}, G2.erase f2, rest2, by rw [hKb]; mperm, ?_⟩,
      count3 sub1 m1 sub2 m2 p1 p2⟩
    rw [hr1, hr2, Multiset.singleton_add, Multiset.singleton_add, Multiset.cons_erase hf1,
      Multiset.cons_erase hf2]

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

theorem single_sub (A K : MultisetPartition x.blocks)
    (hr : ∀ G ∈ A.blocks, G.card = 1 → G ∈ K.blocks) :
    single A ⊆ (upMap x K).1.blocks.toFinset := by
  intro c hc
  unfold single at hc
  rw [Multiset.mem_toFinset] at hc ⊢
  obtain ⟨G, hG, hcG⟩ := Multiset.mem_join.mp hc
  obtain ⟨hGA, h1⟩ := Multiset.mem_filter.mp hG
  obtain ⟨c', rfl⟩ := Multiset.card_eq_one.mp h1
  rw [Multiset.mem_singleton] at hcG
  rw [upMap_blocks]
  exact Multiset.mem_map.mpr ⟨{c'}, hr _ hGA h1, by simp [hcG]⟩

/-- **The lower-cover lemma**: either `(B)` holds for `A`, or the members of many-member groups lie
in a set `F` of at most four blocks, described by the differences `D`. -/
theorem lc_or (A : MultisetPartition x.blocks)
    (ih : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B) :
    C.Good A ∨ ∃ (F : Finset (Multiset α)) (D : Multiset (Multiset α)), F.card ≤ 4 ∧
      (∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ F) ∧
      (∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ D ∨ (G.erase c).sum ∈ D) ∧
      (F.card ≤ 3 ∨ (D.card = 2 ∧ D.toFinset ⊆ F)) := by
  set w := upMap y (ren C.π C.map A) with hw
  set Yp := Φ.symm w with hYp
  have hwb : w.1.blocks = A.blocks.map (sπ C.π) := C.ren_sum A
  by_cases hY : Yp.1.blocks = A.blocks.map Multiset.sum
  · left
    have e : Yp = upMap x A := Subtype.ext (MultisetPartition.ext hY)
    show Φ (upMap x A) = w
    rw [← e, hYp, OrderIso.apply_symm_apply]
  right
  have hne := hY
  have hYc : ∀ B : MultisetPartition x.blocks, B ⋖ A → ∃ t1 t2 R,
      B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧ Yp.1.blocks = (t1 + t2) ::ₘ R := by
    intro B hB
    have hcard := ((covBy_iff_card B A).mp hB).2
    have eB : exc B + 1 = exc A := by
      have e1 := card_W A
      have e2 := card_W B
      omega
    have gB := (C.good_iff B).mp (ih B (by omega))
    obtain ⟨P, Q, R, -, -, hBb, hAb⟩ := (covBy_iff_split B A).mp hB
    have hat : IsAt (Φ (upMap x B)).1 w.1 (sπ C.π P) (sπ C.π Q) :=
      ⟨R.map (sπ C.π), by rw [gB, hBb]; simp, by rw [hwb, hAb]; simp [sπ_add]⟩
    have c1 : Φ (upMap x B) ⋖ Φ Yp := by
      rw [hYp, OrderIso.apply_symm_apply]
      exact (covBy_ici_iff y _ _).mpr hat.cov
    rw [apply_covBy_apply_iff] at c1
    obtain ⟨P', Q', R', -, -, h1, h2⟩ := (covBy_iff_split _ _).mp ((covBy_ici_iff x _ _).mp c1)
    exact ⟨P', Q', R', by rw [← upMap_blocks, h1], h2⟩
  have hcard : Yp.1.blocks.card = A.blocks.card := by
    have e := fI_iso x y Φ Yp
    have ew : Φ Yp = w := by rw [hYp]; exact OrderIso.apply_symm_apply Φ w
    rw [ew] at e
    simp only [fI] at e
    have e3 : w.1.blocks.card = A.blocks.card := by rw [hwb, Multiset.card_map]
    have e4 : y.blocks.card = x.blocks.card := by rw [← C.map, Multiset.card_map]
    rw [e3, e4] at e
    have l1 := card_le_of_le (show x ≤ Yp.1 from Yp.2)
    have l2 := card_W A
    omega
  have hsum : Yp.1.blocks.sum = x.blocks.sum := by rw [Yp.1.sum_blocks, x.sum_blocks]
  exact lc_bound x.blocks_ne_zero A Yp.1.blocks hYc hcard hsum hne

end TB

end mb13

end OMA.S_oeis_a369713

-- ===== part MB14 =====

open OMA.S_oeis_a369713.MBtac

/-!
# Repeated blocks, (B) part 14: six different blocks

When four different blocks lie outside the one-member groups, the two differences `D` lie among them.
A block `e` outside `D` sits in a group `G` whose rest sums to `ρ ∈ D`; a third block `f` sits in
another group.  Splitting off `e` and `f` gives `K` with `e`, `f`, `ρ` as new blocks of `u`
(`expose4`).  With this, an exceptional `A` satisfies `(B)` with at least six different blocks
(`good_of_exc`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mb14

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- A block outside the one-member groups lies in a group with at least two members. -/
theorem group_of {W : Multiset (Multiset α)} (A : MultisetPartition W) {f : Multiset α}
    (hf : f ∈ W) (hs : f ∉ single A) : ∃ G ∈ A.blocks, 2 ≤ G.card ∧ f ∈ G := by
  rw [← A.sum_blocks] at hf
  obtain ⟨G, hG, hfG⟩ := Multiset.mem_join.mp hf
  have hpos : 0 < G.card := Multiset.card_pos_iff_exists_mem.mpr ⟨f, hfG⟩
  have h2 : G.card ≠ 1 := fun e => hs (mem_single hG e hfG)
  exact ⟨G, hG, by omega, hfG⟩

theorem single_sub_sums {W : Multiset (Multiset α)} (K : MultisetPartition W) :
    single K ⊆ (K.blocks.map Multiset.sum).toFinset := by
  intro c hc
  obtain ⟨G, hG, h1, hcG⟩ := mem_single_iff.mp hc
  obtain ⟨c', rfl⟩ := Multiset.card_eq_one.mp h1
  rw [Multiset.mem_singleton] at hcG
  rw [Multiset.mem_toFinset]
  exact Multiset.mem_map.mpr ⟨{c'}, hG, by simp [hcG]⟩

/-- **Four different blocks outside the one-member groups: three of them become blocks of `u`.** -/
theorem expose4 {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {F : Finset (Multiset α)} {D : Multiset (Multiset α)} (hF4 : F.card = 4)
    (hFW : ∀ c ∈ F, c ∈ W ∧ c ∉ single A) (hD2 : D.card = 2) (hDF : D.toFinset ⊆ F)
    (hfact : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ D ∨ (G.erase c).sum ∈ D) :
    ∃ K : MultisetPartition W,
      (∃ G1 G2 G3 G4 rest, K.blocks = G1 ::ₘ G2 ::ₘ G3 ::ₘ G4 ::ₘ rest ∧
          A.blocks = (G1 + G2) ::ₘ (G3 + G4) ::ₘ rest) ∧
      (single A).card + 3 ≤ (K.blocks.map Multiset.sum).toFinset.card := by
  have hDc : D.toFinset.card ≤ 2 := (Multiset.toFinset_card_le _).trans hD2.le
  obtain ⟨e, heF, heD⟩ : ∃ e ∈ F, e ∉ D.toFinset := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (show F ⊆ D.toFinset from fun z hz => hc z hz)
    omega
  rw [Multiset.mem_toFinset] at heD
  obtain ⟨heW, heS⟩ := hFW e heF
  have ne0 : e ≠ 0 := h0 e heW
  obtain ⟨G, hG, h2G, heG⟩ := group_of A heW heS
  have hρD : (G.erase e).sum ∈ D := (hfact G hG h2G e heG).resolve_left heD
  set ρ := (G.erase e).sum with hρ
  have hρF : ρ ∈ F := hDF (Multiset.mem_toFinset.mpr hρD)
  have hρe : ρ ≠ e := fun h => heD (h ▸ hρD)
  have hc2 : ((F.erase e).erase ρ).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hρe, hρF⟩),
      Finset.card_erase_of_mem heF, hF4]
  obtain ⟨f1, f2, hf12, hfeq⟩ := Finset.card_eq_two.mp hc2
  have mf1 : f1 ∈ (F.erase e).erase ρ := by rw [hfeq]; simp
  have mf2 : f2 ∈ (F.erase e).erase ρ := by rw [hfeq]; simp
  simp only [Finset.mem_erase] at mf1 mf2
  obtain ⟨f1ρ, f1e, f1F⟩ := mf1
  obtain ⟨f2ρ, f2e, f2F⟩ := mf2
  have hsumG : e + ρ = G.sum := Multiset.sum_erase heG
  have key : ∃ f ∈ F, f ≠ e ∧ f ≠ ρ ∧ f ∉ G := by
    by_contra hc
    push Not at hc
    have g1 := hc f1 f1F f1e f1ρ
    have g2 := hc f2 f2F f2e f2ρ
    obtain ⟨D', hD'⟩ := Multiset.exists_cons_of_mem hρD
    have : D'.card = 1 := by rw [hD', Multiset.card_cons] at hD2; omega
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.mp this
    have s1 := Multiset.sum_erase g1
    have s2 := Multiset.sum_erase g2
    have r1 := hfact G hG h2G f1 g1
    have r2 := hfact G hG h2G f2 g2
    rw [hD'] at r1 r2
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at r1 r2
    have n1 : (G.erase f1).sum ≠ ρ := by
      intro h; apply f1e; rw [← hsumG, h] at s1; exact add_right_cancel s1
    have n2 : (G.erase f2).sum ≠ ρ := by
      intro h; apply f2e; rw [← hsumG, h] at s2; exact add_right_cancel s2
    have g1' : f1 ∈ G.erase e := (Multiset.mem_erase_of_ne f1e).mpr g1
    have g2' : f2 ∈ (G.erase e).erase f1 :=
      (Multiset.mem_erase_of_ne (fun h => hf12 h.symm)).mpr ((Multiset.mem_erase_of_ne f2e).mpr g2)
    obtain ⟨G3, hG3⟩ := Multiset.exists_cons_of_mem g2'
    have e1 : G.erase e = f1 ::ₘ f2 ::ₘ G3 := by rw [← hG3, Multiset.cons_erase g1']
    have eρ : ρ = f1 + f2 + G3.sum := by rw [hρ, e1]; simp [add_assoc]
    have hs3 : G.sum = e + (f1 + f2 + G3.sum) := by rw [← hsumG, eρ]
    rcases r1 with (h1 | h1) | (h1 | h1) <;> rcases r2 with (h2 | h2) | (h2 | h2)
    all_goals first
      | exact f1ρ h1 | exact f2ρ h2 | exact n1 h1 | exact n2 h2
      | exact hf12 (h1.trans h2.symm)
      | skip
    · rw [h2, ← h1, hs3] at s2
      apply ne0; clear * - s2; mcc
    · rw [h1, ← h2, hs3] at s1
      apply ne0; clear * - s1; mcc
    · rw [h1] at s1; rw [h2] at s2
      apply hf12; rw [← s2] at s1; exact add_right_cancel s1
  obtain ⟨f, hfF, hfe, hfρ, hfG⟩ := key
  obtain ⟨hfW, hfS⟩ := hFW f hfF
  obtain ⟨G', hG', h2G', hfG'⟩ := group_of A hfW hfS
  have hGG' : G' ≠ G := fun h => hfG (h ▸ hfG')
  obtain ⟨rest1, hr1⟩ := Multiset.exists_cons_of_mem hG
  obtain ⟨A1, hA1b, sub1, m1⟩ := split_one A hr1 heG h2G
  have hG'r : G' ∈ rest1 := by
    rw [hr1, Multiset.mem_cons] at hG'; exact hG'.resolve_left hGG'
  obtain ⟨rest2, hr2⟩ := Multiset.exists_cons_of_mem hG'r
  have hA1' : A1.blocks = G' ::ₘ ({e} ::ₘ G.erase e ::ₘ rest2) := by
    rw [hA1b, hr2]; mperm
  obtain ⟨K, hKb, sub2, m2⟩ := split_one A1 hA1' hfG' h2G'
  refine ⟨K, ⟨{e}, G.erase e, {f}, G'.erase f, rest2, by rw [hKb]; mperm, ?_⟩, ?_⟩
  · rw [hr1, hr2, Multiset.singleton_add, Multiset.singleton_add, Multiset.cons_erase heG,
      Multiset.cons_erase hfG']
  · have hU := single_sub_sums K
    have mρ : ρ ∈ (K.blocks.map Multiset.sum).toFinset := by
      rw [Multiset.mem_toFinset]
      exact Multiset.mem_map.mpr ⟨G.erase e, by rw [hKb]; simp, rfl⟩
    have k : insert ρ (insert f (insert e (single A))) ⊆ (K.blocks.map Multiset.sum).toFinset := by
      intro g hg
      simp only [Finset.mem_insert] at hg
      rcases hg with rfl | rfl | rfl | hg
      · exact mρ
      · exact hU m2
      · exact hU (sub2 m1)
      · exact hU (sub2 (sub1 hg))
    have n1 : e ∉ single A := heS
    have n2 : f ∉ insert e (single A) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hfe, hfS⟩
    have n3 : ρ ∉ insert f (insert e (single A)) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨fun h => hfρ h.symm, hρe, (hFW ρ hρF).2⟩
    have := Finset.card_le_card k
    rw [Finset.card_insert_of_notMem n3, Finset.card_insert_of_notMem n2,
      Finset.card_insert_of_notMem n1] at this
    omega

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- **Exceptional `A`: the route through `K`, with six different blocks.** -/
theorem good_of_exc (hA : HA α β) (hs6 : 6 ≤ x.blocks.toFinset.card) (A : MultisetPartition x.blocks)
    (ih : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B) (h2 : 2 ≤ exc A)
    {F : Finset (Multiset α)} {D : Multiset (Multiset α)} (hF4 : F.card ≤ 4)
    (hF : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ F)
    (hfact : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ∈ D ∨ (G.erase c).sum ∈ D)
    (hor : F.card ≤ 3 ∨ (D.card = 2 ∧ D.toFinset ⊆ F)) : C.Good A := by
  have hsub : x.blocks.toFinset ⊆ single A ∪ F := by
    intro c hc
    rw [Multiset.mem_toFinset] at hc
    rw [Finset.mem_union]
    by_cases hs : c ∈ single A
    · exact Or.inl hs
    · obtain ⟨G, hG, h2G, hcG⟩ := group_of A hc hs
      exact Or.inr (hF G hG h2G c hcG)
  have hSx : single A ⊆ x.blocks.toFinset := by
    intro c hc
    obtain ⟨G, hG, -, hcG⟩ := mem_single_iff.mp hc
    rw [Multiset.mem_toFinset, ← A.sum_blocks]
    exact mem_sum_of_mem hG hcG
  have hun := Finset.card_union_add_card_inter (single A) F
  have hl := Finset.card_le_card hsub
  by_cases h3 : x.blocks.toFinset.card ≤ (single A).card + 3
  · obtain ⟨K, hform, hcnt⟩ := expose A h2
    have h5 : 5 ≤ (upMap x K).1.blocks.toFinset.card :=
      le_trans (by omega) (Finset.card_le_card (single_sub K K (fun G hG _ => hG)))
    rcases hform with ⟨G1, G2, G3, rest, hK, hAb⟩ | ⟨G1, G2, G3, G4, rest, hK, hAb⟩
    · have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
      exact C.croute_T hA K A hK hAb (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)
    · have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
      exact C.croute_P hA K A hK hAb (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)
  · have hF4' : F.card = 4 := by omega
    have hint : (single A ∩ F).card = 0 := by omega
    have heq : x.blocks.toFinset = single A ∪ F :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hFW : ∀ c ∈ F, c ∈ x.blocks ∧ c ∉ single A := by
      intro c hc
      refine ⟨?_, fun hs => ?_⟩
      · rw [← Multiset.mem_toFinset, heq]; exact Finset.mem_union_right _ hc
      · have : c ∈ single A ∩ F := Finset.mem_inter.mpr ⟨hs, hc⟩
        rw [Finset.card_eq_zero.mp hint] at this; simp at this
    obtain ⟨hD2, hDF⟩ := hor.resolve_left (by omega)
    obtain ⟨K, ⟨G1, G2, G3, G4, rest, hK, hAb⟩, hcnt⟩ :=
      expose4 x.blocks_ne_zero A hF4' hFW hD2 hDF hfact
    have h5 : 5 ≤ (upMap x K).1.blocks.toFinset.card := by rw [upMap_blocks]; omega
    have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
    exact C.croute_P hA K A hK hAb (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)

end TB

end mb14

end OMA.S_oeis_a369713

-- ===== part MC1 =====
/-!
# Repeated blocks, (B) part 15: the lower-cover lemma, strong form

For each split `G = P + Q` of a group of `A`, `Y + [t₁, t₂, ΣP + ΣQ] = M + [t₁ + t₂, ΣP, ΣQ]`.
With `|Y - M| = 2`, `Y - M = [u, v]`, `M - Y = [p, q]`: every split has `{ΣP, ΣQ} = {u, v}`, or
`ΣG ∈ {p, q}` and one side in `{u, v}` (`split_two`). With `|Y - M| = 3`: `Y - M = [t₁+t₂, ΣP, ΣQ]`
and `M - Y = [t₁, t₂, ΣG]` (`split_three`).
-/

namespace OMA.S_oeis_a369713

open OMA.S_oeis_a369713.MBtac

set_option Elab.async false

section mc1

variable {α : Type*} [DecidableEq α]

theorem inter_split {γ : Type*} [DecidableEq γ] (X Z : Multiset γ) :
    X - (X - Z) = Z - (Z - X) := by
  ext v; simp only [Multiset.count_sub]; omega

theorem eq_cons_sub {γ : Type*} [DecidableEq γ] {X Z : Multiset γ} {w : γ}
    (h : X - (X - Z) = {w}) : X = w ::ₘ (X - Z) := by
  ext v
  have := congrArg (Multiset.count v) h
  simp only [Multiset.count_sub, Multiset.count_singleton] at this
  simp only [Multiset.count_cons, Multiset.count_sub]
  split_ifs at this ⊢ <;> omega

/-- The one common entry of the two sides of a split equation with `|Y - M| = 2`. -/
theorem split_common {Y M X Z : Multiset (Multiset α)} (E : Y + Z = M + X)
    (hX : X.card = 3) (h2 : (Y - M).card = 2) :
    ∃ w, X = w ::ₘ (Y - M) ∧ Z = w ::ₘ (M - Y) := by
  have e1 := tsub_of_add_eq E
  have e2 := tsub_of_add_eq E.symm
  have hle : X - Z ≤ X := Multiset.sub_le_self _ _
  have hc : (X - (X - Z)).card = 1 := by
    rw [Multiset.card_sub hle, hX, ← e1, h2]
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hc
  refine ⟨w, ?_, ?_⟩
  · rw [e1]; exact eq_cons_sub hw
  · rw [e2]; rw [inter_split] at hw; exact eq_cons_sub hw

theorem pr_swap {γ : Type*} (u a : γ) : (u ::ₘ {a} : Multiset γ) = a ::ₘ {u} := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_comm]

theorem pair_eqM {a b u v : Multiset α} (h : a ::ₘ ({b} : Multiset (Multiset α)) = u ::ₘ {v}) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have ha : a ∈ u ::ₘ ({v} : Multiset (Multiset α)) := by rw [← h]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    have := (Multiset.cons_inj_right a).mp h
    simpa using this
  · right; refine ⟨rfl, ?_⟩
    have h' : a ::ₘ ({b} : Multiset (Multiset α)) = a ::ₘ {u} := by
      rw [h, pr_swap]
    have := (Multiset.cons_inj_right a).mp h'
    simpa using this

theorem lcs_two {Y M : Multiset (Multiset α)} {t1 t2 a b u v p q : Multiset α}
    (E : Y + (t1 ::ₘ t2 ::ₘ {a + b}) = M + ((t1 + t2) ::ₘ a ::ₘ {b}))
    (ha : a ≠ 0) (hb : b ≠ 0) (hYM : Y - M = u ::ₘ {v}) (hMY : M - Y = p ::ₘ {q}) :
    ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∨
      ((a + b = p ∨ a + b = q) ∧ (a = u ∨ a = v ∨ b = u ∨ b = v)) := by
  obtain ⟨w, hX, hZ⟩ := split_common E (by simp) (by rw [hYM]; simp)
  rw [hYM] at hX
  rw [hMY] at hZ
  have hw : w ∈ (t1 + t2) ::ₘ a ::ₘ ({b} : Multiset (Multiset α)) := by rw [hX]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hw
  rcases hw with h | h | h <;> rw [h] at hX hZ
  · left
    exact pair_eqM ((Multiset.cons_inj_right _).mp hX)
  · right
    have nab : a + b ≠ a := ne_add_left'' hb
    have m1 : a + b ∈ a ::ₘ p ::ₘ ({q} : Multiset (Multiset α)) := by rw [← hZ]; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton, nab, false_or] at m1
    refine ⟨m1, ?_⟩
    rw [Multiset.cons_swap] at hX
    have h' := (Multiset.cons_inj_right _).mp hX
    have m2 : b ∈ u ::ₘ ({v} : Multiset (Multiset α)) := by rw [← h']; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at m2
    tauto
  · right
    have nab : a + b ≠ b := by rw [add_comm]; exact ne_add_left'' ha
    have m1 : a + b ∈ b ::ₘ p ::ₘ ({q} : Multiset (Multiset α)) := by rw [← hZ]; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton, nab, false_or] at m1
    refine ⟨m1, ?_⟩
    have hX' : b ::ₘ (t1 + t2) ::ₘ ({a} : Multiset (Multiset α)) = b ::ₘ u ::ₘ {v} := by
      rw [← hX, Multiset.cons_swap, pr_swap]
    have h' := (Multiset.cons_inj_right _).mp hX'
    have m2 : a ∈ u ::ₘ ({v} : Multiset (Multiset α)) := by rw [← h']; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at m2
    tauto

theorem lcs_three {Y M X Z : Multiset (Multiset α)} (E : Y + Z = M + X)
    (hX : X.card = 3) (hZ : Z.card = 3) (h3 : (Y - M).card = 3) (h3' : (M - Y).card = 3) :
    Y - M = X ∧ M - Y = Z := by
  have e1 := tsub_of_add_eq E
  have e2 := tsub_of_add_eq E.symm
  refine ⟨?_, ?_⟩
  · rw [e1]; exact Multiset.eq_of_le_of_card_le (Multiset.sub_le_self _ _) (by rw [hX, ← e1, h3])
  · rw [e2]; exact Multiset.eq_of_le_of_card_le (Multiset.sub_le_self _ _) (by rw [hZ, ← e2, h3'])

theorem pair_sum {a b u v : Multiset α} (h : a ::ₘ ({b} : Multiset (Multiset α)) = u ::ₘ {v}) :
    a + b = u + v := by
  have := congrArg Multiset.sum h; simpa using this

/-- With `|Y - M| = 3`, two splits give the same group sum and the same `t₁ + t₂`. -/
theorem three_same {Y M : Multiset (Multiset α)} {t1 t2 c r t1' t2' c' r' : Multiset α}
    (hc : c ≠ 0) (hr : r ≠ 0)
    (A1 : Y - M = (t1 + t2) ::ₘ c ::ₘ {r}) (B1 : M - Y = t1 ::ₘ t2 ::ₘ {c + r})
    (A2 : Y - M = (t1' + t2') ::ₘ c' ::ₘ {r'}) (B2 : M - Y = t1' ::ₘ t2' ::ₘ {c' + r'}) :
    c + r = c' + r' ∧ t1 + t2 = t1' + t2' := by
  have hB : t1 ::ₘ t2 ::ₘ ({c + r} : Multiset (Multiset α)) = t1' ::ₘ t2' ::ₘ {c' + r'} := by
    rw [← B1, B2]
  have hA : (t1 + t2) ::ₘ c ::ₘ ({r} : Multiset (Multiset α)) = (t1' + t2') ::ₘ c' ::ₘ {r'} := by
    rw [← A1, A2]
  have m : c' + r' ∈ t1 ::ₘ t2 ::ₘ ({c + r} : Multiset (Multiset α)) := by rw [hB]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at m
  have other : ∀ z w : Multiset α, c' + r' = z →
      (t1 ::ₘ t2 ::ₘ ({c + r} : Multiset (Multiset α)) = z ::ₘ w ::ₘ {c + r}) → c + r = c' + r' := by
    intro z w hz hzw
    by_contra hne
    have h2 : z ::ₘ w ::ₘ ({c + r} : Multiset (Multiset α)) = z ::ₘ t1' ::ₘ {t2'} := by
      rw [← hzw, hB, ← hz]; mperm
    have e := pair_sum ((Multiset.cons_inj_right _).mp h2)
    have mm : t1' + t2' ∈ (t1 + t2) ::ₘ c ::ₘ ({r} : Multiset (Multiset α)) := by rw [hA]; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at mm
    have st : t1 + t2 = z + w := pair_sum (by
      have := hzw; rw [show t1 ::ₘ t2 ::ₘ ({c + r} : Multiset (Multiset α)) =
        (c + r) ::ₘ t1 ::ₘ {t2} by mperm, show z ::ₘ w ::ₘ ({c + r} : Multiset (Multiset α)) =
        (c + r) ::ₘ z ::ₘ {w} by mperm] at this
      exact (Multiset.cons_inj_right _).mp this)
    rcases mm with mm | mm | mm
    · rw [← e, st] at mm
      exact hne ((add_left_cancel (mm.trans (add_comm z w))).trans hz.symm)
    · rw [← e] at mm; apply hr; mcc
    · rw [← e] at mm; apply hc; mcc
  have key : c + r = c' + r' := by
    rcases m with m | m | m
    · exact other t1 t2 m rfl
    · exact other t2 t1 m (by mperm)
    · exact m.symm
  refine ⟨key, ?_⟩
  rw [← key] at hB
  have h2 : (c + r) ::ₘ t1 ::ₘ ({t2} : Multiset (Multiset α)) = (c + r) ::ₘ t1' ::ₘ {t2'} := by
    rw [show (c + r) ::ₘ t1 ::ₘ ({t2} : Multiset (Multiset α)) = t1 ::ₘ t2 ::ₘ {c + r} by mperm, hB]
    mperm
  exact pair_sum ((Multiset.cons_inj_right _).mp h2)

/-- **Lower-cover lemma, strong form.** Either the blocks in groups with at least two members take
at most two values, or there are `u, v, p, q` with `u + v = p + q`, `p, q` group sums, `u, v ∉ {p, q}`,
and every split `G = P + Q` has `{ΣP, ΣQ} = {u, v}`, or `ΣG ∈ {p, q}` and one side in `{u, v}`. -/
theorem lc_C {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    (Y : Multiset (Multiset α))
    (hY : ∀ B : MultisetPartition W, B ⋖ A → ∃ t1 t2 R, B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧
      Y = (t1 + t2) ::ₘ R)
    (hcard : Y.card = A.blocks.card) (hsum : Y.sum = W.sum)
    (hne : Y ≠ A.blocks.map Multiset.sum) :
    (∃ y1 y2 : Multiset α, ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c = y1 ∨ c = y2) ∨
    (∃ u v p q : Multiset α, u + v = p + q ∧ p ∈ A.blocks.map Multiset.sum ∧
      q ∈ A.blocks.map Multiset.sum ∧ u ≠ p ∧ u ≠ q ∧ v ≠ p ∧ v ≠ q ∧
      ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
        ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
        ((G.sum = p ∨ G.sum = q) ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v))) := by
  set M := A.blocks.map Multiset.sum with hM
  have hid := sub_swap_id Y M
  have hcm : (M - Y).card = (Y - M).card := by
    have := congrArg Multiset.card hid
    simp only [Multiset.card_add] at this
    have : M.card = Y.card := by rw [hM, Multiset.card_map, hcard]
    omega
  have hsm : (M - Y).sum = (Y - M).sum := by
    have := congrArg Multiset.sum hid
    simp only [Multiset.sum_add] at this
    have e : M.sum = Y.sum := by rw [hM, sum_map_sum, A.sum_blocks, hsum]
    rw [e] at this
    exact add_left_cancel this
  have hdis : ∀ z, z ∈ Y - M → z ∈ M - Y → False := by
    intro z h1 h2
    rw [← Multiset.count_pos, Multiset.count_sub] at h1 h2
    omega
  have spl : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      P.sum ≠ 0 ∧ Q.sum ≠ 0 ∧ ∃ t1 t2 : Multiset α,
        Y + (t1 ::ₘ t2 ::ₘ {P.sum + Q.sum}) = M + ((t1 + t2) ::ₘ P.sum ::ₘ {Q.sum}) := by
    intro G hG P Q hP hQ hPQ
    have inW : ∀ c ∈ G, c ∈ W := fun c hc => by rw [← A.sum_blocks]; exact mem_sum_of_mem hG hc
    have iP : ∀ B ∈ P, B ≠ 0 := fun B hB => h0 B (inW B (by rw [hPQ]; exact Multiset.mem_add.mpr (Or.inl hB)))
    have iQ : ∀ B ∈ Q, B ≠ 0 := fun B hB => h0 B (inW B (by rw [hPQ]; exact Multiset.mem_add.mpr (Or.inr hB)))
    refine ⟨sum_ne_zero_of_ne_zero iP hP, sum_ne_zero_of_ne_zero iQ hQ, ?_⟩
    obtain ⟨t1, t2, R, -, E⟩ := split_eq A Y hY hG hP hQ hPQ
    exact ⟨t1, t2, E⟩
  have spl1 : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c ≠ 0 ∧ (G.erase c).sum ≠ 0 ∧
      c + (G.erase c).sum = G.sum ∧ ∃ t1 t2 : Multiset α,
        Y + (t1 ::ₘ t2 ::ₘ {c + (G.erase c).sum}) = M + ((t1 + t2) ::ₘ c ::ₘ {(G.erase c).sum}) := by
    intro G hG h2 c hc
    have hQ : G.erase c ≠ 0 := by
      intro h; have := Multiset.card_erase_add_one hc; rw [h] at this; simp at this; omega
    have hPQ : G = {c} + G.erase c := by rw [Multiset.singleton_add, Multiset.cons_erase hc]
    obtain ⟨n1, n2, t1, t2, E⟩ := spl G hG {c} (G.erase c) (by simp) hQ hPQ
    simp only [Multiset.sum_singleton] at n1 E
    exact ⟨n1, n2, Multiset.sum_erase hc, t1, t2, E⟩
  by_cases hex : ∃ G ∈ A.blocks, 2 ≤ G.card
  swap
  · push Not at hex
    exact Or.inl ⟨0, 0, fun G hG h2 => absurd (hex G hG) (by omega)⟩
  obtain ⟨G0, hG0, h20⟩ := hex
  obtain ⟨c0, hc0⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G0.card by omega)
  obtain ⟨-, -, -, t1, t2, E0⟩ := spl1 G0 hG0 h20 c0 hc0
  have hle3 := (split_D3 E0).1
  rcases (show (Y - M).card = 0 ∨ (Y - M).card = 1 ∨ (Y - M).card = 2 ∨ (Y - M).card = 3 by
    omega) with k | k | k | k
  · exfalso; apply hne
    have a1 : Y - M = 0 := Multiset.card_eq_zero.mp k
    have a2 : M - Y = 0 := Multiset.card_eq_zero.mp (hcm.trans k)
    exact le_antisymm (tsub_eq_zero_iff_le.mp a1) (tsub_eq_zero_iff_le.mp a2)
  · exfalso
    obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp k
    obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp (hcm.trans k)
    have e : p = r := by have := hsm; rw [hp, hr] at this; simpa using this
    exact hdis r (by rw [hr]; simp) (by rw [hp, e]; simp)
  · right
    obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.mp k
    obtain ⟨p, q, hpq⟩ := Multiset.card_eq_two.mp (hcm.trans k)
    have hs : u + v = p + q := by
      have := hsm; rw [hpq, huv] at this; simpa using this.symm
    have mY : ∀ z, z ∈ M - Y → z ∈ M := fun z hz => Multiset.mem_of_le (Multiset.sub_le_self _ _) hz
    have inU : u ∈ Y - M := by rw [huv]; simp
    have inV : v ∈ Y - M := by rw [huv]; simp
    have inP : p ∈ M - Y := by rw [hpq]; simp
    have inQ : q ∈ M - Y := by rw [hpq]; simp
    refine ⟨u, v, p, q, hs, mY p inP, mY q inQ, fun h => hdis u inU (h ▸ inP),
      fun h => hdis u inU (h ▸ inQ), fun h => hdis v inV (h ▸ inP), fun h => hdis v inV (h ▸ inQ),
      fun G hG P Q hP hQ hPQ => ?_⟩
    obtain ⟨nP, nQ, t1, t2, E⟩ := spl G hG P Q hP hQ hPQ
    have hGs : G.sum = P.sum + Q.sum := by rw [hPQ, Multiset.sum_add]
    rw [hGs]
    simp only [Multiset.insert_eq_cons] at huv hpq
    exact lcs_two E nP nQ huv hpq
  · left
    have h3' : (M - Y).card = 3 := hcm.trans k
    have dat : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, ∃ t1 t2 : Multiset α, c ≠ 0 ∧
        (G.erase c).sum ≠ 0 ∧ Y - M = (t1 + t2) ::ₘ c ::ₘ {(G.erase c).sum} ∧
        M - Y = t1 ::ₘ t2 ::ₘ {c + (G.erase c).sum} := by
      intro G hG h2 c hc
      obtain ⟨n1, n2, -, t1, t2, E⟩ := spl1 G hG h2 c hc
      obtain ⟨e1, e2⟩ := lcs_three E (by simp) (by simp) k h3'
      exact ⟨t1, t2, n1, n2, e1, e2⟩
    obtain ⟨s1, s2, n1, n2, A0, B0⟩ := dat G0 hG0 h20 c0 hc0
    refine ⟨c0, (G0.erase c0).sum, fun G hG h2 c hc => ?_⟩
    obtain ⟨s1', s2', -, -, A1, B1⟩ := dat G hG h2 c hc
    obtain ⟨-, et⟩ := three_same n1 n2 A0 B0 A1 B1
    have h : (s1 + s2) ::ₘ c0 ::ₘ ({(G0.erase c0).sum} : Multiset (Multiset α)) =
        (s1 + s2) ::ₘ c ::ₘ {(G.erase c).sum} := by rw [← A0, A1, et]
    rcases pair_eqM ((Multiset.cons_inj_right _).mp h) with ⟨e, -⟩ | ⟨-, e⟩
    · exact Or.inl e.symm
    · exact Or.inr e.symm

end mc1

end OMA.S_oeis_a369713

-- ===== part MC2 =====
/-!
# Repeated blocks, (B) part 16: two members taken out of two groups

`two_out`: from two different groups `G₁`, `G₂` of `A`, take out `t₁ ∈ G₁` and `t₂ ∈ G₂`. The new
partition `K` has the values `t₁`, `Σ(G₁ - t₁)`, `t₂`, `Σ(G₂ - t₂)`, the sums of the other groups,
and all one-member values of `A`.
-/

namespace OMA.S_oeis_a369713

open OMA.S_oeis_a369713.MBtac

set_option Elab.async false

section mc2

variable {α : Type*} [DecidableEq α]

/-- The values of `K` after taking `t₁` out of `G₁` and `t₂` out of `G₂`. -/
def outVals {W : Multiset (Multiset α)} (A : MultisetPartition W) (G1 G2 : Multiset (Multiset α))
    (rest : Multiset (Multiset (Multiset α))) (t1 t2 : Multiset α) : Finset (Multiset α) :=
  insert t1 (insert (G1.erase t1).sum (insert t2 (insert (G2.erase t2).sum
    (single A ∪ (rest.map Multiset.sum).toFinset))))

theorem two_out {W : Multiset (Multiset α)} (A : MultisetPartition W) {G1 G2 : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))} (hA : A.blocks = G1 ::ₘ G2 ::ₘ rest)
    {t1 t2 : Multiset α} (h1 : t1 ∈ G1) (h2 : t2 ∈ G2) (c1 : 2 ≤ G1.card) (c2 : 2 ≤ G2.card) :
    ∃ K : MultisetPartition W,
      K.blocks = {t1} ::ₘ G1.erase t1 ::ₘ {t2} ::ₘ G2.erase t2 ::ₘ rest ∧
      A.blocks = ({t1} + G1.erase t1) ::ₘ ({t2} + G2.erase t2) ::ₘ rest ∧
      outVals A G1 G2 rest t1 t2 ⊆ (K.blocks.map Multiset.sum).toFinset := by
  have e1 : {t1} + G1.erase t1 = G1 := by rw [Multiset.singleton_add, Multiset.cons_erase h1]
  have e2 : {t2} + G2.erase t2 = G2 := by rw [Multiset.singleton_add, Multiset.cons_erase h2]
  have hs : ({t1} ::ₘ G1.erase t1 ::ₘ {t2} ::ₘ G2.erase t2 ::ₘ rest).sum = W := by
    rw [← A.sum_blocks, hA]
    simp only [Multiset.sum_cons, ← add_assoc, Multiset.singleton_add, Multiset.cons_erase h1,
      Multiset.cons_erase h2]
  have ne1 : G1.erase t1 ≠ 0 := by
    intro h; have := Multiset.card_erase_of_mem h1; rw [h] at this; simp at this; omega
  have ne2 : G2.erase t2 ≠ 0 := by
    intro h; have := Multiset.card_erase_of_mem h2; rw [h] at this; simp at this; omega
  have hn : ∀ H ∈ ({t1} ::ₘ G1.erase t1 ::ₘ {t2} ::ₘ G2.erase t2 ::ₘ rest), H ≠ 0 := by
    intro H hH
    simp only [Multiset.mem_cons] at hH
    rcases hH with rfl | rfl | rfl | rfl | hH
    · simp
    · exact ne1
    · simp
    · exact ne2
    · exact A.blocks_ne_zero H (by rw [hA]; simp [hH])
  refine ⟨mkP _ hs hn, rfl, by rw [e1, e2, hA], ?_⟩
  intro c hc
  simp only [mkP, Multiset.mem_toFinset, Multiset.map_cons, Multiset.mem_cons, Multiset.sum_singleton]
  simp only [outVals, Finset.mem_insert, Finset.mem_union, Multiset.mem_toFinset] at hc
  rcases hc with rfl | rfl | rfl | rfl | hc | hc
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; left; rfl
  · obtain ⟨H, hH, h1H, hcH⟩ := mem_single_iff.mp hc
    rw [hA, Multiset.mem_cons, Multiset.mem_cons] at hH
    rcases hH with rfl | rfl | hH
    · omega
    · omega
    · obtain ⟨c', rfl⟩ := Multiset.card_eq_one.mp h1H
      rw [Multiset.mem_singleton] at hcH
      right; right; right; right
      exact Multiset.mem_map.mpr ⟨{c'}, hH, by simp [hcH]⟩
  · right; right; right; right; exact hc

/-- Two different groups give a decomposition of the groups. -/
theorem decompB2 {W : Multiset (Multiset α)} (A : MultisetPartition W) {G1 G2 : Multiset (Multiset α)}
    (h1 : G1 ∈ A.blocks) (h2 : G2 ∈ A.blocks) (hne : G1 ≠ G2) :
    ∃ rest, A.blocks = G1 ::ₘ G2 ::ₘ rest := by
  obtain ⟨r1, hr1⟩ := Multiset.exists_cons_of_mem h1
  have : G2 ∈ r1 := by rw [hr1, Multiset.mem_cons] at h2; exact h2.resolve_left (Ne.symm hne)
  obtain ⟨r2, hr2⟩ := Multiset.exists_cons_of_mem this
  exact ⟨r2, by rw [hr1, hr2]⟩

theorem mem_rest {W : Multiset (Multiset α)} {A : MultisetPartition W} {G1 G2 G : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))} (hA : A.blocks = G1 ::ₘ G2 ::ₘ rest)
    (h : G ∈ A.blocks) (n1 : G ≠ G1) (n2 : G ≠ G2) : G ∈ rest := by
  rw [hA, Multiset.mem_cons, Multiset.mem_cons] at h; tauto

/-- The members of `F'` covered by the values of `K` give all the different blocks. -/
theorem cover_card {W : Multiset (Multiset α)} (A : MultisetPartition W) {Z : Finset (Multiset α)}
    (hS : single A ⊆ Z) (hc : ∀ c ∈ W, c ∉ single A → c ∈ Z) : W.toFinset.card ≤ Z.card := by
  apply Finset.card_le_card
  intro c hc'
  rw [Multiset.mem_toFinset] at hc'
  by_cases h : c ∈ single A
  · exact hS h
  · exact hc c hc' h

theorem single_out {W : Multiset (Multiset α)} (A : MultisetPartition W) (G1 G2 : Multiset (Multiset α))
    (rest : Multiset (Multiset (Multiset α))) (t1 t2 : Multiset α) :
    single A ⊆ outVals A G1 G2 rest t1 t2 := by
  intro c hc; simp [outVals, hc]

end mc2

end OMA.S_oeis_a369713

-- ===== part MC3 =====
/-!
# Repeated blocks, (B) part 17: the path case

With `u + v = σ₀ + σ₁`, `σ₁` a one-member value, and every split of a group either `{u, v}` or
of a group with sum `σ₀` with one side in `{u, v}`: two members taken out of two different groups
give all the different blocks (`path_core`).
-/

namespace OMA.S_oeis_a369713

open OMA.S_oeis_a369713.MBtac

set_option Elab.async false

section mc3

variable {α : Type*} [DecidableEq α]

/-- Two members taken out of two different groups whose values reach `n`. -/
def Out {W : Multiset (Multiset α)} (A : MultisetPartition W) (n : ℕ) : Prop :=
  ∃ G1 G2 rest t1 t2, A.blocks = G1 ::ₘ G2 ::ₘ rest ∧ t1 ∈ G1 ∧ t2 ∈ G2 ∧ 2 ≤ G1.card ∧
    2 ≤ G2.card ∧ n ≤ (outVals A G1 G2 rest t1 t2).card

theorem out_of4 {W : Multiset (Multiset α)} (A : MultisetPartition W) {G1 G2 : Multiset (Multiset α)}
    (h1 : G1 ∈ A.blocks) (h2 : G2 ∈ A.blocks) (hne : G1 ≠ G2) (c1 : 2 ≤ G1.card) (c2 : 2 ≤ G2.card)
    {t1 t2 : Multiset α} (m1 : t1 ∈ G1) (m2 : t2 ∈ G2)
    (hc : ∀ c ∈ W, c ∉ single A →
      c = t1 ∨ c = (G1.erase t1).sum ∨ c = t2 ∨ c = (G2.erase t2).sum) :
    Out A W.toFinset.card := by
  obtain ⟨rest, hA⟩ := decompB2 A h1 h2 hne
  refine ⟨G1, G2, rest, t1, t2, hA, m1, m2, c1, c2, cover_card A (single_out A _ _ _ _ _) ?_⟩
  intro c hc' hs
  rcases hc c hc' hs with rfl | rfl | rfl | rfl <;> simp [outVals]

theorem erase_ne_zero {G : Multiset (Multiset α)} {t : Multiset α} (ht : t ∈ G) (h2 : 2 ≤ G.card) :
    G.erase t ≠ 0 := by
  intro h; have := Multiset.card_erase_of_mem ht; rw [h] at this; simp at this; omega

theorem rsum_ne_zero {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {G : Multiset (Multiset α)} (hG : G ∈ A.blocks) {t : Multiset α} (ht : t ∈ G) (h2 : 2 ≤ G.card) :
    (G.erase t).sum ≠ 0 :=
  sum_ne_zero_of_ne_zero (fun B hB => h0 B (by
    rw [← A.sum_blocks]; exact mem_sum_of_mem hG (Multiset.mem_of_mem_erase hB))) (erase_ne_zero ht h2)

theorem elem_ne_zero {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {G : Multiset (Multiset α)} (hG : G ∈ A.blocks) {t : Multiset α} (ht : t ∈ G) : t ≠ 0 :=
  h0 t (by rw [← A.sum_blocks]; exact mem_sum_of_mem hG ht)

theorem card_lt_of_add {a b : Multiset α} (hb : b ≠ 0) : Multiset.card a < Multiset.card (a + b) := by
  rw [Multiset.card_add]; have := Multiset.card_pos.mpr hb; omega

/-- **The path case.** -/
theorem path_core {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {u v σ0 σ1 : Multiset α} (hs : u + v = σ0 + σ1) (hσ1 : σ1 ∈ single A)
    (hfact : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
      (G.sum = σ0 ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)))
    (hF3 : (single A).card + 3 ≤ W.toFinset.card) : Out A W.toFinset.card := by
  -- one-member splits
  have f0 : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G,
      ((t = u ∧ (G.erase t).sum = v) ∨ (t = v ∧ (G.erase t).sum = u)) ∨
      (t + (G.erase t).sum = σ0 ∧
        (t = u ∨ t = v ∨ (G.erase t).sum = u ∨ (G.erase t).sum = v)) := by
    intro G hG h2 t ht
    have hPQ : G = {t} + G.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
    have := hfact G hG {t} (G.erase t) (by simp) (erase_ne_zero ht h2) hPQ
    rw [Multiset.sum_erase ht] at *
    simpa using this
  have f1 : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → t ≠ v →
      t + (G.erase t).sum = σ0 ∧ ((G.erase t).sum = u ∨ (G.erase t).sum = v) := by
    intro G hG h2 t ht nu nv
    rcases f0 G hG h2 t ht with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h1, h | h | h | h⟩
    · exact absurd h nu
    · exact absurd h nv
    · exact absurd h nu
    · exact absurd h nv
    · exact ⟨h1, Or.inl h⟩
    · exact ⟨h1, Or.inr h⟩
  -- a member of `F'` outside `{u, v}`
  have hx : ∃ x ∈ W, x ∉ single A ∧ x ≠ u ∧ x ≠ v := by
    by_contra hc
    push Not at hc
    have k : W.toFinset ⊆ single A ∪ {u, v} := by
      intro c hc'
      rw [Multiset.mem_toFinset] at hc'
      by_cases h : c ∈ single A
      · exact Finset.mem_union_left _ h
      · by_cases hu : c = u
        · simp [hu]
        · have := hc c hc' h hu; simp [this]
    have := (Finset.card_le_card k).trans (Finset.card_union_le _ _)
    have := Finset.card_le_two (a := u) (b := v)
    omega
  obtain ⟨x, xW, xS, xu, xv⟩ := hx
  obtain ⟨Gx, hGx, h2x, mx⟩ := group_of A xW xS
  obtain ⟨ex, rxU⟩ := f1 Gx hGx h2x x mx xu xv
  set rx := (Gx.erase x).sum with hrx
  have nx : x ≠ 0 := elem_ne_zero h0 A hGx mx
  by_cases hy : ∃ y ∈ W, y ∉ single A ∧ y ≠ u ∧ y ≠ v ∧ y ≠ x
  · -- case A
    obtain ⟨y, yW, yS, yu, yv, yx⟩ := hy
    have ny : y ≠ 0 := h0 y yW
    -- the residuals of `y` are the member of `{u, v}` other than `rx`
    have ryx : ∀ G ∈ A.blocks, 2 ≤ G.card → y ∈ G →
        (G.erase y).sum ≠ rx ∧ ((G.erase y).sum = u ∨ (G.erase y).sum = v) := by
      intro G hG h2 my
      obtain ⟨e, h⟩ := f1 G hG h2 y my yu yv
      refine ⟨fun h' => yx ?_, h⟩
      rw [h'] at e; rw [← ex] at e; exact add_right_cancel e
    by_cases hyG : y ∈ Gx
    · exfalso
      have myx : y ∈ Gx.erase x := (Multiset.mem_erase_of_ne yx).mpr hyG
      set R := (Gx.erase x).erase y with hR
      have eG : Gx = (x ::ₘ {y}) + R := by
        rw [hR, ← Multiset.singleton_add, add_assoc, Multiset.singleton_add,
          Multiset.singleton_add, Multiset.cons_erase myx, Multiset.cons_erase mx]
      have e1 : rx = y + R.sum := by
        rw [hrx, ← Multiset.sum_cons, Multiset.cons_erase myx]
      obtain ⟨ryn, ryU⟩ := ryx Gx hGx h2x hyG
      have e2 : (Gx.erase y).sum = x + R.sum := by
        have : Gx.erase y = x ::ₘ R := by
          rw [eG]; simp [yx.symm]
        rw [this, Multiset.sum_cons]
      set ry := (Gx.erase y).sum with hry
      have inU : ∀ z, (z = u ∨ z = v) → z = rx ∨ z = ry := by
        intro z hz
        rcases hz with rfl | rfl <;> rcases rxU with h | h <;> rcases ryU with h' | h'
        all_goals first
          | exact Or.inl h.symm | exact Or.inr h'.symm | exact absurd (h'.trans h.symm) ryn
      have sU : rx + ry = u + v := by
        rcases rxU with h | h <;> rcases ryU with h' | h'
        all_goals first
          | exact absurd (h'.trans h.symm) ryn | (rw [h, h']; done) | rw [h, h', add_comm]
      have hR0 : R ≠ 0 := by
        intro h; rw [h] at e1; simp at e1; rw [e1] at rxU; rcases rxU with h | h
        · exact yu h
        · exact yv h
      have k : (x + rx) + R.sum = (x + rx) + σ1 := by
        calc (x + rx) + R.sum = rx + (x + R.sum) := by abel
          _ = u + v := by rw [← e2, sU]
          _ = σ0 + σ1 := hs
          _ = (x + rx) + σ1 := by rw [ex]
      have hσ := add_left_cancel k
      have hU : (x + y = u ∨ x + y = v) ∨ (R.sum = u ∨ R.sum = v) := by
        have := hfact Gx hGx (x ::ₘ {y}) R (by simp) hR0 eG
        simp only [Multiset.sum_cons, Multiset.sum_singleton] at this
        tauto
      rcases hU with hU | hU
      · rcases inU _ hU with h | h
        · rw [e1, add_comm y] at h
          have := add_right_cancel h
          exact xS (by rw [this, hσ]; exact hσ1)
        · rw [e2] at h
          have := add_left_cancel h
          exact yS (by rw [this, hσ]; exact hσ1)
      · rcases inU _ hU with h | h
        · rw [e1] at h; apply ny; mcc
        · rw [e2] at h; apply nx; mcc
    · obtain ⟨Gy, hGy, h2y, my⟩ := group_of A yW yS
      have hne : Gx ≠ Gy := fun h => hyG (h ▸ my)
      obtain ⟨ryn, ryU⟩ := ryx Gy hGy h2y my
      apply out_of4 A hGx hGy hne h2x h2y mx my
      intro c cW cS
      by_cases cu : c = u
      · subst cu; rcases rxU with h | h <;> rcases ryU with h' | h'
        · exact absurd (h'.trans h.symm) ryn
        · right; left; exact h.symm
        · right; right; right; exact h'.symm
        · exact absurd (h'.trans h.symm) ryn
      by_cases cv : c = v
      · subst cv; rcases rxU with h | h <;> rcases ryU with h' | h'
        · exact absurd (h'.trans h.symm) ryn
        · right; right; right; exact h'.symm
        · right; left; exact h.symm
        · exact absurd (h'.trans h.symm) ryn
      obtain ⟨Gc, hGc, h2c, mc⟩ := group_of A cW cS
      obtain ⟨ec, rcU⟩ := f1 Gc hGc h2c c mc cu cv
      have : (Gc.erase c).sum = rx ∨ (Gc.erase c).sum = (Gy.erase y).sum := by
        rcases rcU with h | h <;> rcases rxU with h' | h' <;> rcases ryU with h'' | h''
        all_goals first
          | exact Or.inl (h.trans h'.symm) | exact Or.inr (h.trans h''.symm)
          | exact absurd (h''.trans h'.symm) ryn
      rcases this with h | h
      · left; rw [h, ← ex] at ec; exact add_right_cancel ec
      · right; right; left
        obtain ⟨e, -⟩ := f1 Gy hGy h2y y my yu yv
        rw [h, ← e] at ec; exact add_right_cancel ec
  · push Not at hy
    have hy' : ∀ c ∈ W, c ∉ single A → c = u ∨ c = v ∨ c = x := by
      intro c cW cS
      by_cases cu : c = u
      · exact Or.inl cu
      by_cases cv : c = v
      · exact Or.inr (Or.inl cv)
      exact Or.inr (Or.inr (hy c cW cS cu cv))
    have cnt : ∀ a b : Multiset α, (∀ c ∈ W, c ∉ single A → c = a ∨ c = b) → False := by
      intro a b h
      have k : W.toFinset ⊆ single A ∪ {a, b} := by
        intro c hc'
        rw [Multiset.mem_toFinset] at hc'
        by_cases hS : c ∈ single A
        · exact Finset.mem_union_left _ hS
        · rcases h c hc' hS with rfl | rfl <;> simp
      have := (Finset.card_le_card k).trans (Finset.card_union_le _ _)
      have := Finset.card_le_two (a := a) (b := b)
      omega
    have uF : u ∈ W ∧ u ∉ single A := by
      by_contra hu
      apply cnt x v
      intro c cW cS
      rcases hy' c cW cS with rfl | h | h
      · exact absurd ⟨cW, cS⟩ hu
      · exact Or.inr h
      · exact Or.inl h
    have vF : v ∈ W ∧ v ∉ single A := by
      by_contra hv
      apply cnt x u
      intro c cW cS
      rcases hy' c cW cS with h | rfl | h
      · exact Or.inr h
      · exact absurd ⟨cW, cS⟩ hv
      · exact Or.inl h
    have uv : u ≠ v := by
      rintro rfl
      apply cnt x u
      intro c cW cS
      rcases hy' c cW cS with h | h | h
      · exact Or.inr h
      · exact Or.inr h
      · exact Or.inl h
    have key : ∀ w w' : Multiset α, ((u = w ∧ v = w') ∨ (u = w' ∧ v = w)) → rx = w →
        Out A W.toFinset.card := by
      intro w w' hww hw
      have ww : w ≠ w' := by rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact uv; exact uv.symm]
      have wF : w ∈ W ∧ w ∉ single A := by rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have w'F : w' ∈ W ∧ w' ∉ single A := by
        rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have xw : x ≠ w := by rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have xw' : x ≠ w' := by rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have cov : ∀ c ∈ W, c ∉ single A → c = x ∨ c = w ∨ c = w' := by
        intro c cW cS
        rcases hy' c cW cS with h | h | h
        · rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        · exact Or.inl h
      by_cases hG' : ∃ G' ∈ A.blocks, 2 ≤ G'.card ∧ w' ∈ G' ∧ G' ≠ Gx
      · obtain ⟨G', hG', h2', m', n'⟩ := hG'
        apply out_of4 A hGx hG' (Ne.symm n') h2x h2' mx m'
        intro c cW cS
        rcases cov c cW cS with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (h.trans hw.symm))
        · exact Or.inr (Or.inr (Or.inl h))
      push Not at hG'
      obtain ⟨G'', hG'', h2'', m''⟩ := group_of A w'F.1 w'F.2
      have mw' : w' ∈ Gx := by rw [← hG' G'' hG'' h2'' m'']; exact m''
      obtain ⟨H, hH, h2H, mH⟩ := group_of A wF.1 wF.2
      have hHx : H ≠ Gx := by
        rintro rfl
        have a1 : w' ∈ H.erase x := (Multiset.mem_erase_of_ne (Ne.symm xw')).mpr mw'
        have a2 : w ∈ (H.erase x).erase w' := (Multiset.mem_erase_of_ne ww).mpr
          ((Multiset.mem_erase_of_ne (Ne.symm xw)).mpr mH)
        have s1 := Multiset.sum_erase a1
        have s2 := Multiset.sum_erase a2
        have nw' : w' ≠ 0 := h0 w' w'F.1
        rw [hrx, ← s1, ← s2] at hw
        apply nw'; mcc
      have rH : (H.erase w).sum = x ∨ (H.erase w).sum = w' := by
        rcases f0 H hH h2H w mH with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, -⟩
        · right; rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2
          · exact absurd h1 ww
        · right; rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd h1 ww
          · exact h2
        · left; rw [← ex, hw, add_comm] at h1; exact add_right_cancel h1
      rcases rH with h | h
      · apply out_of4 A hGx hH (Ne.symm hHx) h2x h2H mw' mH
        intro c cW cS
        rcases cov c cW cS with h' | h' | h'
        · right; right; right; exact h'.trans h.symm
        · right; right; left; exact h'
        · left; exact h'
      · apply out_of4 A hGx hH (Ne.symm hHx) h2x h2H mx mH
        intro c cW cS
        rcases cov c cW cS with h' | h' | h'
        · left; exact h'
        · right; left; exact h'.trans hw.symm
        · right; right; right; exact h'.trans h.symm
    rcases rxU with h | h
    · exact key u v (Or.inl ⟨rfl, rfl⟩) h
    · exact key v u (Or.inr ⟨rfl, rfl⟩) h
end mc3

end OMA.S_oeis_a369713

-- ===== part MC4 =====
/-!
# Repeated blocks, (B) part 18: the star case

Every member `t ≠ u` of a group `G` has `Σ(G - t) = u`. The leaves `t` have group sums `t + u`
among `p, q, p + q`. With five different blocks, two leaves taken out of their groups give five
different values (`star_core`).
-/

namespace OMA.S_oeis_a369713

open OMA.S_oeis_a369713.MBtac

set_option Elab.async false

section mc4

variable {α : Type*} [DecidableEq α]

set_option maxHeartbeats 4000000 in
/-- The three leaves cannot all fail. -/
theorem star_fin {t1 t2 t3 u z p q : Multiset α} (n12 : t1 ≠ t2) (n13 : t1 ≠ t3) (n23 : t2 ≠ t3)
    (up : u ≠ p) (uq : u ≠ q) (p0 : p ≠ 0) (q0 : q ≠ 0) (u0 : u ≠ 0)
    (a1 : t1 ≠ 0) (a2 : t2 ≠ 0) (a3 : t3 ≠ 0)
    (h1 : t1 + u = p ∨ t1 + u = q ∨ t1 + u = p + q)
    (h2 : t2 + u = p ∨ t2 + u = q ∨ t2 + u = p + q)
    (h3 : t3 + u = p ∨ t3 + u = q ∨ t3 + u = p + q)
    (f1 : t1 + u = z ∨ t1 + u = t2 ∨ t1 + u = t3)
    (f2 : t2 + u = z ∨ t2 + u = t1 ∨ t2 + u = t3)
    (f3 : t3 + u = z ∨ t3 + u = t1 ∨ t3 + u = t2) : False := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals try (apply n12; mcc)
  all_goals try (apply n13; mcc)
  all_goals try (apply n23; mcc)
  all_goals (rcases f1 with f1 | f1 | f1 <;> rcases f2 with f2 | f2 | f2 <;>
    rcases f3 with f3 | f3 | f3 <;> mcc)

set_option maxHeartbeats 4000000 in
/-- A fourth leaf repeats one of three. -/
theorem star_four {t1 t2 t3 t4 u p q : Multiset α} (n12 : t1 ≠ t2) (n13 : t1 ≠ t3) (n23 : t2 ≠ t3)
    (h1 : t1 + u = p ∨ t1 + u = q ∨ t1 + u = p + q)
    (h2 : t2 + u = p ∨ t2 + u = q ∨ t2 + u = p + q)
    (h3 : t3 + u = p ∨ t3 + u = q ∨ t3 + u = p + q)
    (h4 : t4 + u = p ∨ t4 + u = q ∨ t4 + u = p + q) : t4 = t1 ∨ t4 = t2 ∨ t4 = t3 := by
  by_contra hc
  push Not at hc
  obtain ⟨n41, n42, n43⟩ := hc
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals try (apply n12; mcc)
  all_goals try (apply n13; mcc)
  all_goals try (apply n23; mcc)
  all_goals (rcases h4 with h4 | h4 | h4 <;> mcc)

theorem cnt2 {W : Multiset (Multiset α)} (A : MultisetPartition W) {a b : Multiset α}
    (h : ∀ c ∈ W, c ∉ single A → c = a ∨ c = b) : W.toFinset.card ≤ (single A).card + 2 := by
  have k : W.toFinset ⊆ single A ∪ {a, b} := by
    intro c hc'
    rw [Multiset.mem_toFinset] at hc'
    by_cases hS : c ∈ single A
    · exact Finset.mem_union_left _ hS
    · rcases h c hc' hS with rfl | rfl <;> simp
  have := (Finset.card_le_card k).trans (Finset.card_union_le _ _)
  have := Finset.card_le_two (a := a) (b := b)
  omega

theorem cnt3 {W : Multiset (Multiset α)} (A : MultisetPartition W) {a b c : Multiset α}
    (h : ∀ x ∈ W, x ∉ single A → x = a ∨ x = b ∨ x = c) :
    W.toFinset.card ≤ (single A).card + 3 := by
  have k : W.toFinset ⊆ single A ∪ {a, b, c} := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    by_cases hS : x ∈ single A
    · exact Finset.mem_union_left _ hS
    · rcases h x hx hS with rfl | rfl | rfl <;> simp
  have := (Finset.card_le_card k).trans (Finset.card_union_le _ _)
  have := Finset.card_le_three (a := a) (b := b) (c := c)
  omega

theorem cnt4 {W : Multiset (Multiset α)} (A : MultisetPartition W) {a b c d : Multiset α}
    (h : ∀ x ∈ W, x ∉ single A → x = a ∨ x = b ∨ x = c ∨ x = d) :
    W.toFinset.card ≤ (single A).card + 4 := by
  have k : W.toFinset ⊆ single A ∪ {a, b, c, d} := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    by_cases hS : x ∈ single A
    · exact Finset.mem_union_left _ hS
    · rcases h x hx hS with rfl | rfl | rfl | rfl <;> simp
  have := (Finset.card_le_card k).trans (Finset.card_union_le _ _)
  have := Finset.card_le_four (a := a) (b := b) (c := c) (d := d)
  omega

/-- Two leaves out, the third group kept. -/
theorem out3 {W : Multiset (Multiset α)} (A : MultisetPartition W) {Gi Gj Gk : Multiset (Multiset α)}
    (hi : Gi ∈ A.blocks) (hj : Gj ∈ A.blocks) (hk : Gk ∈ A.blocks) (nij : Gi ≠ Gj) (nik : Gk ≠ Gi)
    (njk : Gk ≠ Gj) (ci : 2 ≤ Gi.card) (cj : 2 ≤ Gj.card) {ti tj u : Multiset α} (mi : ti ∈ Gi)
    (mj : tj ∈ Gj) (ri : (Gi.erase ti).sum = u) {n : ℕ}
    (hn : n ≤ (insert ti (insert u (insert tj (insert Gk.sum (single A))))).card) : Out A n := by
  obtain ⟨rest, hA⟩ := decompB2 A hi hj nij
  refine ⟨Gi, Gj, rest, ti, tj, hA, mi, mj, ci, cj, hn.trans (Finset.card_le_card ?_)⟩
  have hkr := mem_rest hA hk nik njk
  intro c hc
  simp only [Finset.mem_insert] at hc
  simp only [outVals, Finset.mem_insert, Finset.mem_union, Multiset.mem_toFinset]
  rcases hc with rfl | rfl | rfl | rfl | hc
  · left; rfl
  · right; left; exact ri.symm
  · right; right; left; rfl
  · right; right; right; right; right; exact Multiset.mem_map.mpr ⟨Gk, hkr, rfl⟩
  · right; right; right; right; left; exact hc

theorem card5 {a b c d e : Multiset α} {Z : Finset (Multiset α)} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) (h : ({a, b, c, d, e} : Finset (Multiset α)) ⊆ Z) : 5 ≤ Z.card := by
  refine le_trans (le_of_eq ?_) (Finset.card_le_card h)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
    Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde]

set_option maxHeartbeats 1000000 in
/-- **The star case.** -/
theorem star_core {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {u v p q : Multiset α} (hs : u + v = p + q) (up : u ≠ p) (uq : u ≠ q) (p0 : p ≠ 0) (q0 : q ≠ 0)
    (hstar : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → (G.erase t).sum = u)
    (hsum : ∀ G ∈ A.blocks, 2 ≤ G.card → G.sum = p ∨ G.sum = q ∨ G.sum = u + v)
    (hW5 : W.toFinset.card = 5) (hF3 : (single A).card + 3 ≤ 5) : Out A 5 := by
  rw [hs] at hsum
  have lsum : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → t + u = G.sum := by
    intro G hG h2 t ht tu
    rw [← hstar G hG h2 t ht tu]; exact Multiset.sum_erase ht
  have lval : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u →
      t + u = p ∨ t + u = q ∨ t + u = p + q := by
    intro G hG h2 t ht tu; rw [lsum G hG h2 t ht tu]; exact hsum G hG h2
  -- a leaf, its group, and `u ≠ 0`
  have e1 : ∃ t1 ∈ W, t1 ∉ single A ∧ t1 ≠ u := by
    by_contra hc; push Not at hc
    have := cnt2 A (a := u) (b := u) (fun c cW cS => Or.inl (hc c cW cS)); omega
  obtain ⟨t1, w1, s1, n1⟩ := e1
  obtain ⟨G1, hG1, c1, m1⟩ := group_of A w1 s1
  have u0 : u ≠ 0 := by rw [← hstar G1 hG1 c1 t1 m1 n1]; exact rsum_ne_zero h0 A hG1 m1 c1
  have e2 : ∃ t2 ∈ W, t2 ∉ single A ∧ t2 ≠ u ∧ t2 ≠ t1 := by
    by_contra hc; push Not at hc
    have := cnt2 A (a := u) (b := t1) (fun c cW cS => by
      by_cases cu : c = u
      · exact Or.inl cu
      · exact Or.inr (hc c cW cS cu)); omega
  obtain ⟨t2, w2, s2, n2, n21⟩ := e2
  obtain ⟨G2, hG2, c2, m2⟩ := group_of A w2 s2
  have diff : ∀ {G G'} {t t' : Multiset α}, G ∈ A.blocks → 2 ≤ G.card → t ∈ G → t ≠ u →
      G' ∈ A.blocks → 2 ≤ G'.card → t' ∈ G' → t' ≠ u → t ≠ t' → G ≠ G' := by
    intro G G' t t' hG h2 ht tu hG' h2' ht' tu' ne heq
    subst heq
    apply ne
    have := (lsum G hG h2 t ht tu).trans (lsum G hG' h2' t' ht' tu').symm
    exact add_right_cancel this
  have G12 := diff hG1 c1 m1 n1 hG2 c2 m2 n2 (Ne.symm n21)
  have a1 : t1 ≠ 0 := h0 t1 w1
  have a2 : t2 ≠ 0 := h0 t2 w2
  by_cases e3 : ∃ t3 ∈ W, t3 ∉ single A ∧ t3 ≠ u ∧ t3 ≠ t1 ∧ t3 ≠ t2
  swap
  · push Not at e3
    have h := out_of4 A hG1 hG2 G12 c1 c2 m1 m2 (fun c cW cS => by
      by_cases cu : c = u
      · right; left; rw [hstar G1 hG1 c1 t1 m1 n1]; exact cu
      by_cases ct : c = t1
      · left; exact ct
      · right; right; left; exact e3 c cW cS cu ct)
    rw [hW5] at h; exact h
  obtain ⟨t3, w3, s3, n3, n31, n32⟩ := e3
  obtain ⟨G3, hG3, c3, m3⟩ := group_of A w3 s3
  have G13 := diff hG1 c1 m1 n1 hG3 c3 m3 n3 (Ne.symm n31)
  have G23 := diff hG2 c2 m2 n2 hG3 c3 m3 n3 (Ne.symm n32)
  have a3 : t3 ≠ 0 := h0 t3 w3
  have v1 := lval G1 hG1 c1 t1 m1 n1
  have v2 := lval G2 hG2 c2 t2 m2 n2
  have v3 := lval G3 hG3 c3 t3 m3 n3
  have r1 := hstar G1 hG1 c1 t1 m1 n1
  have r2 := hstar G2 hG2 c2 t2 m2 n2
  have r3 := hstar G3 hG3 c3 t3 m3 n3
  have sg1 := lsum G1 hG1 c1 t1 m1 n1
  have sg2 := lsum G2 hG2 c2 t2 m2 n2
  have sg3 := lsum G3 hG3 c3 t3 m3 n3
  -- `F' ⊆ {u, t1, t2, t3}`
  have cov : ∀ c ∈ W, c ∉ single A → c = u ∨ c = t1 ∨ c = t2 ∨ c = t3 := by
    intro c cW cS
    by_cases cu : c = u
    · exact Or.inl cu
    obtain ⟨Gc, hGc, cc, mc⟩ := group_of A cW cS
    right
    exact star_four (Ne.symm n21) (Ne.symm n31) (Ne.symm n32) v1 v2 v3
      (lval Gc hGc cc c mc cu)
  have hS3 : ∀ x ∈ single A, x ≠ t1 ∧ x ≠ t2 ∧ x ≠ t3 := by
    intro x hx
    exact ⟨fun h => s1 (h ▸ hx), fun h => s2 (h ▸ hx), fun h => s3 (h ▸ hx)⟩
  have ku : ∀ t : Multiset α, t ≠ 0 → t + u ≠ u := fun t ht h => ht (by mcc)
  have finish : ∀ z ∈ single A, z ≠ u → Out A 5 := by
    intro z zS zu
    obtain ⟨z1, z2, z3⟩ := hS3 z zS
    by_contra hno
    have fail : ∀ {Gi Gj Gk : Multiset (Multiset α)} {ti tj tk : Multiset α},
        Gi ∈ A.blocks → Gj ∈ A.blocks → Gk ∈ A.blocks → Gi ≠ Gj → Gk ≠ Gi → Gk ≠ Gj →
        2 ≤ Gi.card → 2 ≤ Gj.card → ti ∈ Gi → tj ∈ Gj → (Gi.erase ti).sum = u →
        Gk.sum = tk + u → ti ≠ tj → ti ≠ u → tj ≠ u → z ≠ ti → z ≠ tj → tk + u ≠ u →
        tk + u = z ∨ tk + u = ti ∨ tk + u = tj := by
      intro Gi Gj Gk ti tj tk hi hj hk nij nik njk ci cj mi mj ri sk tij tiu tju zi zj kuu
      by_contra hc
      push Not at hc
      apply hno
      apply out3 A hi hj hk nij nik njk ci cj mi mj ri
      rw [sk]
      have sub : ({ti, u, tj, tk + u, z} : Finset (Multiset α)) ⊆
          insert ti (insert u (insert tj (insert (tk + u) (single A)))) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [zS]
      exact card5 tiu tij (Ne.symm hc.2.1) (Ne.symm zi) (Ne.symm tju) (Ne.symm kuu)
        (Ne.symm zu) (Ne.symm hc.2.2) (Ne.symm zj) hc.1 sub
    have f3 := fail hG1 hG2 hG3 G12 (Ne.symm G13) (Ne.symm G23) c1 c2 m1 m2 r1 sg3.symm
      (Ne.symm n21) n1 n2 z1 z2 (ku t3 a3)
    have f2 := fail hG1 hG3 hG2 G13 (Ne.symm G12) G23 c1 c3 m1 m3 r1 sg2.symm
      (Ne.symm n31) n1 n3 z1 z3 (ku t2 a2)
    have f1 := fail hG2 hG3 hG1 G23 G12 G13 c2 c3 m2 m3 r2 sg1.symm
      (Ne.symm n32) n2 n3 z2 z3 (ku t1 a1)
    exact star_fin (Ne.symm n21) (Ne.symm n31) (Ne.symm n32) up uq p0 q0 u0 a1 a2 a3 v1 v2 v3
      f1 f2 f3
  by_cases uW : u ∈ W ∧ u ∉ single A
  · have := cnt4 A cov
    obtain ⟨z, zS⟩ := Finset.card_pos.mp (show 0 < (single A).card by omega)
    exact finish z zS (fun h => uW.2 (h ▸ zS))
  have cov3 : ∀ c ∈ W, c ∉ single A → c = t1 ∨ c = t2 ∨ c = t3 := by
    intro c cW cS
    rcases cov c cW cS with h | h
    · exact absurd ⟨h ▸ cW, h ▸ cS⟩ uW
    · exact h
  have c3 := cnt3 A cov3
  by_cases uS : u ∈ single A
  · obtain ⟨z, zS, zu⟩ := Finset.exists_mem_ne (show 1 < (single A).card by omega) u
    exact finish z zS zu
  · apply out3 A hG1 hG2 hG3 G12 (Ne.symm G13) (Ne.symm G23) c1 c2 m1 m2 r1
    have k : insert t1 (insert u (insert t2 (single A))) ⊆
        insert t1 (insert u (insert t2 (insert G3.sum (single A)))) := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with h | h | h | h <;> simp [h]
    refine le_trans ?_ (Finset.card_le_card k)
    rw [Finset.card_insert_of_notMem (by simp [n1, Ne.symm n21, s1]),
      Finset.card_insert_of_notMem (by simp [n2.symm, uS]), Finset.card_insert_of_notMem s2]
    omega

end mc4

end OMA.S_oeis_a369713

-- ===== part MC5 =====
/-!
# Repeated blocks, (B) part 19: four or five different blocks, the two cases together

With the strong lower-cover data (`lc_C`, two-member case), four or five different blocks and at least three
different blocks outside the one-member groups: a star (`star_core`) or a path (`path_core`) gives
two members out of two groups with as many different values (`core5`, `core4`; the star with four different blocks:
`star_core4`).
-/

namespace OMA.S_oeis_a369713

open OMA.S_oeis_a369713.MBtac

set_option Elab.async false

section mc5

variable {α : Type*} [DecidableEq α]

theorem gsum_ne_zero {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {m : Multiset α} (hm : m ∈ A.blocks.map Multiset.sum) : m ≠ 0 := by
  obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hm
  exact sum_ne_zero_of_ne_zero (fun B hB => h0 B (by rw [← A.sum_blocks]; exact mem_sum_of_mem hG hB))
    (A.blocks_ne_zero G hG)

theorem card_lt_sum {a b : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) :
    Multiset.card a < Multiset.card (a + b) ∧ Multiset.card b < Multiset.card (a + b) := by
  rw [Multiset.card_add]
  have := Multiset.card_pos.mpr ha
  have := Multiset.card_pos.mpr hb
  omega

set_option maxHeartbeats 1000000 in
/-- **Five different blocks, at least three outside the one-member groups.** -/
theorem core5 {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {u v p q : Multiset α} (hs : u + v = p + q) (hpM : p ∈ A.blocks.map Multiset.sum)
    (hqM : q ∈ A.blocks.map Multiset.sum) (up : u ≠ p) (uq : u ≠ q) (vp : v ≠ p) (vq : v ≠ q)
    (hsp : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
        ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
        ((G.sum = p ∨ G.sum = q) ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)))
    (hW5 : W.toFinset.card = 5) (hF3 : (single A).card + 3 ≤ 5) : Out A 5 := by
  have p0 := gsum_ne_zero h0 A hpM
  have q0 := gsum_ne_zero h0 A hqM
  have f0 : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G,
      ((t = u ∧ (G.erase t).sum = v) ∨ (t = v ∧ (G.erase t).sum = u)) ∨
      ((G.sum = p ∨ G.sum = q) ∧
        (t = u ∨ t = v ∨ (G.erase t).sum = u ∨ (G.erase t).sum = v)) := by
    intro G hG h2 t ht
    have hPQ : G = {t} + G.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
    have := hsp G hG {t} (G.erase t) (by simp) (erase_ne_zero ht h2) hPQ
    simpa using this
  have gsum : ∀ G ∈ A.blocks, 2 ≤ G.card → G.sum = p ∨ G.sum = q ∨ G.sum = u + v := by
    intro G hG h2
    obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
    have e := Multiset.sum_erase ht
    rcases f0 G hG h2 t ht with (⟨h1, h2'⟩ | ⟨h1, h2'⟩) | ⟨h1, -⟩
    · right; right; rw [← e, h2', h1]
    · right; right; rw [← e, h2', h1, add_comm]
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
  by_cases sU : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → (G.erase t).sum = u
  · exact star_core h0 A hs up uq p0 q0 sU gsum hW5 hF3
  by_cases sV : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ v → (G.erase t).sum = v
  · exact star_core h0 A (by rw [add_comm]; exact hs) vp vq p0 q0 sV
      (fun G hG h2 => by rw [add_comm v u]; exact gsum G hG h2) hW5 hF3
  push Not at sU sV
  obtain ⟨G1, hG1, c1, t1, m1, tu1, ru1⟩ := sU
  obtain ⟨G2, hG2, c2, t2, m2, tv2, rv2⟩ := sV
  have nt1 := elem_ne_zero h0 A hG1 m1
  have nr1 := rsum_ne_zero h0 A hG1 m1 c1
  have nt2 := elem_ne_zero h0 A hG2 m2
  have nr2 := rsum_ne_zero h0 A hG2 m2 c2
  have e1 := Multiset.sum_erase m1
  have e2 := Multiset.sum_erase m2
  obtain ⟨s1, w1⟩ : (G1.sum = p ∨ G1.sum = q) ∧ (t1 = v ∨ (G1.erase t1).sum = v) := by
    rcases f0 G1 hG1 c1 t1 m1 with (⟨h, -⟩ | ⟨-, h⟩) | ⟨h1, h | h | h | h⟩
    · exact absurd h tu1
    · exact absurd h ru1
    · exact absurd h tu1
    · exact ⟨h1, Or.inl h⟩
    · exact absurd h ru1
    · exact ⟨h1, Or.inr h⟩
  obtain ⟨s2, w2⟩ : (G2.sum = p ∨ G2.sum = q) ∧ (t2 = u ∨ (G2.erase t2).sum = u) := by
    rcases f0 G2 hG2 c2 t2 m2 with (⟨-, h⟩ | ⟨h, -⟩) | ⟨h1, h | h | h | h⟩
    · exact absurd h rv2
    · exact absurd h tv2
    · exact ⟨h1, Or.inl h⟩
    · exact absurd h tv2
    · exact ⟨h1, Or.inr h⟩
    · exact absurd h rv2
  have k1 := card_lt_sum nt1 nr1
  have k2 := card_lt_sum nt2 nr2
  rw [e1] at k1
  rw [e2] at k2
  have cv : Multiset.card v < Multiset.card G1.sum := by
    rcases w1 with h | h <;> rw [← h] <;> omega
  have cu : Multiset.card u < Multiset.card G2.sum := by
    rcases w2 with h | h <;> rw [← h] <;> omega
  have cs : Multiset.card u + Multiset.card v = Multiset.card p + Multiset.card q := by
    rw [← Multiset.card_add, hs, Multiset.card_add]
  -- the common sum `σ0` and the other sum `σ1`
  have same : G1.sum = G2.sum := by
    by_contra hne
    rcases s1 with h1 | h1 <;> rcases s2 with h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1] at cv; rw [h2] at cu; omega
    · rw [h1] at cv; rw [h2] at cu; omega
    · exact hne (h1.trans h2.symm)
  set σ0 := G1.sum with hσ0
  rw [← same] at cu
  obtain ⟨σ1, hs1, hlink⟩ : ∃ σ1, u + v = σ0 + σ1 ∧ ((σ0 = p ∧ σ1 = q) ∨ (σ0 = q ∧ σ1 = p)) := by
    rcases s1 with h | h
    · exact ⟨q, by rw [hs, h], Or.inl ⟨h, rfl⟩⟩
    · exact ⟨p, by rw [hs, h, add_comm], Or.inr ⟨h, rfl⟩⟩
  have hσ01 : σ1 = p ∨ σ1 = q := by rcases hlink with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have pq : ∀ m, (m = p ∨ m = q) → m = σ0 ∨ m = σ1 := by
    intro m hm
    rcases hlink with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hm with h | h
    · exact Or.inl (h.trans a.symm)
    · exact Or.inr (h.trans b.symm)
    · exact Or.inr (h.trans b.symm)
    · exact Or.inl (h.trans a.symm)
  have cs1 : Multiset.card u + Multiset.card v = Multiset.card σ0 + Multiset.card σ1 := by
    rw [← Multiset.card_add, hs1, Multiset.card_add]
  -- no group with at least two members has sum `σ1`, unless `σ1 = σ0`
  have noσ1 : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v) → G.sum = σ1 → G.sum = σ0 := by
    intro G hG P Q hP hQ hPQ hw hG1'
    have iW : ∀ B ∈ G, B ≠ 0 := fun B hB => elem_ne_zero h0 A hG hB
    have nP : P.sum ≠ 0 := sum_ne_zero_of_ne_zero (fun B hB => iW B (by rw [hPQ]; simp [hB])) hP
    have nQ : Q.sum ≠ 0 := sum_ne_zero_of_ne_zero (fun B hB => iW B (by rw [hPQ]; simp [hB])) hQ
    have hs' : G.sum = P.sum + Q.sum := by rw [hPQ, Multiset.sum_add]
    have k := card_lt_sum nP nQ
    rw [← hs', hG1'] at k
    exfalso
    rcases hw with h | h | h | h <;> rw [h] at k <;> omega
  have hfact : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
      (G.sum = σ0 ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)) := by
    intro G hG P Q hP hQ hPQ
    rcases hsp G hG P Q hP hQ hPQ with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right; refine ⟨?_, h2⟩
      rcases pq _ h1 with h | h
      · exact h
      · exact noσ1 G hG P Q hP hQ hPQ h2 h
  have hσ1S : σ1 ∈ single A := by
    have hm : σ1 ∈ A.blocks.map Multiset.sum := by rcases hσ01 with h | h <;> rw [h] <;> assumption
    obtain ⟨G, hG, hGs⟩ := Multiset.mem_map.mp hm
    by_cases h2 : 2 ≤ G.card
    · exfalso
      obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
      have hPQ : G = {t} + G.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
      have nt := elem_ne_zero h0 A hG ht
      have nr := rsum_ne_zero h0 A hG ht h2
      have es := Multiset.sum_erase ht
      rcases hsp G hG {t} (G.erase t) (by simp) (erase_ne_zero ht h2) hPQ with
        (⟨a, b⟩ | ⟨a, b⟩) | ⟨-, hw⟩
      · simp only [Multiset.sum_singleton] at a
        have : σ1 = σ0 + σ1 := by rw [← hs1, ← a, ← b, es, hGs]
        apply gsum_ne_zero h0 A (show σ0 ∈ A.blocks.map Multiset.sum from
          Multiset.mem_map.mpr ⟨G1, hG1, rfl⟩); mcc
      · simp only [Multiset.sum_singleton] at a
        have : σ1 = σ0 + σ1 := by rw [← hs1, add_comm, ← a, ← b, es, hGs]
        apply gsum_ne_zero h0 A (show σ0 ∈ A.blocks.map Multiset.sum from
          Multiset.mem_map.mpr ⟨G1, hG1, rfl⟩); mcc
      · have k := card_lt_sum nt nr
        rw [es, hGs] at k
        simp only [Multiset.sum_singleton] at hw
        rcases hw with h | h | h | h <;> rw [h] at k <;> omega
    · have h1 : G.card = 1 := by
        have := Multiset.card_pos.mpr (A.blocks_ne_zero G hG); omega
      obtain ⟨g, rfl⟩ := Multiset.card_eq_one.mp h1
      simp only [Multiset.sum_singleton] at hGs
      exact mem_single hG h1 (by rw [hGs]; simp)
  have := path_core h0 A hs1 hσ1S hfact (by omega)
  rw [hW5] at this
  exact this


theorem card4d {a b c d : Multiset α} {Z : Finset (Multiset α)} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ({a, b, c, d} : Finset (Multiset α)) ⊆ Z) : 4 ≤ Z.card := by
  refine le_trans (le_of_eq ?_) (Finset.card_le_card h)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

set_option maxHeartbeats 1000000 in
/-- One of three different leaves has group sum `p + q`. -/
theorem star_pq {t1 t2 t3 u p q : Multiset α} (n12 : t1 ≠ t2) (n13 : t1 ≠ t3) (n23 : t2 ≠ t3)
    (h1 : t1 + u = p ∨ t1 + u = q ∨ t1 + u = p + q)
    (h2 : t2 + u = p ∨ t2 + u = q ∨ t2 + u = p + q)
    (h3 : t3 + u = p ∨ t3 + u = q ∨ t3 + u = p + q) :
    t1 + u = p + q ∨ t2 + u = p + q ∨ t3 + u = p + q := by
  rcases h1 with h1 | h1 | h1
  · rcases h2 with h2 | h2 | h2
    · exact absurd (by mcc) n12
    · rcases h3 with h3 | h3 | h3
      · exact absurd (by mcc) n13
      · exact absurd (by mcc) n23
      · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h2)
  · rcases h2 with h2 | h2 | h2
    · rcases h3 with h3 | h3 | h3
      · exact absurd (by mcc) n23
      · exact absurd (by mcc) n13
      · exact Or.inr (Or.inr h3)
    · exact absurd (by mcc) n12
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

set_option maxHeartbeats 1000000 in
/-- **The star case, four different blocks.** Two leaves out and the leaf group of sum `p + q`
kept give four different values. -/
theorem star_core4 {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {u v p q : Multiset α} (hs : u + v = p + q) (p0 : p ≠ 0) (q0 : q ≠ 0)
    (hstar : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → (G.erase t).sum = u)
    (hsum : ∀ G ∈ A.blocks, 2 ≤ G.card → G.sum = p ∨ G.sum = q ∨ G.sum = u + v)
    (hW4 : W.toFinset.card = 4) (hF3 : (single A).card + 3 ≤ 4) : Out A 4 := by
  rw [hs] at hsum
  have lsum : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → t + u = G.sum := by
    intro G hG h2 t ht tu
    rw [← hstar G hG h2 t ht tu]; exact Multiset.sum_erase ht
  have lval : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u →
      t + u = p ∨ t + u = q ∨ t + u = p + q := by
    intro G hG h2 t ht tu; rw [lsum G hG h2 t ht tu]; exact hsum G hG h2
  have e1 : ∃ t1 ∈ W, t1 ∉ single A ∧ t1 ≠ u := by
    by_contra hc; push Not at hc
    have := cnt2 A (a := u) (b := u) (fun c cW cS => Or.inl (hc c cW cS)); omega
  obtain ⟨t1, w1, s1, n1⟩ := e1
  obtain ⟨G1, hG1, c1, m1⟩ := group_of A w1 s1
  have u0 : u ≠ 0 := by rw [← hstar G1 hG1 c1 t1 m1 n1]; exact rsum_ne_zero h0 A hG1 m1 c1
  have e2 : ∃ t2 ∈ W, t2 ∉ single A ∧ t2 ≠ u ∧ t2 ≠ t1 := by
    by_contra hc; push Not at hc
    have := cnt2 A (a := u) (b := t1) (fun c cW cS => by
      by_cases cu : c = u
      · exact Or.inl cu
      · exact Or.inr (hc c cW cS cu)); omega
  obtain ⟨t2, w2, s2, n2, n21⟩ := e2
  obtain ⟨G2, hG2, c2, m2⟩ := group_of A w2 s2
  have diff : ∀ {G G'} {t t' : Multiset α}, G ∈ A.blocks → 2 ≤ G.card → t ∈ G → t ≠ u →
      G' ∈ A.blocks → 2 ≤ G'.card → t' ∈ G' → t' ≠ u → t ≠ t' → G ≠ G' := by
    intro G G' t t' hG h2 ht tu hG' h2' ht' tu' ne heq
    subst heq
    apply ne
    have := (lsum G hG h2 t ht tu).trans (lsum G hG' h2' t' ht' tu').symm
    exact add_right_cancel this
  have G12 := diff hG1 c1 m1 n1 hG2 c2 m2 n2 (Ne.symm n21)
  have a1 : t1 ≠ 0 := h0 t1 w1
  have a2 : t2 ≠ 0 := h0 t2 w2
  by_cases e3 : ∃ t3 ∈ W, t3 ∉ single A ∧ t3 ≠ u ∧ t3 ≠ t1 ∧ t3 ≠ t2
  swap
  · push Not at e3
    have h := out_of4 A hG1 hG2 G12 c1 c2 m1 m2 (fun c cW cS => by
      by_cases cu : c = u
      · right; left; rw [hstar G1 hG1 c1 t1 m1 n1]; exact cu
      by_cases ct : c = t1
      · left; exact ct
      · right; right; left; exact e3 c cW cS cu ct)
    rw [hW4] at h; exact h
  obtain ⟨t3, w3, s3, n3, n31, n32⟩ := e3
  obtain ⟨G3, hG3, c3, m3⟩ := group_of A w3 s3
  have G13 := diff hG1 c1 m1 n1 hG3 c3 m3 n3 (Ne.symm n31)
  have G23 := diff hG2 c2 m2 n2 hG3 c3 m3 n3 (Ne.symm n32)
  have a3 : t3 ≠ 0 := h0 t3 w3
  have v1 := lval G1 hG1 c1 t1 m1 n1
  have v2 := lval G2 hG2 c2 t2 m2 n2
  have v3 := lval G3 hG3 c3 t3 m3 n3
  have r1 := hstar G1 hG1 c1 t1 m1 n1
  have r2 := hstar G2 hG2 c2 t2 m2 n2
  have sg1 := lsum G1 hG1 c1 t1 m1 n1
  have sg2 := lsum G2 hG2 c2 t2 m2 n2
  have sg3 := lsum G3 hG3 c3 t3 m3 n3
  have ku : ∀ t : Multiset α, t ≠ 0 → t + u ≠ u := fun t ht h => ht (by mcc)
  have big : ∀ t : Multiset α, (t + u = p ∨ t + u = q ∨ t + u = p + q) → t ≠ p + q := by
    intro t ht e
    rcases ht with h | h | h
    · exact q0 (by mcc)
    · exact p0 (by mcc)
    · exact u0 (by mcc)
  have fin : ∀ {Gi Gj Gk : Multiset (Multiset α)} {ti tj tk : Multiset α},
      Gi ∈ A.blocks → Gj ∈ A.blocks → Gk ∈ A.blocks → Gi ≠ Gj → Gk ≠ Gi → Gk ≠ Gj →
      2 ≤ Gi.card → 2 ≤ Gj.card → ti ∈ Gi → tj ∈ Gj → (Gi.erase ti).sum = u →
      Gk.sum = tk + u → tk + u = p + q →
      (ti + u = p ∨ ti + u = q ∨ ti + u = p + q) → (tj + u = p ∨ tj + u = q ∨ tj + u = p + q) →
      ti ≠ tj → ti ≠ u → tj ≠ u → tk + u ≠ u → Out A 4 := by
    intro Gi Gj Gk ti tj tk hi hj hk nij nik njk ci cj mi mj ri sk ek vi vj tij tiu tju kuu
    apply out3 A hi hj hk nij nik njk ci cj mi mj ri
    rw [sk]
    have sub : ({ti, u, tj, tk + u} : Finset (Multiset α)) ⊆
        insert ti (insert u (insert tj (insert (tk + u) (single A)))) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    exact card4d tiu tij (by rw [ek]; exact big ti vi) (Ne.symm tju) (Ne.symm kuu)
      (by rw [ek]; exact big tj vj) sub
  rcases star_pq (Ne.symm n21) (Ne.symm n31) (Ne.symm n32) v1 v2 v3 with e | e | e
  · exact fin hG2 hG3 hG1 G23 G12 G13 c2 c3 m2 m3 r2 sg1.symm e v2 v3 (Ne.symm n32) n2 n3
      (ku t1 a1)
  · exact fin hG1 hG3 hG2 G13 (Ne.symm G12) G23 c1 c3 m1 m3 r1 sg2.symm e v1 v3 (Ne.symm n31) n1
      n3 (ku t2 a2)
  · exact fin hG1 hG2 hG3 G12 (Ne.symm G13) (Ne.symm G23) c1 c2 m1 m2 r1 sg3.symm e v1 v2
      (Ne.symm n21) n1 n2 (ku t3 a3)

set_option maxHeartbeats 1000000 in
/-- **Four different blocks, at least three outside the one-member groups.** -/
theorem core4 {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {u v p q : Multiset α} (hs : u + v = p + q) (hpM : p ∈ A.blocks.map Multiset.sum)
    (hqM : q ∈ A.blocks.map Multiset.sum) (up : u ≠ p) (uq : u ≠ q) (vp : v ≠ p) (vq : v ≠ q)
    (hsp : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
        ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
        ((G.sum = p ∨ G.sum = q) ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)))
    (hW4 : W.toFinset.card = 4) (hF3 : (single A).card + 3 ≤ 4) : Out A 4 := by
  have p0 := gsum_ne_zero h0 A hpM
  have q0 := gsum_ne_zero h0 A hqM
  have f0 : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G,
      ((t = u ∧ (G.erase t).sum = v) ∨ (t = v ∧ (G.erase t).sum = u)) ∨
      ((G.sum = p ∨ G.sum = q) ∧
        (t = u ∨ t = v ∨ (G.erase t).sum = u ∨ (G.erase t).sum = v)) := by
    intro G hG h2 t ht
    have hPQ : G = {t} + G.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
    have := hsp G hG {t} (G.erase t) (by simp) (erase_ne_zero ht h2) hPQ
    simpa using this
  have gsum : ∀ G ∈ A.blocks, 2 ≤ G.card → G.sum = p ∨ G.sum = q ∨ G.sum = u + v := by
    intro G hG h2
    obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
    have e := Multiset.sum_erase ht
    rcases f0 G hG h2 t ht with (⟨h1, h2'⟩ | ⟨h1, h2'⟩) | ⟨h1, -⟩
    · right; right; rw [← e, h2', h1]
    · right; right; rw [← e, h2', h1, add_comm]
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
  by_cases sU : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → (G.erase t).sum = u
  · exact star_core4 h0 A hs p0 q0 sU gsum hW4 hF3
  by_cases sV : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ v → (G.erase t).sum = v
  · exact star_core4 h0 A (by rw [add_comm]; exact hs) p0 q0 sV
      (fun G hG h2 => by rw [add_comm v u]; exact gsum G hG h2) hW4 hF3
  push Not at sU sV
  obtain ⟨G1, hG1, c1, t1, m1, tu1, ru1⟩ := sU
  obtain ⟨G2, hG2, c2, t2, m2, tv2, rv2⟩ := sV
  have nt1 := elem_ne_zero h0 A hG1 m1
  have nr1 := rsum_ne_zero h0 A hG1 m1 c1
  have nt2 := elem_ne_zero h0 A hG2 m2
  have nr2 := rsum_ne_zero h0 A hG2 m2 c2
  have e1 := Multiset.sum_erase m1
  have e2 := Multiset.sum_erase m2
  obtain ⟨s1, w1⟩ : (G1.sum = p ∨ G1.sum = q) ∧ (t1 = v ∨ (G1.erase t1).sum = v) := by
    rcases f0 G1 hG1 c1 t1 m1 with (⟨h, -⟩ | ⟨-, h⟩) | ⟨h1, h | h | h | h⟩
    · exact absurd h tu1
    · exact absurd h ru1
    · exact absurd h tu1
    · exact ⟨h1, Or.inl h⟩
    · exact absurd h ru1
    · exact ⟨h1, Or.inr h⟩
  obtain ⟨s2, w2⟩ : (G2.sum = p ∨ G2.sum = q) ∧ (t2 = u ∨ (G2.erase t2).sum = u) := by
    rcases f0 G2 hG2 c2 t2 m2 with (⟨-, h⟩ | ⟨h, -⟩) | ⟨h1, h | h | h | h⟩
    · exact absurd h rv2
    · exact absurd h tv2
    · exact ⟨h1, Or.inl h⟩
    · exact absurd h tv2
    · exact ⟨h1, Or.inr h⟩
    · exact absurd h rv2
  have k1 := card_lt_sum nt1 nr1
  have k2 := card_lt_sum nt2 nr2
  rw [e1] at k1
  rw [e2] at k2
  have cv : Multiset.card v < Multiset.card G1.sum := by
    rcases w1 with h | h <;> rw [← h] <;> omega
  have cu : Multiset.card u < Multiset.card G2.sum := by
    rcases w2 with h | h <;> rw [← h] <;> omega
  have cs : Multiset.card u + Multiset.card v = Multiset.card p + Multiset.card q := by
    rw [← Multiset.card_add, hs, Multiset.card_add]
  -- the common sum `σ0` and the other sum `σ1`
  have same : G1.sum = G2.sum := by
    by_contra hne
    rcases s1 with h1 | h1 <;> rcases s2 with h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1] at cv; rw [h2] at cu; omega
    · rw [h1] at cv; rw [h2] at cu; omega
    · exact hne (h1.trans h2.symm)
  set σ0 := G1.sum with hσ0
  rw [← same] at cu
  obtain ⟨σ1, hs1, hlink⟩ : ∃ σ1, u + v = σ0 + σ1 ∧ ((σ0 = p ∧ σ1 = q) ∨ (σ0 = q ∧ σ1 = p)) := by
    rcases s1 with h | h
    · exact ⟨q, by rw [hs, h], Or.inl ⟨h, rfl⟩⟩
    · exact ⟨p, by rw [hs, h, add_comm], Or.inr ⟨h, rfl⟩⟩
  have hσ01 : σ1 = p ∨ σ1 = q := by rcases hlink with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have pq : ∀ m, (m = p ∨ m = q) → m = σ0 ∨ m = σ1 := by
    intro m hm
    rcases hlink with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hm with h | h
    · exact Or.inl (h.trans a.symm)
    · exact Or.inr (h.trans b.symm)
    · exact Or.inr (h.trans b.symm)
    · exact Or.inl (h.trans a.symm)
  have cs1 : Multiset.card u + Multiset.card v = Multiset.card σ0 + Multiset.card σ1 := by
    rw [← Multiset.card_add, hs1, Multiset.card_add]
  -- no group with at least two members has sum `σ1`, unless `σ1 = σ0`
  have noσ1 : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v) → G.sum = σ1 → G.sum = σ0 := by
    intro G hG P Q hP hQ hPQ hw hG1'
    have iW : ∀ B ∈ G, B ≠ 0 := fun B hB => elem_ne_zero h0 A hG hB
    have nP : P.sum ≠ 0 := sum_ne_zero_of_ne_zero (fun B hB => iW B (by rw [hPQ]; simp [hB])) hP
    have nQ : Q.sum ≠ 0 := sum_ne_zero_of_ne_zero (fun B hB => iW B (by rw [hPQ]; simp [hB])) hQ
    have hs' : G.sum = P.sum + Q.sum := by rw [hPQ, Multiset.sum_add]
    have k := card_lt_sum nP nQ
    rw [← hs', hG1'] at k
    exfalso
    rcases hw with h | h | h | h <;> rw [h] at k <;> omega
  have hfact : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
      (G.sum = σ0 ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)) := by
    intro G hG P Q hP hQ hPQ
    rcases hsp G hG P Q hP hQ hPQ with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right; refine ⟨?_, h2⟩
      rcases pq _ h1 with h | h
      · exact h
      · exact noσ1 G hG P Q hP hQ hPQ h2 h
  have hσ1S : σ1 ∈ single A := by
    have hm : σ1 ∈ A.blocks.map Multiset.sum := by rcases hσ01 with h | h <;> rw [h] <;> assumption
    obtain ⟨G, hG, hGs⟩ := Multiset.mem_map.mp hm
    by_cases h2 : 2 ≤ G.card
    · exfalso
      obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
      have hPQ : G = {t} + G.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
      have nt := elem_ne_zero h0 A hG ht
      have nr := rsum_ne_zero h0 A hG ht h2
      have es := Multiset.sum_erase ht
      rcases hsp G hG {t} (G.erase t) (by simp) (erase_ne_zero ht h2) hPQ with
        (⟨a, b⟩ | ⟨a, b⟩) | ⟨-, hw⟩
      · simp only [Multiset.sum_singleton] at a
        have : σ1 = σ0 + σ1 := by rw [← hs1, ← a, ← b, es, hGs]
        apply gsum_ne_zero h0 A (show σ0 ∈ A.blocks.map Multiset.sum from
          Multiset.mem_map.mpr ⟨G1, hG1, rfl⟩); mcc
      · simp only [Multiset.sum_singleton] at a
        have : σ1 = σ0 + σ1 := by rw [← hs1, add_comm, ← a, ← b, es, hGs]
        apply gsum_ne_zero h0 A (show σ0 ∈ A.blocks.map Multiset.sum from
          Multiset.mem_map.mpr ⟨G1, hG1, rfl⟩); mcc
      · have k := card_lt_sum nt nr
        rw [es, hGs] at k
        simp only [Multiset.sum_singleton] at hw
        rcases hw with h | h | h | h <;> rw [h] at k <;> omega
    · have h1 : G.card = 1 := by
        have := Multiset.card_pos.mpr (A.blocks_ne_zero G hG); omega
      obtain ⟨g, rfl⟩ := Multiset.card_eq_one.mp h1
      simp only [Multiset.sum_singleton] at hGs
      exact mem_single hG h1 (by rw [hGs]; simp)
  have := path_core h0 A hs1 hσ1S hfact (by omega)
  rw [hW4] at this
  exact this


end mc5

end OMA.S_oeis_a369713

-- ===== part MC6 =====
/-!
# Repeated blocks, (B) part 20: four or five different blocks

`lc_orC`: the lower-cover lemma in the strong form for the partitions met in the induction.
`good_of_exc5`, `good_of_exc4`: with exactly five or four different blocks, an exceptional `A` satisfies `(B)` through `K`.
`good_all`, `multiB`: `(B)` with at least four different blocks.
-/

namespace OMA.S_oeis_a369713

open OMA.S_oeis_a369713.MBtac

set_option Elab.async false

section mc6

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- The lower-cover lemma in the strong form (`lc_C`) for an `A` without `(B)`. -/
theorem lc_orC (A : MultisetPartition x.blocks)
    (ih : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B) :
    C.Good A ∨
      (∃ y1 y2 : Multiset α, ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c = y1 ∨ c = y2) ∨
      (∃ u v p q : Multiset α, u + v = p + q ∧ p ∈ A.blocks.map Multiset.sum ∧
        q ∈ A.blocks.map Multiset.sum ∧ u ≠ p ∧ u ≠ q ∧ v ≠ p ∧ v ≠ q ∧
        ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
          ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
          ((G.sum = p ∨ G.sum = q) ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v))) := by
  set w := upMap y (ren C.π C.map A) with hw
  set Yp := Φ.symm w with hYp
  have hwb : w.1.blocks = A.blocks.map (sπ C.π) := C.ren_sum A
  by_cases hY : Yp.1.blocks = A.blocks.map Multiset.sum
  · left
    have e : Yp = upMap x A := Subtype.ext (MultisetPartition.ext hY)
    show Φ (upMap x A) = w
    rw [← e, hYp, OrderIso.apply_symm_apply]
  right
  have hne := hY
  have hYc : ∀ B : MultisetPartition x.blocks, B ⋖ A → ∃ t1 t2 R,
      B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧ Yp.1.blocks = (t1 + t2) ::ₘ R := by
    intro B hB
    have hcard := ((covBy_iff_card B A).mp hB).2
    have eB : exc B + 1 = exc A := by
      have e1 := card_W A
      have e2 := card_W B
      omega
    have gB := (C.good_iff B).mp (ih B (by omega))
    obtain ⟨P, Q, R, -, -, hBb, hAb⟩ := (covBy_iff_split B A).mp hB
    have hat : IsAt (Φ (upMap x B)).1 w.1 (sπ C.π P) (sπ C.π Q) :=
      ⟨R.map (sπ C.π), by rw [gB, hBb]; simp, by rw [hwb, hAb]; simp [sπ_add]⟩
    have c1 : Φ (upMap x B) ⋖ Φ Yp := by
      rw [hYp, OrderIso.apply_symm_apply]
      exact (covBy_ici_iff y _ _).mpr hat.cov
    rw [apply_covBy_apply_iff] at c1
    obtain ⟨P', Q', R', -, -, h1, h2⟩ := (covBy_iff_split _ _).mp ((covBy_ici_iff x _ _).mp c1)
    exact ⟨P', Q', R', by rw [← upMap_blocks, h1], h2⟩
  have hcard : Yp.1.blocks.card = A.blocks.card := by
    have e := fI_iso x y Φ Yp
    have ew : Φ Yp = w := by rw [hYp]; exact OrderIso.apply_symm_apply Φ w
    rw [ew] at e
    simp only [fI] at e
    have e3 : w.1.blocks.card = A.blocks.card := by rw [hwb, Multiset.card_map]
    have e4 : y.blocks.card = x.blocks.card := by rw [← C.map, Multiset.card_map]
    rw [e3, e4] at e
    have l1 := card_le_of_le (show x ≤ Yp.1 from Yp.2)
    have l2 := card_W A
    omega
  have hsum : Yp.1.blocks.sum = x.blocks.sum := by rw [Yp.1.sum_blocks, x.sum_blocks]
  exact lc_C x.blocks_ne_zero A Yp.1.blocks hYc hcard hsum hne

/-- **Exceptional `A` with five different blocks: the route through `K`.** -/
theorem good_of_exc5 (hA : HA α β) (hs5 : x.blocks.toFinset.card = 5)
    (A : MultisetPartition x.blocks)
    (ih : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B) (h2 : 2 ≤ exc A)
    (hd : (∃ y1 y2 : Multiset α, ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c = y1 ∨ c = y2) ∨
      (∃ u v p q : Multiset α, u + v = p + q ∧ p ∈ A.blocks.map Multiset.sum ∧
        q ∈ A.blocks.map Multiset.sum ∧ u ≠ p ∧ u ≠ q ∧ v ≠ p ∧ v ≠ q ∧
        ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
          ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
          ((G.sum = p ∨ G.sum = q) ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)))) :
    C.Good A := by
  by_cases h3 : x.blocks.toFinset.card ≤ (single A).card + 2
  · obtain ⟨K, hform, hcnt⟩ := expose A h2
    have h5 : 5 ≤ (upMap x K).1.blocks.toFinset.card :=
      le_trans (by omega) (Finset.card_le_card (single_sub K K (fun G hG _ => hG)))
    rcases hform with ⟨G1, G2, G3, rest, hK, hAb⟩ | ⟨G1, G2, G3, G4, rest, hK, hAb⟩
    · have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
      exact C.croute_T hA K A hK hAb (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)
    · have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
      exact C.croute_P hA K A hK hAb (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)
  rcases hd with ⟨y1, y2, hy⟩ | ⟨u, v, p, q, hs, hp, hq, up, uq, vp, vq, hsp⟩
  · exfalso
    have := cnt2 A (a := y1) (b := y2) (fun c cW cS => by
      obtain ⟨G, hG, h2G, hcG⟩ := group_of A cW cS
      exact hy G hG h2G c hcG)
    omega
  obtain ⟨G1, G2, rest, t1, t2, hAb, m1, m2, c1, c2, hn⟩ :=
    core5 x.blocks_ne_zero A hs hp hq up uq vp vq hsp hs5 (by omega)
  obtain ⟨K, hK, hAb', hsub⟩ := two_out A hAb m1 m2 c1 c2
  have h5 : 5 ≤ (upMap x K).1.blocks.toFinset.card := by
    rw [upMap_blocks]; exact hn.trans (Finset.card_le_card hsub)
  have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
  exact C.croute_P hA K A hK hAb' (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)

/-- **Exceptional `A` with four different blocks: the route through `K`.** -/
theorem good_of_exc4 (hA : HA α β) (hs4 : x.blocks.toFinset.card = 4)
    (A : MultisetPartition x.blocks)
    (ih : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B) (h2 : 2 ≤ exc A)
    (hd : (∃ y1 y2 : Multiset α, ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ c ∈ G, c = y1 ∨ c = y2) ∨
      (∃ u v p q : Multiset α, u + v = p + q ∧ p ∈ A.blocks.map Multiset.sum ∧
        q ∈ A.blocks.map Multiset.sum ∧ u ≠ p ∧ u ≠ q ∧ v ≠ p ∧ v ≠ q ∧
        ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
          ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
          ((G.sum = p ∨ G.sum = q) ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)))) :
    C.Good A := by
  by_cases h3 : x.blocks.toFinset.card ≤ (single A).card + 2
  · obtain ⟨K, hform, hcnt⟩ := expose A h2
    have h5 : 4 ≤ (upMap x K).1.blocks.toFinset.card :=
      le_trans (by omega) (Finset.card_le_card (single_sub K K (fun G hG _ => hG)))
    rcases hform with ⟨G1, G2, G3, rest, hK, hAb⟩ | ⟨G1, G2, G3, G4, rest, hK, hAb⟩
    · have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
      exact C.croute_T hA K A hK hAb (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)
    · have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
      exact C.croute_P hA K A hK hAb (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)
  rcases hd with ⟨y1, y2, hy⟩ | ⟨u, v, p, q, hs, hp, hq, up, uq, vp, vq, hsp⟩
  · exfalso
    have := cnt2 A (a := y1) (b := y2) (fun c cW cS => by
      obtain ⟨G, hG, h2G, hcG⟩ := group_of A cW cS
      exact hy G hG h2G c hcG)
    omega
  obtain ⟨G1, G2, rest, t1, t2, hAb, m1, m2, c1, c2, hn⟩ :=
    core4 x.blocks_ne_zero A hs hp hq up uq vp vq hsp hs4 (by omega)
  obtain ⟨K, hK, hAb', hsub⟩ := two_out A hAb m1 m2 c1 c2
  have h5 : 4 ≤ (upMap x K).1.blocks.toFinset.card := by
    rw [upMap_blocks]; exact hn.trans (Finset.card_le_card hsub)
  have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
  exact C.croute_P hA K A hK hAb' (ih K (by omega)) (fun K' hK' => ih K' (by omega)) (by omega)

/-- **`(B)` for all partitions, four different blocks.** -/
theorem good_all (hA : HA α β) (hs4 : 4 ≤ x.blocks.toFinset.card) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  suffices h : ∀ n, ∀ A : MultisetPartition x.blocks, exc A = n → C.Good A from
    fun A => h _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn
    have ih' : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B :=
      fun B hB => ih _ (by omega) B rfl
    by_cases hle : exc A ≤ 2
    · exact C.good_le2 hA hs4 A hle
    by_cases h6 : 6 ≤ x.blocks.toFinset.card
    · rcases C.lc_or A ih' with g | ⟨F, D, hF4, hF, hfact, hor⟩
      · exact g
      · exact C.good_of_exc hA h6 A ih' (by omega) hF4 hF hfact hor
    · rcases C.lc_orC A ih' with g | hd
      · exact g
      by_cases h5 : x.blocks.toFinset.card = 5
      · exact C.good_of_exc5 hA h5 A ih' (by omega) hd
      · exact C.good_of_exc4 hA (by omega) A ih' (by omega) hd

end TB

/-- **Classification `(B)` with repeated blocks**, assuming `(A)` as `HA`: with at least four
different blocks, every isomorphism of upper intervals is induced by a renaming of the blocks. -/
theorem multiB (hA : HA α β) (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (hs4 : 4 ≤ x.blocks.toFinset.card) :
    ∃ (π : Multiset α → Multiset β) (hT : x.blocks.map π = y.blocks),
      (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
      ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hT A) := by
  obtain ⟨C⟩ := hA s t x y Φ (by omega)
  exact ⟨C.π, C.map, C.inj, C.good_all hA hs4⟩

end mc6

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.split_D3
#print axioms OMA.S_oeis_a369713.same_tri
#print axioms OMA.S_oeis_a369713.same_pair
#print axioms OMA.S_oeis_a369713.TB.rel
#print axioms OMA.S_oeis_a369713.TB.atT
#print axioms OMA.S_oeis_a369713.TB.atP
#print axioms OMA.S_oeis_a369713.ex_loop
#print axioms OMA.S_oeis_a369713.ex_non
#print axioms OMA.S_oeis_a369713.TB.noPendP
#print axioms OMA.S_oeis_a369713.TB.noPendT
#print axioms OMA.S_oeis_a369713.TB.b2T
#print axioms OMA.S_oeis_a369713.TB.b2P
#print axioms OMA.S_oeis_a369713.TB.good_le2
#print axioms OMA.S_oeis_a369713.lc_bound
#print axioms OMA.S_oeis_a369713.lc_types
#print axioms OMA.S_oeis_a369713.TB.lc_or
#print axioms OMA.S_oeis_a369713.expose
#print axioms OMA.S_oeis_a369713.expose4
#print axioms OMA.S_oeis_a369713.TB.croute_T
#print axioms OMA.S_oeis_a369713.TB.croute_P
#print axioms OMA.S_oeis_a369713.TB.good_of_exc
#print axioms OMA.S_oeis_a369713.TB.good_all
#print axioms OMA.S_oeis_a369713.multiB
#print axioms OMA.S_oeis_a369713.lc_C
#print axioms OMA.S_oeis_a369713.two_out
#print axioms OMA.S_oeis_a369713.path_core
#print axioms OMA.S_oeis_a369713.star_fin
#print axioms OMA.S_oeis_a369713.star_core
#print axioms OMA.S_oeis_a369713.core5
#print axioms OMA.S_oeis_a369713.TB.good_of_exc5

#print axioms OMA.S_oeis_a369713.star_pq
#print axioms OMA.S_oeis_a369713.star_core4
#print axioms OMA.S_oeis_a369713.core4
#print axioms OMA.S_oeis_a369713.TB.good_of_exc4