import ClassificationS

/-!
# The converse of Theorem 4.1 (Theorem C): the partners are isomorphic

`theoremC` and `partner_three`, `partner_two_one`, `partner_four`, `partner_31`, `partner_41`
(`ClassificationC`) give the direction "an isomorphism `↓x ≅ V_B` with `x` non-simple forces
`shape B ∈ X` and `x̄` of the listed form". Here the converse: every listed `x` has
`↓x ≅ V_B`. Then each case is stated as an `↔`, and `multi_iff_XS` sums up.

Tools: the rewriting steps of the normal form (`nStep_iic_iso`: rule R2 and the split of an
isolated `u²v`), renaming colours (`iic_iso_map_on`), and gluings (`iso_of_gluing`), here for
families of monomials of degree at most three (`gluing_small`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section Cconv

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ### Small gluings -/

omit [DecidableEq β] in
/-- A family of monomials of degree `≥ 2` with sum dividing a monomial of degree `≤ 3` is empty
or a single monomial. -/
theorem small_sum_le {G : Multiset (Multiset α)} {T : Multiset α} (hT : T.card ≤ 3)
    (hG : ∀ D ∈ G, 2 ≤ D.card) : G.sum ≤ T ↔ G = 0 ∨ ∃ D, G = {D} ∧ D ≤ T := by
  constructor
  · intro h
    have h1 := two_mul_card_le_sum hG
    have h2 := Multiset.card_le_card h
    rcases Nat.lt_or_ge G.card 1 with h0 | h0
    · exact Or.inl (Multiset.card_eq_zero.mp (by omega))
    · obtain ⟨D, rfl⟩ := Multiset.card_eq_one.mp (by omega : G.card = 1)
      exact Or.inr ⟨D, rfl, by simpa using h⟩
  · rintro (rfl | ⟨D, rfl, hD⟩)
    · simp
    · simpa using hD

omit [DecidableEq α] [DecidableEq β] in
theorem card_le_of_inZ {Z : Multiset (Multiset α)} (hZ : ∀ B ∈ Z, B.card ≤ 3) {D : Multiset α}
    [DecidableEq α] (h : InZ Z D) : D.card ≤ 3 := by
  obtain ⟨-, B, hB, hDB⟩ := h
  exact (Multiset.card_le_card hDB).trans (hZ B hB)

/-- **Gluings of small families**: if all members have degree `≤ 3`, condition (a) of a gluing
reduces to `ψ` preserving divisibility on `M(Z)`. -/
theorem gluing_small {Z : Multiset (Multiset α)} {W : Multiset (Multiset β)}
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hZ3 : ∀ B ∈ Z, B.card ≤ 3) (hW3 : ∀ B ∈ W, B.card ≤ 3)
    (h1 : ∀ D, InZ Z D → InZ W (ψ D)) (h2 : ∀ E, InZ W E → InZ Z (φ E))
    (h3 : ∀ D, InZ Z D → φ (ψ D) = D) (h4 : ∀ E, InZ W E → ψ (φ E) = E)
    (hle : ∀ D T, InZ Z D → InZ Z T → (D ≤ T ↔ ψ D ≤ ψ T))
    (h6 : Z.map ψ = W) : Gluing Z W ψ φ := by
  refine ⟨h1, h2, h3, h4, ?_, h6⟩
  intro T hT G hG
  have hG2 : ∀ D ∈ G, 2 ≤ D.card := fun D hD => (hG D hD).1
  have hG2' : ∀ E ∈ G.map ψ, 2 ≤ E.card := by
    intro E hE
    obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
    exact (h1 D (hG D hD)).1
  rw [small_sum_le (card_le_of_inZ hZ3 hT) hG2,
    small_sum_le (card_le_of_inZ hW3 (h1 T hT)) hG2', Multiset.map_eq_zero]
  constructor
  · rintro (h | ⟨D, rfl, hD⟩)
    · exact Or.inl h
    · refine Or.inr ⟨ψ D, by simp, ?_⟩
      exact (hle D T (hG D (by simp)) hT).mp hD
  · rintro (h | ⟨E, hE, hET⟩)
    · exact Or.inl h
    · obtain ⟨D, rfl, rfl⟩ := Multiset.map_eq_singleton.mp hE
      exact Or.inr ⟨D, rfl, (hle D T (hG D (by simp)) hT).mpr hET⟩

omit [DecidableEq β] in
theorem mem_of_inZ_deg2 {Z : Multiset (Multiset α)} (hZ : ∀ B ∈ Z, B.card = 2)
    {D : Multiset α} (h : InZ Z D) : D ∈ Z := by
  obtain ⟨h2, B, hB, hDB⟩ := h
  rw [Multiset.eq_of_le_of_card_le hDB (by rw [hZ B hB]; exact h2)]
  exact hB

omit [DecidableEq β] in
theorem inZ_of_mem {Z : Multiset (Multiset α)} {D : Multiset α} (hD : D ∈ Z) (h2 : 2 ≤ D.card) :
    InZ Z D :=
  ⟨h2, D, hD, le_rfl⟩

/-- **Gluings of families of degree two**: any bijection of the members. -/
theorem gluing_deg2 {Z : Multiset (Multiset α)} {W : Multiset (Multiset β)}
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hZ : ∀ B ∈ Z, B.card = 2) (hW : ∀ B ∈ W, B.card = 2)
    (h1 : ∀ D ∈ Z, ψ D ∈ W) (h2 : ∀ E ∈ W, φ E ∈ Z)
    (h3 : ∀ D ∈ Z, φ (ψ D) = D) (h4 : ∀ E ∈ W, ψ (φ E) = E)
    (h6 : Z.map ψ = W) : Gluing Z W ψ φ := by
  refine gluing_small ψ φ (fun B hB => by rw [hZ B hB]; omega)
    (fun B hB => by rw [hW B hB]; omega)
    (fun D hD => inZ_of_mem (h1 D (mem_of_inZ_deg2 hZ hD)) (by rw [hW _ (h1 D (mem_of_inZ_deg2 hZ hD))]))
    (fun E hE => inZ_of_mem (h2 E (mem_of_inZ_deg2 hW hE)) (by rw [hZ _ (h2 E (mem_of_inZ_deg2 hW hE))]))
    (fun D hD => h3 D (mem_of_inZ_deg2 hZ hD)) (fun E hE => h4 E (mem_of_inZ_deg2 hW hE))
    ?_ h6
  intro D T hD hT
  have mD := mem_of_inZ_deg2 hZ hD
  have mT := mem_of_inZ_deg2 hZ hT
  have eqZ : D ≤ T ↔ D = T := ⟨fun h => Multiset.eq_of_le_of_card_le h (by rw [hZ D mD, hZ T mT]),
    fun h => h ▸ le_rfl⟩
  have eqW : ψ D ≤ ψ T ↔ ψ D = ψ T :=
    ⟨fun h => Multiset.eq_of_le_of_card_le h (by rw [hW _ (h1 D mD), hW _ (h1 T mT)]),
      fun h => h ▸ le_rfl⟩
  rw [eqZ, eqW]
  constructor
  · rintro rfl; rfl
  · intro h
    rw [← h3 D mD, ← h3 T mT, h]

/-! ### From a rewriting step to `V_B` -/

theorem iso_V_of_step {Z Z' : Multiset (Multiset β)} (hst : NStep Z Z') {B : Multiset β}
    (hB : 2 ≤ B.card) (hZ : Z = {B}) {t : Multiset β} (y : MultisetPartition t)
    (hy : nonunit y.blocks = Z') : Nonempty (Set.Iic y ≃o MultisetPartition B) := by
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  obtain ⟨e1⟩ := nStep_iic_iso hst (oneBlock B hB0) y (by rw [nonunit_oneBlock hB0 hB, hZ]) hy
  obtain ⟨e2⟩ := iic_simple_iso (oneBlock B hB0) hB (nonunit_oneBlock hB0 hB)
  exact ⟨e1.symm.trans e2⟩

/-- An element with prescribed non-unit blocks. -/
def mkY (W : Multiset (Multiset β)) (hW : ∀ D ∈ W, 2 ≤ D.card) : MultisetPartition W.sum :=
  ofBlocks W (ne_zero_of_two_le_all hW)

omit [DecidableEq β] in
theorem nonunit_mkY (W : Multiset (Multiset α)) (hW : ∀ D ∈ W, 2 ≤ D.card) :
    nonunit (mkY W hW).blocks = W :=
  nonunit_ofBlocks hW

omit [DecidableEq β] in
theorem isMulti_mkY (W : Multiset (Multiset α)) (hW : ∀ D ∈ W, 2 ≤ D.card) (h : 2 ≤ W.card) :
    IsMulti (mkY W hW) := by
  unfold IsMulti
  rw [nonunit_mkY]
  exact h

/-! ### The partners are isomorphic -/

/-- Type (3): `↓⟨E, E⟩ ≅ V(u³)` for every `E` of degree 2. -/
theorem conv_three (u : β) {s : Multiset α} (x : MultisetPartition s) {E : Multiset α}
    (hE : E.card = 2) (hx : nonunit x.blocks = {E, E}) :
    Nonempty (Set.Iic x ≃o MultisetPartition (Multiset.replicate 3 u)) := by
  have hW : ∀ D ∈ ({{u, u}, {u, u}} : Multiset (Multiset β)), 2 ≤ D.card := by simp
  let y := mkY _ hW
  obtain ⟨e2⟩ := iso_V_of_step (NStep.r2 u u 3 0 (Or.inl rfl) (Nat.zero_le _) (Or.inl rfl) 0
    (by simp)) (B := Multiset.replicate 3 u) (by simp) rfl y (by rw [nonunit_mkY]; rfl)
  have hgl : Gluing (nonunit x.blocks) (nonunit y.blocks) (fun _ => {u, u}) (fun _ => E) := by
    rw [hx, nonunit_mkY]
    refine gluing_deg2 _ _ (by simp [hE]) (by simp) (by simp) (by simp) ?_ (by simp) (by simp)
    intro D hD
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> rfl
  obtain ⟨Θ, -⟩ := iso_of_gluing hgl
  exact ⟨Θ.trans e2⟩

/-- Type (2,1): `↓⟨E₁, E₂⟩ ≅ V(a²b)` for distinct `E₁, E₂` of degree 2. -/
theorem conv_two_one {a b : β} (hab : a ≠ b) {s : Multiset α} (x : MultisetPartition s)
    {E1 E2 : Multiset α} (h1 : E1.card = 2) (h2 : E2.card = 2) (hne : E1 ≠ E2)
    (hx : nonunit x.blocks = {E1, E2}) :
    Nonempty (Set.Iic x ≃o MultisetPartition ({a, a, b} : Multiset β)) := by
  have hW : ∀ D ∈ ({{a, a}, {a, b}} : Multiset (Multiset β)), 2 ≤ D.card := by simp
  let y := mkY _ hW
  obtain ⟨e2⟩ := iso_V_of_step (NStep.iso a b hab 0 (by simp)) (B := {a, a, b}) (by simp) rfl y
    (by rw [nonunit_mkY]; rfl)
  have hab' : ({a, a} : Multiset β) ≠ {a, b} := by
    intro h
    have := congrArg (Multiset.count b) h
    simp [hab, hab.symm] at this
  have hgl : Gluing (nonunit x.blocks) (nonunit y.blocks)
      (fun D => if D = E1 then {a, a} else {a, b})
      (fun F => if F = {a, a} then E1 else E2) := by
    rw [hx, nonunit_mkY]
    refine gluing_deg2 _ _ (by simp [h1, h2]) (by simp) ?_ ?_ ?_ ?_ ?_
    · intro D hD
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
      rcases hD with rfl | rfl <;> simp [hne.symm, hab, hab.symm]
    · intro F hF
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
      rcases hF with rfl | rfl <;> simp [hab'.symm, hab, hab.symm]
    · intro D hD
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
      rcases hD with rfl | rfl <;> simp [hne.symm, hab'.symm, hab, hab.symm]
    · intro F hF
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
      rcases hF with rfl | rfl <;> simp [hne.symm, hab'.symm, hab, hab.symm]
    · simp [hne.symm, hab, hab.symm]
  obtain ⟨Θ, -⟩ := iso_of_gluing hgl
  exact ⟨Θ.trans e2⟩

/-- Type (4): `↓⟨g², g³⟩ ≅ V(u⁴)`. -/
theorem conv_four (u : β) {s : Multiset α} (x : MultisetPartition s) {g : α}
    (hx : nonunit x.blocks = {Multiset.replicate 2 g, Multiset.replicate 3 g}) :
    Nonempty (Set.Iic x ≃o MultisetPartition (Multiset.replicate 4 u)) := by
  have hW : ∀ D ∈ ({Multiset.replicate 2 u, Multiset.replicate 3 u} : Multiset (Multiset β)),
      2 ≤ D.card := by simp
  let y := mkY _ hW
  obtain ⟨e2⟩ := iso_V_of_step (NStep.r2 u u 4 0 (Or.inr rfl) (Nat.zero_le _) (Or.inl rfl) 0
    (by simp)) (B := Multiset.replicate 4 u) (by simp) rfl y (by rw [nonunit_mkY]; rfl)
  obtain ⟨Θ, -⟩ := iic_iso_map_on (fun _ => u) (fun _ => g) x y
    (by
      intro D hD c hc
      rw [hx] at hD
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
      rcases hD with rfl | rfl <;> exact (Multiset.eq_of_mem_replicate hc).symm)
    (by rw [nonunit_mkY, hx]; simp [Multiset.map_replicate])
  exact ⟨Θ.trans e2⟩

/-- The target of shape `(3,1)` in `partner_31`. -/
theorem tb31_eq (u v : β) :
    tb v u 3 1 = (({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v]) := by
  rw [tb, add_comm, Multiset.replicate_one, Multiset.singleton_add]
  rfl

theorem tb41_eq (u v : β) :
    tb v u 4 1 = (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v]) := by
  rw [tb, add_comm, Multiset.replicate_one, Multiset.singleton_add]
  rfl

theorem tb21_eq (u v : β) : tb v u 2 1 = {u, v, v} := by
  rw [tb, add_comm, Multiset.replicate_one, Multiset.singleton_add]
  rfl

/-- Type (3,1), first partner: `↓⟨q², pq²⟩ ≅ V(uv³)`. -/
theorem conv_31a {u v : β} (huv : u ≠ v) {s : Multiset α} (x : MultisetPartition s) {p q : α}
    (hpq : p ≠ q) (hx : nonunit x.blocks = {{q, q}, {p, q, q}}) :
    Nonempty (Set.Iic x ≃o MultisetPartition (({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) := by
  have hW : ∀ D ∈ ({{v, v}, {u, v, v}} : Multiset (Multiset β)), 2 ≤ D.card := by simp
  let y := mkY _ hW
  obtain ⟨e2⟩ := iso_V_of_step (NStep.r2 v u 3 1 (Or.inl rfl) le_rfl (Or.inr huv.symm) 0
    (by simp)) (B := ({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v]) (by simp) (by rw [tb31_eq]; rfl) y
    (by rw [nonunit_mkY, tb21_eq]; rfl)
  obtain ⟨Θ, -⟩ := iic_iso_map_on (fun c => if c = q then v else u)
    (fun b => if b = v then q else p) x y
    (by
      intro D hD c hc
      rw [hx] at hD
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
      rcases hD with rfl | rfl <;>
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc <;>
        rcases hc with rfl | rfl | rfl <;> simp [hpq, huv])
    (by rw [nonunit_mkY, hx]; simp [hpq])
  exact ⟨Θ.trans e2⟩

/-- `↓⟨01, 011⟩ ≅ ↓⟨11, 011⟩` over two colours, by the gluing exchanging `01 ↔ 11`
(an automorphism of `V(01²)`); finite checks by `decide`. -/
def swap01 (D : Multiset (Fin 2)) : Multiset (Fin 2) :=
  if D = {0, 1} then {1, 1} else if D = {1, 1} then {0, 1} else D

theorem inZ_elim {Z : Multiset (Multiset α)} {P : Multiset α → Prop}
    (h : ∀ B ∈ Z, ∀ D ∈ B.powerset, 2 ≤ D.card → P D) : ∀ D, InZ Z D → P D := by
  rintro D ⟨h2, B, hB, hDB⟩
  exact h B hB D (Multiset.mem_powerset.mpr hDB) h2

/-- The non-unit divisors of members of `{01, 011}` and of `{11, 011}`. -/
def L01 : List (Multiset (Fin 2)) := [{0, 1}, {1, 1}, {0, 1, 1}]

theorem mem_L01_of_inZ {Z : Multiset (Multiset (Fin 2))}
    (hZ : ∀ B ∈ Z, ∀ D ∈ B.powerset, 2 ≤ D.card → D ∈ L01) {D : Multiset (Fin 2)}
    (h : InZ Z D) : D ∈ L01 :=
  inZ_elim hZ D h

theorem inZ_pair {A B D : Multiset (Fin 2)} (h2 : 2 ≤ D.card) (h : D ≤ A ∨ D ≤ B) :
    InZ {A, B} D := by
  rcases h with h | h
  · exact ⟨h2, A, by simp, h⟩
  · exact ⟨h2, B, by simp, h⟩

theorem gluing_swap01 :
    Gluing ({{0, 1}, {0, 1, 1}} : Multiset (Multiset (Fin 2))) {{1, 1}, {0, 1, 1}} swap01
      swap01 := by
  have m0 : ∀ D, InZ ({{0, 1}, {0, 1, 1}} : Multiset (Multiset (Fin 2))) D → D ∈ L01 :=
    fun D => mem_L01_of_inZ (by decide)
  have m1 : ∀ D, InZ ({{1, 1}, {0, 1, 1}} : Multiset (Multiset (Fin 2))) D → D ∈ L01 :=
    fun D => mem_L01_of_inZ (by decide)
  refine gluing_small swap01 swap01 (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ (by decide)
  · intro D hD
    have k : ∀ D ∈ L01, 2 ≤ (swap01 D).card ∧ (swap01 D ≤ {1, 1} ∨ swap01 D ≤ {0, 1, 1}) := by
      decide
    exact inZ_pair (k D (m0 D hD)).1 (k D (m0 D hD)).2
  · intro D hD
    have k : ∀ D ∈ L01, 2 ≤ (swap01 D).card ∧ (swap01 D ≤ {0, 1} ∨ swap01 D ≤ {0, 1, 1}) := by
      decide
    exact inZ_pair (k D (m1 D hD)).1 (k D (m1 D hD)).2
  · intro D hD
    have k : ∀ D ∈ L01, swap01 (swap01 D) = D := by decide
    exact k D (m0 D hD)
  · intro D hD
    have k : ∀ D ∈ L01, swap01 (swap01 D) = D := by decide
    exact k D (m1 D hD)
  · intro D T hD hT
    have k : ∀ D ∈ L01, ∀ T ∈ L01, (D ≤ T ↔ swap01 D ≤ swap01 T) := by decide
    exact k D (m0 D hD) T (m0 T hT)

/-- Type (3,1), second partner: `↓⟨pq, pq²⟩ ≅ V(uv³)`. -/
theorem conv_31b {u v : β} (huv : u ≠ v) {s : Multiset α} (x : MultisetPartition s) {p q : α}
    (hpq : p ≠ q) (hx : nonunit x.blocks = {{p, q}, {p, q, q}}) :
    Nonempty (Set.Iic x ≃o MultisetPartition (({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) := by
  have hW0 : ∀ D ∈ ({{0, 1}, {0, 1, 1}} : Multiset (Multiset (Fin 2))), 2 ≤ D.card := by decide
  have hW1 : ∀ D ∈ ({{1, 1}, {0, 1, 1}} : Multiset (Multiset (Fin 2))), 2 ≤ D.card := by decide
  let y0 := mkY _ hW0
  let y1 := mkY _ hW1
  obtain ⟨Θ0, -⟩ := iic_iso_map_on ![p, q] (fun c => if c = p then 0 else 1) y0 x
    (by
      intro D hD c hc
      fin_cases c <;> simp [hpq.symm])
    (by rw [nonunit_mkY, hx]; simp)
  obtain ⟨Θ1, -⟩ := iso_of_gluing (x := y0) (y := y1)
    (by rw [nonunit_mkY, nonunit_mkY]; exact gluing_swap01)
  obtain ⟨e⟩ := conv_31a huv y1 (p := (0 : Fin 2)) (q := 1) (by decide)
    (by rw [nonunit_mkY])
  exact ⟨(Θ0.symm.trans Θ1).trans e⟩

/-- Type (4,1): `↓⟨q², pq³⟩ ≅ V(uv⁴)`. -/
theorem conv_41 {u v : β} (huv : u ≠ v) {s : Multiset α} (x : MultisetPartition s) {p q : α}
    (hpq : p ≠ q) (hx : nonunit x.blocks = {{q, q}, {p, q, q, q}}) :
    Nonempty (Set.Iic x ≃o
      MultisetPartition (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) := by
  have hW : ∀ D ∈ ({{v, v}, {u, v, v, v}} : Multiset (Multiset β)), 2 ≤ D.card := by simp
  let y := mkY _ hW
  obtain ⟨e2⟩ := iso_V_of_step (NStep.r2 v u 4 1 (Or.inr rfl) le_rfl (Or.inr huv.symm) 0
    (by simp)) (B := ({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v]) (by simp)
    (by rw [tb41_eq]; rfl) y
    (by rw [nonunit_mkY, show 4 - 1 = 3 from rfl, tb31_eq]; rfl)
  obtain ⟨Θ, -⟩ := iic_iso_map_on (fun c => if c = q then v else u)
    (fun b => if b = v then q else p) x y
    (by
      intro D hD c hc
      rw [hx] at hD
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
      rcases hD with rfl | rfl <;>
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc <;>
        rcases hc with rfl | rfl | rfl | rfl <;> simp [hpq, huv])
    (by rw [nonunit_mkY, hx]; simp [hpq])
  exact ⟨Θ.trans e2⟩

/-! ### Theorem 4.1 as equivalences -/

/-- **(3)**: for non-simple `x`, `↓x ≅ V(u³)` iff `x̄ = ⟨E, E⟩` with `deg E = 2`. -/
theorem iff_three (u : β) {s : Multiset α} (x : MultisetPartition s) (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o MultisetPartition (Multiset.replicate 3 u)) ↔
      ∃ E : Multiset α, E.card = 2 ∧ nonunit x.blocks = {E, E} := by
  constructor
  · rintro ⟨Φ⟩; exact partner_three u x hx Φ
  · rintro ⟨E, hE, h⟩; exact conv_three u x hE h

/-- **(2,1)**: for non-simple `x`, `↓x ≅ V(a²b)` iff `x̄ = ⟨E₁, E₂⟩` with distinct `E₁, E₂` of
degree 2. -/
theorem iff_two_one {a b : β} (hab : a ≠ b) {s : Multiset α} (x : MultisetPartition s)
    (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o MultisetPartition ({a, a, b} : Multiset β)) ↔
      ∃ E1 E2 : Multiset α, E1.card = 2 ∧ E2.card = 2 ∧ E1 ≠ E2 ∧
        nonunit x.blocks = {E1, E2} := by
  constructor
  · rintro ⟨Φ⟩; exact partner_two_one hab x hx Φ
  · rintro ⟨E1, E2, h1, h2, hne, h⟩; exact conv_two_one hab x h1 h2 hne h

/-- **(4)**: for non-simple `x`, `↓x ≅ V(u⁴)` iff `x̄ = ⟨g², g³⟩`. -/
theorem iff_four (u : β) {s : Multiset α} (x : MultisetPartition s) (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o MultisetPartition (Multiset.replicate 4 u)) ↔
      ∃ g : α, nonunit x.blocks = {Multiset.replicate 2 g, Multiset.replicate 3 g} := by
  constructor
  · rintro ⟨Φ⟩; exact partner_four u x hx Φ
  · rintro ⟨g, h⟩; exact conv_four u x h

/-- **(3,1)**: for non-simple `x`, `↓x ≅ V(uv³)` iff `x̄ = ⟨q², pq²⟩` or `⟨pq, pq²⟩`
(`p ≠ q`). -/
theorem iff_31 {u v : β} (huv : u ≠ v) {s : Multiset α} (x : MultisetPartition s)
    (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o MultisetPartition (({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) ↔
      ∃ p q : α, p ≠ q ∧ (nonunit x.blocks = {{q, q}, {p, q, q}} ∨
        nonunit x.blocks = {{p, q}, {p, q, q}}) := by
  constructor
  · rintro ⟨Φ⟩; exact partner_31 huv x hx Φ
  · rintro ⟨p, q, hpq, h | h⟩
    · exact conv_31a huv x hpq h
    · exact conv_31b huv x hpq h

/-- **(4,1)**: for non-simple `x`, `↓x ≅ V(uv⁴)` iff `x̄ = ⟨q², pq³⟩` (`p ≠ q`). -/
theorem iff_41 {u v : β} (huv : u ≠ v) {s : Multiset α} (x : MultisetPartition s)
    (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o
      MultisetPartition (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) ↔
      ∃ p q : α, p ≠ q ∧ nonunit x.blocks = {{q, q}, {p, q, q, q}} := by
  constructor
  · rintro ⟨Φ⟩; exact partner_41 huv x hx Φ
  · rintro ⟨p, q, hpq, h⟩; exact conv_41 huv x hpq h

/-- **Theorem 4.1** (both directions, colours of the same type as `B`): `V_B` is isomorphic to
the lower interval of a non-simple element iff `shape B ∈ X = {(2,1), (3), (4), (3,1), (4,1)}`. -/
theorem multi_iff_XS (B : Multiset β) :
    (∃ (s : Multiset β) (x : MultisetPartition s), IsMulti x ∧
      Nonempty (Set.Iic x ≃o MultisetPartition B)) ↔ shape B ∈ XS := by
  constructor
  · rintro ⟨s, x, hx, ⟨Φ⟩⟩
    by_contra h
    exact theoremC B h s x hx Φ
  · intro h
    simp only [XS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · -- (2,1)
      obtain ⟨g, hg, hB⟩ := explicit_two_gen h
      have hne : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
      have hB' : B = {g 0, g 0, g 1} := by rw [hB]; rfl
      have hW : ∀ D ∈ ({{g 0, g 0}, {g 0, g 1}} : Multiset (Multiset β)), 2 ≤ D.card := by simp
      have hab' : ({g 0, g 0} : Multiset β) ≠ {g 0, g 1} := by
        intro h
        have := congrArg (Multiset.count (g 1)) h
        simp [hne, hne.symm] at this
      refine ⟨_, mkY _ hW, isMulti_mkY _ hW (by simp), ?_⟩
      rw [hB']
      exact conv_two_one hne _ (by simp) (by simp) hab' (nonunit_mkY _ hW)
    · -- (3)
      obtain ⟨g, hB⟩ := eq_replicate_of_shape () (m := 3) (by norm_num)
        (by rw [h]; decide)
      have hW : ∀ D ∈ ({{g, g}, {g, g}} : Multiset (Multiset β)), 2 ≤ D.card := by simp
      refine ⟨_, mkY _ hW, isMulti_mkY _ hW (by simp), ?_⟩
      rw [hB]
      exact conv_three g _ (E := {g, g}) (by simp) (nonunit_mkY _ hW)
    · -- (4)
      obtain ⟨g, hB⟩ := eq_replicate_of_shape () (m := 4) (by norm_num)
        (by rw [h]; decide)
      have hW : ∀ D ∈ ({Multiset.replicate 2 g, Multiset.replicate 3 g} :
          Multiset (Multiset β)), 2 ≤ D.card := by simp
      refine ⟨_, mkY _ hW, isMulti_mkY _ hW (by simp), ?_⟩
      rw [hB]
      exact conv_four g _ (nonunit_mkY _ hW)
    · -- (3,1)
      obtain ⟨g, hg, hB⟩ := explicit_two_gen h
      have hne : g 1 ≠ g 0 := fun h' => absurd (hg h') (by decide)
      have hB' : B = (({0, 1, 1, 1} : Multiset (Fin 2)).map ![g 1, g 0]) := by
        rw [hB, ← tb31_eq]; rfl
      have hW : ∀ D ∈ ({{g 0, g 0}, {g 1, g 0, g 0}} : Multiset (Multiset β)), 2 ≤ D.card := by
        simp
      refine ⟨_, mkY _ hW, isMulti_mkY _ hW (by simp), ?_⟩
      rw [hB']
      exact conv_31a hne _ hne (nonunit_mkY _ hW)
    · -- (4,1)
      obtain ⟨g, hg, hB⟩ := explicit_two_gen h
      have hne : g 1 ≠ g 0 := fun h' => absurd (hg h') (by decide)
      have hB' : B = (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![g 1, g 0]) := by
        rw [hB, ← tb41_eq]; rfl
      have hW : ∀ D ∈ ({{g 0, g 0}, {g 1, g 0, g 0, g 0}} : Multiset (Multiset β)),
          2 ≤ D.card := by simp
      refine ⟨_, mkY _ hW, isMulti_mkY _ hW (by simp), ?_⟩
      rw [hB']
      exact conv_41 hne _ hne (nonunit_mkY _ hW)

end Cconv

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.conv_three
#print axioms OMA.S_oeis_a369713.conv_two_one
#print axioms OMA.S_oeis_a369713.conv_four
#print axioms OMA.S_oeis_a369713.conv_31a
#print axioms OMA.S_oeis_a369713.conv_31b
#print axioms OMA.S_oeis_a369713.conv_41
#print axioms OMA.S_oeis_a369713.iff_three
#print axioms OMA.S_oeis_a369713.iff_two_one
#print axioms OMA.S_oeis_a369713.iff_four
#print axioms OMA.S_oeis_a369713.iff_31
#print axioms OMA.S_oeis_a369713.iff_41
#print axioms OMA.S_oeis_a369713.multi_iff_XS
