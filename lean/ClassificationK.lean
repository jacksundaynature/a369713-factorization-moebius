import ClassificationS


/-!
# Lemma 6.13 (the small components) and the repair step of Theorem 1.2

For each of the nine kinds of `NineKind`, the poset `↓K` is transported to colours `Fin n`
(`liftM`), and a finite certificate `KindOK` is checked by `decide +kernel`:
the list `C` of all non-unit models of `↓K` (complete by `CompOK`), its twin pairs, a list of
involutive automorphisms, and for every crossing pattern either an automorphism that makes the
isomorphism good on `↓K` (`FixOK`), or a refutation (`P4Ref`: a non-simple image would cover two
simple images of rank `≥ 2`), or an external refutation (`ext`, only for `⟨u⁴, u²⟩`, by
Proposition 6.6). `local_good` is Lemma 6.13 for an isomorphism between normal forms;
`step_gen`/`step_kind` extend the automorphism of `↓K` to `↓x` (`splitIso`) and show that the
number of bad elements drops.
-/


/-! Finite data for Lemma 6.13: the nine small components over `Fin n`. -/

namespace OMA.S_oeis_a369713

set_option Elab.async false

abbrev MM (n : ℕ) := Multiset (Multiset (Fin n))

section finK
variable {n : ℕ}

/-- Non-unit sub-monomials of `S`. -/
def subMonos (S : Multiset (Fin n)) : MM n := (S.powerset.filter (fun D => 2 ≤ D.card)).dedup

/-- Multisets of at most `m` members of `P`. -/
def msets (P : MM n) : ℕ → Multiset (MM n)
  | 0 => {0}
  | m + 1 => {0} + (P ×ˢ msets P m).map (fun p => p.1 ::ₘ p.2)

/-- Sums of one model below each block of the list `l` (covers every model packing into `l`). -/
def sumsOf : List (Multiset (Fin n)) → Multiset (MM n)
  | [] => {0}
  | B :: l => (msets (subMonos B) (B.card / 2) ×ˢ sumsOf l).map (fun p => p.1 + p.2)

/-- `C` lists the models packing into the blocks `l`, and nothing else. -/
def CompOK (l : List (Multiset (Fin n))) (C : Multiset (MM n)) : Prop :=
  (∀ H ∈ sumsOf l, Pack H (l : Multiset (Multiset (Fin n))) → H ∈ C) ∧
  ∀ N ∈ C, Pack N (l : Multiset (Multiset (Fin n)))

instance (l : List (Multiset (Fin n))) (C : Multiset (MM n)) : Decidable (CompOK l C) := by
  unfold CompOK; infer_instance

/-- A finite substitution: the first pair `(N, N')` with `N` equal to the argument. -/
def applySw (σ : List (MM n × MM n)) (N : MM n) : MM n :=
  match σ.find? (fun p => decide (p.1 = N)) with
  | some p => p.2
  | none => N

/-- `applySw σ` is an involutive automorphism of `↓K₀` (on non-unit models). -/
def AutOK (C : Multiset (MM n)) (σ : List (MM n × MM n)) : Prop :=
  applySw σ 0 = 0 ∧
  (∀ N ∈ C, applySw σ N ∈ C ∧ applySw σ (applySw σ N) = N) ∧
  ∀ N ∈ C, ∀ N' ∈ C, Pack N N' → Pack (applySw σ N) (applySw σ N')

/-- The decidable copy of `TwinOf` over `Fin n`. -/
def TwinOfF (k : ℕ) (P Q : MM n) : Prop :=
  (k = 0 ∧ ∃ u, P = {{u, u, u}} ∧ Q = {{u, u}, {u, u}}) ∨
  (k = 1 ∧ ∃ u v, u ≠ v ∧ P = {{u, u, v}} ∧ Q = {{u, u}, {u, v}}) ∨
  (k = 2 ∧ ∃ u, P = {{u, u, u, u}} ∧ Q = {{u, u, u}, {u, u}})

instance (k : ℕ) (P Q : MM n) : Decidable (TwinOfF k P Q) := by
  unfold TwinOfF; infer_instance

theorem twinOfF_iff {k : ℕ} {P Q : MM n} : TwinOfF k P Q ↔ TwinOf k P Q := Iff.rfl

def rk0 (N : MM n) : ℕ := N.sum.card - N.card

/-- Crossing flags: `c` lists, for each twin pair, whether the isomorphism crosses there. -/
def crossP (pairs : List (MM n × MM n)) (c : List Bool) (N : MM n) : Bool :=
  (pairs.zip c).any (fun x => x.2 && decide (x.1.1 = N))

def crossQ (pairs : List (MM n × MM n)) (c : List Bool) (N : MM n) : Bool :=
  (pairs.zip c).any (fun x => x.2 && decide (x.1.2 = N))

/-- Predicted simplicity of the image of `N` under an isomorphism with crossing pattern `c`. -/
def sImg (pairs : List (MM n × MM n)) (c : List Bool) (N : MM n) : Bool :=
  if crossP pairs c N then false else if crossQ pairs c N then true else decide (N.card = 1)

/-- All Boolean lists of length `k`. -/
def allPat : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allPat k).flatMap (fun l => [false :: l, true :: l])

def FixOK (C : Multiset (MM n)) (pairs : List (MM n × MM n)) (c : List Bool) (σ : List (MM n × MM n)) :
    Prop :=
  ∀ N ∈ C, decide (N.card = 1) = sImg pairs c (applySw σ N)

/-- A pattern refuted because a non-simple image would cover two simple images of rank `≥ 2`. -/
def P4Ref (C : Multiset (MM n)) (pairs : List (MM n × MM n)) (c : List Bool) : Prop :=
  ¬ ∀ w ∈ C, ∀ t1 ∈ C, ∀ t2 ∈ C, ¬ (sImg pairs c w = false ∧ t1 ≠ t2 ∧
    2 ≤ rk0 t1 ∧ 2 ≤ rk0 t2 ∧ Pack t1 w ∧ Pack t2 w ∧ rk0 t1 + 1 = rk0 w ∧
    rk0 t2 + 1 = rk0 w ∧ sImg pairs c t1 = true ∧ sImg pairs c t2 = true)

instance (C : Multiset (MM n)) (σ : List (MM n × MM n)) : Decidable (AutOK C σ) := by
  unfold AutOK; infer_instance

instance (C : Multiset (MM n)) (pairs : List (MM n × MM n)) (c : List Bool) (σ : List (MM n × MM n)) :
    Decidable (FixOK C pairs c σ) := by
  unfold FixOK; infer_instance

instance (C : Multiset (MM n)) (pairs : List (MM n × MM n)) (c : List Bool) : Decidable (P4Ref C pairs c) := by
  unfold P4Ref; infer_instance

/-- Everything Lemma 6.13 needs about one small component, checked by `decide`. -/
def KindOK (C : Multiset (MM n)) (pairs : List (MM n × MM n)) (auts : List (List (MM n × MM n)))
    (ext : List (List Bool)) : Prop :=
  (∀ N ∈ C, ∀ D ∈ N, 2 ≤ D.card) ∧
  (∀ pq ∈ pairs, pq.1 ∈ C ∧ pq.2 ∈ C ∧ pq.1.card = 1 ∧ pq.2.card = 2) ∧
  (∀ pq ∈ pairs, ∀ pq' ∈ pairs, (pq.1 = pq'.1 ∨ pq.2 = pq'.2) → pq = pq') ∧
  (∀ P ∈ C, ∀ Q ∈ C,
    (TwinOfF 0 P Q ∨ TwinOfF 1 P Q ∨ TwinOfF 2 P Q) → (P, Q) ∈ pairs) ∧
  (∀ σ ∈ auts, AutOK C σ) ∧
  ∀ c ∈ allPat pairs.length, (∃ σ ∈ auts, FixOK C pairs c σ) ∨ P4Ref C pairs c ∨ c ∈ ext

instance (C : Multiset (MM n)) (pairs : List (MM n × MM n)) (auts : List (List (MM n × MM n)))
    (ext : List (List Bool)) : Decidable (KindOK C pairs auts ext) := by
  unfold KindOK; infer_instance

end finK

/-! ### The nine kinds (`u = 0`, `v = 1`, `w = 2`) -/

def KU5 : List (Multiset (Fin 1)) := [{0, 0, 0, 0, 0}]
def PU5 : List (MM 1 × MM 1) :=
  [({{0, 0, 0}}, {{0, 0}, {0, 0}}),
   ({{0, 0, 0, 0}}, {{0, 0}, {0, 0, 0}})]
def AU5 : List (List (MM 1 × MM 1)) :=
  [[],
   [({{0, 0}, {0, 0, 0}}, {{0, 0, 0, 0}}), ({{0, 0, 0, 0}}, {{0, 0}, {0, 0, 0}})],
   [({{0, 0}, {0, 0}}, {{0, 0, 0}}), ({{0, 0, 0}}, {{0, 0}, {0, 0}})],
   [({{0, 0}, {0, 0}}, {{0, 0, 0}}), ({{0, 0}, {0, 0, 0}}, {{0, 0, 0, 0}}), ({{0, 0, 0}}, {{0, 0}, {0, 0}}), ({{0, 0, 0, 0}}, {{0, 0}, {0, 0, 0}})]]
def EU5 : List (List Bool) := []

def KU3U2 : List (Multiset (Fin 1)) := [{0, 0, 0}, {0, 0}]
def PU3U2 : List (MM 1 × MM 1) :=
  [({{0, 0, 0}}, {{0, 0}, {0, 0}})]
def AU3U2 : List (List (MM 1 × MM 1)) :=
  [[],
   [({{0, 0}, {0, 0}}, {{0, 0, 0}}), ({{0, 0, 0}}, {{0, 0}, {0, 0}})]]
def EU3U2 : List (List Bool) := []

def KU3U3 : List (Multiset (Fin 1)) := [{0, 0, 0}, {0, 0, 0}]
def PU3U3 : List (MM 1 × MM 1) :=
  [({{0, 0, 0}}, {{0, 0}, {0, 0}})]
def AU3U3 : List (List (MM 1 × MM 1)) :=
  [[],
   [({{0, 0}, {0, 0}}, {{0, 0, 0}}), ({{0, 0, 0}}, {{0, 0}, {0, 0}})]]
def EU3U3 : List (List Bool) := []

def KU4U2 : List (Multiset (Fin 1)) := [{0, 0, 0, 0}, {0, 0}]
def PU4U2 : List (MM 1 × MM 1) :=
  [({{0, 0, 0}}, {{0, 0}, {0, 0}}),
   ({{0, 0, 0, 0}}, {{0, 0}, {0, 0, 0}})]
def AU4U2 : List (List (MM 1 × MM 1)) :=
  [[],
   [({{0, 0}, {0, 0, 0}}, {{0, 0, 0, 0}}), ({{0, 0, 0, 0}}, {{0, 0}, {0, 0, 0}})]]
def EU4U2 : List (List Bool) := [[true, false], [true, true]]

def KUUVU : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 0}]
def PUUVU : List (MM 2 × MM 2) :=
  [({{0, 0, 1}}, {{0, 0}, {0, 1}})]
def AUUVU : List (List (MM 2 × MM 2)) :=
  [[],
   [({{0, 0}, {0, 1}}, {{0, 0, 1}}), ({{0, 0, 1}}, {{0, 0}, {0, 1}})]]
def EUUVU : List (List Bool) := []

def KUUVUV : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 1}]
def PUUVUV : List (MM 2 × MM 2) :=
  [({{0, 0, 1}}, {{0, 0}, {0, 1}})]
def AUUVUV : List (List (MM 2 × MM 2)) :=
  [[],
   [({{0, 0}, {0, 1}}, {{0, 0, 1}}), ({{0, 0, 1}}, {{0, 0}, {0, 1}})]]
def EUUVUV : List (List Bool) := []

def KUUVUVV : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 1, 1}]
def PUUVUVV : List (MM 2 × MM 2) :=
  [({{0, 0, 1}}, {{0, 0}, {0, 1}}),
   ({{0, 1, 1}}, {{0, 1}, {1, 1}})]
def AUUVUVV : List (List (MM 2 × MM 2)) :=
  [[],
   [({{0, 0}, {0, 1}}, {{0, 0, 1}}), ({{0, 0}, {0, 1, 1}}, {{0, 0, 1}, {1, 1}}), ({{0, 0, 1}}, {{0, 0}, {0, 1}}), ({{0, 0, 1}, {1, 1}}, {{0, 0}, {0, 1, 1}}), ({{0, 1}, {1, 1}}, {{0, 1, 1}}), ({{0, 1, 1}}, {{0, 1}, {1, 1}})]]
def EUUVUVV : List (List Bool) := []

def KUUVUUW : List (Multiset (Fin 3)) := [{0, 0, 1}, {0, 0, 2}]
def PUUVUUW : List (MM 3 × MM 3) :=
  [({{0, 0, 1}}, {{0, 0}, {0, 1}}),
   ({{0, 0, 2}}, {{0, 0}, {0, 2}})]
def AUUVUUW : List (List (MM 3 × MM 3)) :=
  [[],
   [({{0, 0}, {0, 1}}, {{0, 0, 1}}), ({{0, 0}, {0, 2}}, {{0, 0, 2}}), ({{0, 0, 1}}, {{0, 0}, {0, 1}}), ({{0, 0, 1}, {0, 2}}, {{0, 0, 2}, {0, 1}}), ({{0, 0, 2}}, {{0, 0}, {0, 2}}), ({{0, 0, 2}, {0, 1}}, {{0, 0, 1}, {0, 2}})]]
def EUUVUUW : List (List Bool) := []

def KUUVUUV : List (Multiset (Fin 2)) := [{0, 0, 1}, {0, 0, 1}]
def PUUVUUV : List (MM 2 × MM 2) :=
  [({{0, 0, 1}}, {{0, 0}, {0, 1}})]
def AUUVUUV : List (List (MM 2 × MM 2)) :=
  [[],
   [({{0, 0}, {0, 1}}, {{0, 0, 1}}), ({{0, 0, 1}}, {{0, 0}, {0, 1}})]]
def EUUVUUV : List (List Bool) := []

def CU5 : Multiset (MM 1) :=
  {0,
   {{0, 0}},
   {{0, 0}, {0, 0}},
   {{0, 0, 0}},
   {{0, 0}, {0, 0, 0}},
   {{0, 0, 0, 0}},
   {{0, 0, 0, 0, 0}}}

def CU3U2 : Multiset (MM 1) :=
  {0,
   {{0, 0}},
   {{0, 0}, {0, 0}},
   {{0, 0, 0}},
   {{0, 0}, {0, 0, 0}}}

def CU3U3 : Multiset (MM 1) :=
  {0,
   {{0, 0}},
   {{0, 0}, {0, 0}},
   {{0, 0, 0}},
   {{0, 0}, {0, 0, 0}},
   {{0, 0, 0}, {0, 0, 0}}}

def CU4U2 : Multiset (MM 1) :=
  {0,
   {{0, 0}},
   {{0, 0}, {0, 0}},
   {{0, 0, 0}},
   {{0, 0}, {0, 0}, {0, 0}},
   {{0, 0}, {0, 0, 0}},
   {{0, 0, 0, 0}},
   {{0, 0}, {0, 0, 0, 0}}}

def CUUVU : Multiset (MM 2) :=
  {0,
   {{0, 0}},
   {{0, 1}},
   {{0, 0}, {0, 0}},
   {{0, 0}, {0, 1}},
   {{0, 0, 1}},
   {{0, 0}, {0, 0, 1}}}

def CUUVUV : Multiset (MM 2) :=
  {0,
   {{0, 0}},
   {{0, 1}},
   {{0, 0}, {0, 1}},
   {{0, 0, 1}},
   {{0, 1}, {0, 1}},
   {{0, 0, 1}, {0, 1}}}

def CUUVUVV : Multiset (MM 2) :=
  {0,
   {{0, 0}},
   {{0, 1}},
   {{1, 1}},
   {{0, 0}, {0, 1}},
   {{0, 0}, {1, 1}},
   {{0, 0, 1}},
   {{0, 1}, {0, 1}},
   {{0, 1}, {1, 1}},
   {{0, 1, 1}},
   {{0, 0}, {0, 1, 1}},
   {{0, 0, 1}, {0, 1}},
   {{0, 0, 1}, {1, 1}},
   {{0, 1}, {0, 1, 1}},
   {{0, 0, 1}, {0, 1, 1}}}

def CUUVUUW : Multiset (MM 3) :=
  {0,
   {{0, 0}},
   {{0, 1}},
   {{0, 2}},
   {{0, 0}, {0, 0}},
   {{0, 0}, {0, 1}},
   {{0, 0}, {0, 2}},
   {{0, 0, 1}},
   {{0, 0, 2}},
   {{0, 1}, {0, 2}},
   {{0, 0}, {0, 0, 1}},
   {{0, 0}, {0, 0, 2}},
   {{0, 0, 1}, {0, 2}},
   {{0, 0, 2}, {0, 1}},
   {{0, 0, 1}, {0, 0, 2}}}

def CUUVUUV : Multiset (MM 2) :=
  {0,
   {{0, 0}},
   {{0, 1}},
   {{0, 0}, {0, 0}},
   {{0, 0}, {0, 1}},
   {{0, 0, 1}},
   {{0, 1}, {0, 1}},
   {{0, 0}, {0, 0, 1}},
   {{0, 0, 1}, {0, 1}},
   {{0, 0, 1}, {0, 0, 1}}}

theorem comp_U5 : CompOK KU5 CU5 := by decide +kernel

theorem kindOK_U5 : KindOK CU5 PU5 AU5 EU5 := by decide +kernel

theorem comp_U3U2 : CompOK KU3U2 CU3U2 := by decide +kernel

theorem kindOK_U3U2 : KindOK CU3U2 PU3U2 AU3U2 EU3U2 := by decide +kernel

theorem comp_U3U3 : CompOK KU3U3 CU3U3 := by decide +kernel

theorem kindOK_U3U3 : KindOK CU3U3 PU3U3 AU3U3 EU3U3 := by decide +kernel

theorem comp_U4U2 : CompOK KU4U2 CU4U2 := by decide +kernel

theorem kindOK_U4U2 : KindOK CU4U2 PU4U2 AU4U2 EU4U2 := by decide +kernel

theorem comp_UUVU : CompOK KUUVU CUUVU := by decide +kernel

theorem kindOK_UUVU : KindOK CUUVU PUUVU AUUVU EUUVU := by decide +kernel

theorem comp_UUVUV : CompOK KUUVUV CUUVUV := by decide +kernel

theorem kindOK_UUVUV : KindOK CUUVUV PUUVUV AUUVUV EUUVUV := by decide +kernel

theorem comp_UUVUVV : CompOK KUUVUVV CUUVUVV := by decide +kernel

theorem kindOK_UUVUVV : KindOK CUUVUVV PUUVUVV AUUVUVV EUUVUVV := by decide +kernel

theorem comp_UUVUUW : CompOK KUUVUUW CUUVUUW := by decide +kernel

theorem kindOK_UUVUUW : KindOK CUUVUUW PUUVUUW AUUVUUW EUUVUUW := by decide +kernel

theorem comp_UUVUUV : CompOK KUUVUUV CUUVUUV := by decide +kernel

theorem kindOK_UUVUUV : KindOK CUUVUUV PUUVUUV AUUVUUV EUUVUUV := by decide +kernel

end OMA.S_oeis_a369713


namespace OMA.S_oeis_a369713

set_option Elab.async false

/-! ### Completeness of the finite lists -/

section complete
variable {n : ℕ}

theorem mem_msets {P : MM n} : ∀ (m : ℕ) (H : MM n), H.card ≤ m → (∀ D ∈ H, D ∈ P) →
    H ∈ msets P m
  | 0, H, h, _ => by
    rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp h)]; simp [msets]
  | m + 1, H, h, hP => by
    unfold msets
    rcases Multiset.empty_or_exists_mem H with rfl | ⟨D, hD⟩
    · simp
    · obtain ⟨H', rfl⟩ := Multiset.exists_cons_of_mem hD
      refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨(D, H'),
        Multiset.mem_product.mpr ⟨hP D (Multiset.mem_cons_self _ _), mem_msets m H' ?_ ?_⟩, rfl⟩))
      · simp only [Multiset.card_cons] at h; omega
      · intro E hE; exact hP E (Multiset.mem_cons_of_mem hE)

theorem mem_sumsOf : ∀ (l : List (Multiset (Fin n))) (H : MM n), (∀ D ∈ H, 2 ≤ D.card) →
    Pack H (l : Multiset (Multiset (Fin n))) → H ∈ sumsOf l
  | [], H, _, hp => by
    obtain ⟨c, hc, hr⟩ := hp
    have : c = 0 := Multiset.rel_zero_right.mp hr
    subst this
    rw [← hc]; simp [sumsOf]
  | B :: l, H, h2, hp => by
    obtain ⟨c, hc, hr⟩ := hp
    rw [← Multiset.cons_coe] at hr
    obtain ⟨G, c', hGB, hr', rfl⟩ := Multiset.rel_cons_right.mp hr
    rw [Multiset.sum_cons] at hc
    have hG2 : ∀ D ∈ G, 2 ≤ D.card := fun D hD => h2 D (by rw [← hc]; exact Multiset.mem_add.mpr (Or.inl hD))
    have hc2 : ∀ D ∈ c'.sum, 2 ≤ D.card := fun D hD => h2 D (by rw [← hc]; exact Multiset.mem_add.mpr (Or.inr hD))
    have hGm : G ∈ msets (subMonos B) (B.card / 2) := by
      apply mem_msets
      · have h1 := two_card_le_card_sum hG2
        have h3 := Multiset.card_le_card hGB
        omega
      · intro D hD
        unfold subMonos
        rw [Multiset.mem_dedup, Multiset.mem_filter, Multiset.mem_powerset]
        exact ⟨(Multiset.le_sum_of_mem hD).trans hGB, hG2 D hD⟩
    have hl := mem_sumsOf l c'.sum hc2 ⟨c', rfl, hr'⟩
    rw [← hc]
    unfold sumsOf
    exact Multiset.mem_map.mpr ⟨(G, c'.sum), Multiset.mem_product.mpr ⟨hGm, hl⟩, rfl⟩

end complete

/-! ### Lifting along a colour map `g : Fin n → α` -/

section lift
variable {α : Type*} [DecidableEq α] {n : ℕ}

def liftM (g : Fin n → α) (N : MM n) : Multiset (Multiset α) := N.map (Multiset.map g)

theorem liftM_card (g : Fin n → α) (N : MM n) : (liftM g N).card = N.card := by
  simp [liftM]

theorem liftM_rk (g : Fin n → α) (N : MM n) :
    (liftM g N).sum.card - (liftM g N).card = rk0 N := by
  unfold liftM rk0; rw [psum_map_map, Multiset.card_map, Multiset.card_map]

theorem liftM_unlift {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i) (N : MM n) :
    (liftM g N).map (Multiset.map h) = N := by
  unfold liftM
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id N]
  refine Multiset.map_congr rfl (fun D _ => ?_)
  simp [Multiset.map_map, Function.comp_def, hhg]

theorem liftM_injective {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i) :
    Function.Injective (liftM g) := fun N N' hN => by
  rw [← liftM_unlift hhg N, ← liftM_unlift hhg N', hN]

theorem pack_liftM_iff {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i) {Z W : MM n} :
    Pack (liftM g Z) (liftM g W) ↔ Pack Z W :=
  pack_map_iff g h hhg

/-- Models packing into a lifted model are lifted models. -/
theorem lift_of_pack {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i)
    {W₀ : MM n} {N : Multiset (Multiset α)} (h2 : ∀ D ∈ N, 2 ≤ D.card)
    (hp : Pack N (liftM g W₀)) : ∃ N₀ : MM n, liftM g N₀ = N ∧ (∀ D ∈ N₀, 2 ≤ D.card) ∧
      Pack N₀ W₀ := by
  have hl : ∀ D ∈ N, (D.map h).map g = D := by
    intro D hD
    obtain ⟨F, hF, hDF⟩ := pack_block_le hp hD
    obtain ⟨F₀, -, rfl⟩ := Multiset.mem_map.mp hF
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id D]
    refine Multiset.map_congr rfl (fun a ha => ?_)
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hDF ha)
    simp [hhg]
  have hN : liftM g (N.map (Multiset.map h)) = N := by
    unfold liftM
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id N]
    exact Multiset.map_congr rfl (fun D hD => hl D hD)
  refine ⟨N.map (Multiset.map h), hN, ?_, ?_⟩
  · intro D hD
    obtain ⟨D', hD', rfl⟩ := Multiset.mem_map.mp hD
    rw [Multiset.card_map]; exact h2 D' hD'
  · rw [← pack_liftM_iff hhg, hN]; exact hp

theorem mem_range_of_liftM {g : Fin n → α} {N : MM n} {D : Multiset α} (hD : D ∈ liftM g N)
    {a : α} (ha : a ∈ D) : ∃ i, g i = a := by
  obtain ⟨D₀, -, rfl⟩ := Multiset.mem_map.mp hD
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
  exact ⟨i, rfl⟩

/-- `TwinOf` between lifted models comes from `TwinOfF`. -/
theorem twinOfF_of_lift {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i) {k : ℕ}
    {P₀ Q₀ : MM n} (hT : TwinOf k (liftM g P₀) (liftM g Q₀)) : TwinOfF k P₀ Q₀ := by
  have hgh : ∀ a, (∃ i, g i = a) → g (h a) = a := by
    rintro a ⟨i, rfl⟩; rw [hhg]
  rw [← liftM_unlift hhg P₀, ← liftM_unlift hhg Q₀]
  rcases hT with ⟨hk, u, hP, hQ⟩ | ⟨hk, u, v, huv, hP, hQ⟩ | ⟨hk, u, hP, hQ⟩
  · exact Or.inl ⟨hk, h u, by rw [hP]; simp, by rw [hQ]; simp⟩
  · have hu : ∃ i, g i = u := mem_range_of_liftM (N := P₀) (D := {u, u, v})
      (by rw [hP]; simp) (by simp)
    have hv : ∃ i, g i = v := mem_range_of_liftM (N := P₀) (D := {u, u, v})
      (by rw [hP]; simp) (by simp)
    refine Or.inr (Or.inl ⟨hk, h u, h v, fun he => huv ?_, by rw [hP]; simp, by rw [hQ]; simp⟩)
    rw [← hgh u hu, ← hgh v hv, he]
  · exact Or.inr (Or.inr ⟨hk, h u, by rw [hP]; simp, by rw [hQ]; simp⟩)

end lift

/-! ### Twin pairs: shapes -/

section twinShape
variable {γ : Type*} [DecidableEq γ]

theorem twin_card_P {k : ℕ} {P Q : Multiset (Multiset γ)} (h : TwinOf k P Q) : P.card = 1 := by
  rcases h with ⟨-, u, rfl, -⟩ | ⟨-, u, v, -, rfl, -⟩ | ⟨-, u, rfl, -⟩ <;> rfl

theorem twin_card_Q {k : ℕ} {P Q : Multiset (Multiset γ)} (h : TwinOf k P Q) : Q.card = 2 := by
  rcases h with ⟨-, u, -, rfl⟩ | ⟨-, u, v, -, -, rfl⟩ | ⟨-, u, -, rfl⟩ <;> rfl

theorem twin_k {k : ℕ} {P Q : Multiset (Multiset γ)} (h : TwinOf k P Q) :
    k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

theorem twin_le {k : ℕ} {P Q : Multiset (Multiset γ)} (h : TwinOf k P Q) :
    ∃ D, P = {D} ∧ ∀ E ∈ Q, E ≤ D ∧ 2 ≤ E.card := by
  rcases h with ⟨-, u, rfl, rfl⟩ | ⟨-, u, v, -, rfl, rfl⟩ | ⟨-, u, rfl, rfl⟩
  · refine ⟨_, rfl, fun E hE => ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      or_self] at hE
    subst hE
    exact ⟨Multiset.le_cons_self _ _, by simp⟩
  · refine ⟨_, rfl, fun E hE => ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
    rcases hE with rfl | rfl
    · exact ⟨uu_le_uuv u v, by simp⟩
    · exact ⟨uv_le_uuv u v, by simp⟩
  · refine ⟨_, rfl, fun E hE => ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hE
    rcases hE with rfl | rfl
    · exact ⟨Multiset.le_cons_self _ _, by simp⟩
    · exact ⟨(Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _), by simp⟩

end twinShape

/-! ### Splitting off a component -/

section split
variable {α : Type*} [DecidableEq α]

theorem pack_split_K {Z KK R : Multiset (Multiset α)}
    (hKR : ∀ A ∈ R, ∀ B ∈ KK, (A ∩ B).card ≤ 1) (hp : Pack Z (KK + R))
    (hZ : ∀ E ∈ Z, ∃ B ∈ KK, 2 ≤ (E ∩ B).card) : Pack Z KK := by
  obtain ⟨c, hc, hr⟩ := hp
  obtain ⟨c1, c2, hr1, hr2, rfl⟩ := Multiset.rel_add_right.mp hr
  have h0 : ∀ G ∈ c2, G = 0 := by
    intro G hG
    by_contra hne
    obtain ⟨E, hE⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨A, hA, hGA⟩ := Multiset.exists_mem_of_rel_of_mem hr2 hG
    have hEZ : E ∈ Z := by
      rw [← hc, Multiset.sum_add]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_le (Multiset.le_sum_of_mem hG) hE))
    obtain ⟨B, hB, h2⟩ := hZ E hEZ
    have hEA : E ≤ A := (Multiset.le_sum_of_mem hE).trans hGA
    have h1 := hKR A hA B hB
    have h3 : (E ∩ B).card ≤ (A ∩ B).card :=
      Multiset.card_le_card (Multiset.le_inter (Multiset.inter_le_left.trans hEA)
        Multiset.inter_le_right)
    omega
  have hs2 : c2.sum = 0 := Multiset.sum_eq_zero h0
  exact ⟨c1, by rw [← hc, Multiset.sum_add, hs2, add_zero], hr1⟩

theorem two_le_inter_of_le {E B : Multiset α} (h : E ≤ B) (h2 : 2 ≤ E.card) :
    2 ≤ (E ∩ B).card :=
  h2.trans (Multiset.card_le_card (Multiset.le_inter le_rfl h))

/-- Both members of a twin pair lie in a split-off component as soon as one of them does. -/
theorem partner_pack {s : Multiset α} {x : MultisetPartition s} {KK R : Multiset (Multiset α)}
    (hx : nonunit x.blocks = KK + R) (hKR : ∀ A ∈ R, ∀ B ∈ KK, (A ∩ B).card ≤ 1)
    {p q : Set.Iic x} {k : ℕ} (hT : TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks))
    (h : Pack (nonunit p.1.blocks) KK ∨ Pack (nonunit q.1.blocks) KK) :
    Pack (nonunit p.1.blocks) KK ∧ Pack (nonunit q.1.blocks) KK := by
  obtain ⟨D, hP, hQ⟩ := twin_le hT
  have hQ2 := twin_card_Q hT
  have hpx : Pack (nonunit p.1.blocks) (KK + R) := by rw [← hx]; exact (le_iff_pack _ _).mp p.2
  have hqx : Pack (nonunit q.1.blocks) (KK + R) := by rw [← hx]; exact (le_iff_pack _ _).mp q.2
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ ∈ nonunit q.1.blocks :=
    Multiset.exists_mem_of_ne_zero (fun h0 => by rw [h0] at hQ2; simp at hQ2)
  obtain ⟨B, hB, hDB2, hall⟩ : ∃ B ∈ KK, (D ∩ B).card ≥ 2 ∧ ∀ E ∈ nonunit q.1.blocks, ∃ B' ∈ KK,
      2 ≤ (E ∩ B').card := by
    rcases h with hp | hq
    · rw [hP] at hp
      obtain ⟨B, hB, hDB⟩ := pack_block_le hp (Multiset.mem_singleton_self D)
      refine ⟨B, hB, ?_, fun E hE => ⟨B, hB, two_le_inter_of_le ((hQ E hE).1.trans hDB) (hQ E hE).2⟩⟩
      exact two_le_inter_of_le hDB ((hQ E₁ hE₁).2.trans (Multiset.card_le_card (hQ E₁ hE₁).1))
    · obtain ⟨B, hB, hEB⟩ := pack_block_le hq hE₁
      refine ⟨B, hB, ?_, fun E hE => ?_⟩
      · exact (hQ E₁ hE₁).2.trans (Multiset.card_le_card (Multiset.le_inter (hQ E₁ hE₁).1 hEB))
      · obtain ⟨B', hB', hEB'⟩ := pack_block_le hq hE
        exact ⟨B', hB', two_le_inter_of_le hEB' (hQ E hE).2⟩
  refine ⟨pack_split_K hKR hpx ?_, pack_split_K hKR hqx hall⟩
  intro E hE
  rw [hP, Multiset.mem_singleton] at hE
  subst hE
  exact ⟨B, hB, hDB2⟩

end split

end OMA.S_oeis_a369713


namespace OMA.S_oeis_a369713

set_option Elab.async false

theorem pack_zero_left {α : Type*} (W : Multiset (Multiset α)) : Pack 0 W :=
  ⟨W.map (fun _ => 0), by simp,
    Multiset.rel_map_left.mpr (Multiset.rel_refl_of_refl_on (fun E _ => by simp))⟩

theorem mem_zip_of_mem {A B : Type*} : ∀ {l : List A} {c : List B} {a : A}, a ∈ l →
    c.length = l.length → ∃ b, (a, b) ∈ l.zip c
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a' :: l, b' :: c, a, ha, hlen => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b', by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_of_mem ha (by simpa using hlen)
      exact ⟨b, by simp [hb]⟩

theorem mem_allPat : ∀ (l : List Bool), l ∈ allPat l.length
  | [] => by simp [allPat]
  | b :: l => by
    simp only [allPat, List.length_cons, List.mem_flatMap]
    exact ⟨l, mem_allPat l, by cases b <;> simp⟩

section local613

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t} {n : ℕ}

/-- `c` records, pair by pair, whether `Φ` crosses there (the simple member has a non-simple
image). -/
def Realized (Φ : Set.Iic x ≃o Set.Iic y) (g : Fin n → α) (pairs : List (MM n × MM n))
    (c : List Bool) : Prop :=
  ∀ pq b, (pq, b) ∈ pairs.zip c → ∀ p : Set.Iic x, nonunit p.1.blocks = liftM g pq.1 →
    (b = true ↔ ¬ IsSimple (Φ p).1)

variable {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i)
  {KL : List (Multiset (Fin n))} {C : Multiset (MM n)} (hcomp : CompOK KL C)
  {R : Multiset (Multiset α)}
  (hx : nonunit x.blocks = liftM g (KL : Multiset (Multiset (Fin n))) + R)
  (hKR : ∀ A ∈ R, ∀ B ∈ liftM g (KL : Multiset (Multiset (Fin n))), (A ∩ B).card ≤ 1)

include hcomp hx in
theorem elem_exists (hC2 : ∀ N ∈ C, ∀ D ∈ N, 2 ≤ D.card) {N₀ : MM n} (hN₀ : N₀ ∈ C) :
    ∃ e : Set.Iic x, nonunit e.1.blocks = liftM g N₀ := by
  have hp' : Pack (liftM g N₀) (liftM g (KL : Multiset (Multiset (Fin n)))) :=
    pack_map_any g (hcomp.2 N₀ hN₀)
  have hpx : Pack (liftM g N₀) (nonunit x.blocks) := by
    rw [hx]; simpa using pack_add hp' (pack_zero_left R)
  have h2 : ∀ D ∈ liftM g N₀, 2 ≤ D.card := by
    intro D hD
    obtain ⟨D₀, hD₀, rfl⟩ := Multiset.mem_map.mp hD
    rw [Multiset.card_map]; exact hC2 N₀ hN₀ D₀ hD₀
  obtain ⟨w, -, hw⟩ := exists_below_of (⟨x, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic x) _ h2 hpx
  exact ⟨w, hw⟩

include hhg hcomp in
theorem lift_mem_C {N : Multiset (Multiset α)} (h2 : ∀ D ∈ N, 2 ≤ D.card)
    (hp : Pack N (liftM g (KL : Multiset (Multiset (Fin n))))) :
    ∃ N₀ ∈ C, liftM g N₀ = N := by
  obtain ⟨N₀, hN, h2', hp'⟩ := lift_of_pack hhg h2 hp
  exact ⟨N₀, hcomp.1 N₀ (mem_sumsOf KL N₀ h2' hp') hp', hN⟩

omit [DecidableEq α] in
theorem pack_K_of_lift {N₀ : MM n} (hN₀ : N₀ ∈ C) (hcomp : CompOK KL C) :
    Pack (liftM g N₀) (liftM g (KL : Multiset (Multiset (Fin n)))) :=
  pack_map_any g (hcomp.2 N₀ hN₀)

include hhg hcomp hx hKR in
/-- The simplicity of `Φ` on `↓K` is predicted by the crossing pattern. -/
theorem simg_spec {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))}
    {ext : List (List Bool)} (hK : KindOK C pairs auts ext)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) {c : List Bool} (hR : Realized Φ g pairs c)
    (hlen : c.length = pairs.length) {N : MM n} (hN : N ∈ C) (e : Set.Iic x)
    (he : nonunit e.1.blocks = liftM g N) :
    IsSimple (Φ e).1 ↔ sImg pairs c N = true := by
  obtain ⟨hK1, hK2, hK3, hK4, -, -⟩ := hK
  have hTF : ∀ {k : ℕ} {P Q : MM n}, TwinOfF k P Q →
      (TwinOfF 0 P Q ∨ TwinOfF 1 P Q ∨ TwinOfF 2 P Q) := by
    intro k P Q hT
    rcases twin_k (twinOfF_iff.mp hT) with rfl | rfl | rfl
    · exact Or.inl hT
    · exact Or.inr (Or.inl hT)
    · exact Or.inr (Or.inr hT)
  -- pairs of `↓x` meeting `↓K` come from the list
  have hpairK : ∀ (p q : Set.Iic x) (k : ℕ), TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks) →
      (Pack (nonunit p.1.blocks) (liftM g (KL : Multiset (Multiset (Fin n)))) ∨
        Pack (nonunit q.1.blocks) (liftM g (KL : Multiset (Multiset (Fin n))))) →
      ∃ P₀ Q₀, (P₀, Q₀) ∈ pairs ∧ liftM g P₀ = nonunit p.1.blocks ∧
        liftM g Q₀ = nonunit q.1.blocks := by
    intro p q k hT hor
    obtain ⟨hpK, hqK⟩ := partner_pack hx hKR hT hor
    obtain ⟨P₀, hP₀C, hP₀⟩ := lift_mem_C hhg hcomp (two_le_of_nonunit p.1) hpK
    obtain ⟨Q₀, hQ₀C, hQ₀⟩ := lift_mem_C hhg hcomp (two_le_of_nonunit q.1) hqK
    have hT0 : TwinOfF k P₀ Q₀ := twinOfF_of_lift hhg (by rw [hP₀, hQ₀]; exact hT)
    exact ⟨P₀, Q₀, hK4 P₀ hP₀C Q₀ hQ₀C (hTF hT0), hP₀, hQ₀⟩
  have heK : Pack (nonunit e.1.blocks) (liftM g (KL : Multiset (Multiset (Fin n)))) := by
    rw [he]; exact pack_K_of_lift hN hcomp
  unfold sImg
  by_cases hP : crossP pairs c N = true
  · rw [if_pos hP]
    obtain ⟨pq, b, hmem, hb, hpq⟩ : ∃ pq b, (pq, b) ∈ pairs.zip c ∧ b = true ∧ pq.1 = N := by
      simp only [crossP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨⟨pq, b⟩, hm, hb, hpq⟩ := hP
      exact ⟨pq, b, hm, hb, hpq⟩
    have := (hR pq b hmem e (by rw [he, hpq])).mp hb
    simp [this]
  · rw [if_neg hP]
    by_cases hQ : crossQ pairs c N = true
    · rw [if_pos hQ]
      obtain ⟨pq, b, hmem, hb, hpq⟩ : ∃ pq b, (pq, b) ∈ pairs.zip c ∧ b = true ∧ pq.2 = N := by
        simp only [crossQ, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hQ
        obtain ⟨⟨pq, b⟩, hm, hb, hpq⟩ := hQ
        exact ⟨pq, b, hm, hb, hpq⟩
      have hpqm : pq ∈ pairs := (List.of_mem_zip hmem).1
      obtain ⟨hp1C, -, hc1, -⟩ := hK2 pq hpqm
      obtain ⟨pi, hpi⟩ := elem_exists hcomp hx hK1 hp1C
      have hns : ¬ IsSimple (Φ pi).1 := (hR pq b hmem pi hpi).mp hb
      have hpis : IsSimple pi.1 := by unfold IsSimple; rw [hpi, liftM_card, hc1]
      have hbad : IsBad Φ pi := fun hh => hns (hh.mp hpis)
      obtain ⟨p, q, k, hpq', h1, h2, -, -⟩ := theoremA hxN hyN Φ pi hbad
      have hpp : pi = p := by
        rcases hpq' with hh | hh
        · exact hh
        · exfalso
          have h2c := twin_card_Q h1
          rw [← hh] at h2c
          unfold IsSimple at hpis
          omega
      subst hpp
      obtain ⟨P₀, Q₀, hmemP, hP₀, hQ₀⟩ := hpairK pi q k h1
        (Or.inl (by rw [hpi]; exact pack_K_of_lift hp1C hcomp))
      have hP₀eq : P₀ = pq.1 := liftM_injective hhg (hP₀.trans hpi)
      have heq := hK3 _ hmemP _ hpqm (Or.inl hP₀eq)
      have hQeq : Q₀ = pq.2 := by rw [← heq]
      have hqe : q = e := iic_eq_of_nonunit (by rw [← hQ₀, hQeq, he, hpq])
      subst hqe
      simp only [iff_true]
      unfold IsSimple
      exact twin_card_P h2
    · rw [if_neg hQ]
      have hes : IsSimple e.1 ↔ N.card = 1 := by unfold IsSimple; rw [he, liftM_card]
      rw [decide_eq_true_iff, ← hes]
      by_contra hne
      have hbad : IsBad Φ e := fun hh => hne hh.symm
      obtain ⟨p, q, k, hpq', h1, h2, -, -⟩ := theoremA hxN hyN Φ e hbad
      obtain ⟨P₀, Q₀, hmemP, hP₀, hQ₀⟩ := hpairK p q k h1 (by
        rcases hpq' with rfl | rfl
        · exact Or.inl heK
        · exact Or.inr heK)
      obtain ⟨b, hb⟩ := mem_zip_of_mem hmemP hlen
      have hΦp : ¬ IsSimple (Φ p).1 := by
        unfold IsSimple; rw [twin_card_Q h2]; omega
      have hbt : b = true := (hR _ b hb p hP₀.symm).mpr hΦp
      subst hbt
      rcases hpq' with rfl | rfl
      · apply hP
        have : P₀ = N := liftM_injective hhg (hP₀.trans he)
        simp only [crossP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨_, hb, rfl, this⟩
      · apply hQ
        have : Q₀ = N := liftM_injective hhg (hQ₀.trans he)
        simp only [crossQ, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨_, hb, rfl, this⟩

include hhg hcomp hx hKR in
/-- A pattern refuted by `P4Ref` does not occur. -/
theorem p4_false {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))}
    {ext : List (List Bool)} (hK : KindOK C pairs auts ext)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) {c : List Bool} (hR : Realized Φ g pairs c)
    (hlen : c.length = pairs.length) (h4 : P4Ref C pairs c) : False := by
  have hK1 := hK.1
  unfold P4Ref at h4
  simp only [not_forall, not_not] at h4
  obtain ⟨w, hw, t1, ht1, t2, ht2, hsw, h12, hr1, hr2, hp1, hp2, hc1, hc2, hs1, hs2⟩ := h4
  obtain ⟨ew, hew⟩ := elem_exists hcomp hx hK1 hw
  obtain ⟨e1, he1⟩ := elem_exists hcomp hx hK1 ht1
  obtain ⟨e2, he2⟩ := elem_exists hcomp hx hK1 ht2
  have hsp := fun {N} (hN : N ∈ C) e he => simg_spec hhg hcomp hx hKR hK hxN hyN Φ hR hlen hN e he
  have hS1 : IsSimple (Φ e1).1 := (hsp ht1 e1 he1).mpr hs1
  have hS2 : IsSimple (Φ e2).1 := (hsp ht2 e2 he2).mpr hs2
  have hSw : ¬ IsSimple (Φ ew).1 := fun hh => by
    have := (hsp hw ew hew).mp hh; rw [hsw] at this; exact Bool.false_ne_true this
  have rkx : ∀ (e : Set.Iic x) (N : MM n), nonunit e.1.blocks = liftM g N → rk e.1 = rk0 N := by
    intro e N hN; rw [rk_of_nonunit e.1 hN, liftM_rk]
  have hcov : ∀ (e : Set.Iic x) (N : MM n), nonunit e.1.blocks = liftM g N → Pack N w →
      rk0 N + 1 = rk0 w → e ⋖ ew := by
    intro e N hN hp hr
    rw [covBy_iic, covBy_iff_rk]
    refine ⟨?_, by rw [rkx e N hN, rkx ew w hew]; exact hr⟩
    rw [le_iff_pack, hN, hew, pack_liftM_iff hhg]; exact hp
  have c1 : (Φ e1).1 ⋖ (Φ ew).1 := covBy_iic.mp ((apply_covBy_apply_iff Φ).mpr (hcov e1 t1 he1 hp1 hc1))
  have c2 : (Φ e2).1 ⋖ (Φ ew).1 := covBy_iic.mp ((apply_covBy_apply_iff Φ).mpr (hcov e2 t2 he2 hp2 hc2))
  obtain ⟨G1, hG1⟩ := Multiset.card_eq_one.mp hS1
  obtain ⟨G2, hG2⟩ := Multiset.card_eq_one.mp hS2
  have hG : G1 ≠ G2 := by
    intro hh
    apply h12
    apply liftM_injective hhg
    rw [← he1, ← he2]
    have : e1 = e2 := Φ.injective (iic_eq_of_nonunit (by rw [hG1, hG2, hh]))
    rw [this]
  have hrw : rk (Φ ew).1 = rk0 w := by rw [rk_iso_iic Φ ew, rkx ew w hew]
  have hmul : IsMulti (Φ ew).1 := by
    unfold IsMulti
    unfold IsSimple at hSw
    have hne : nonunit (Φ ew).1.blocks ≠ 0 := by
      intro h0
      have := rk_of_nonunit (Φ ew).1 h0
      simp at this
      omega
    have := Multiset.card_pos.mpr hne
    omega
  have := rk_two_of_two_simple_covers hmul hG1 hG2 hG c1 c2
  omega

end local613

end OMA.S_oeis_a369713


namespace OMA.S_oeis_a369713

set_option Elab.async false

theorem mem_zip_map {A B : Type*} (f : A → B) : ∀ {l : List A} {a : A} {b : B},
    (a, b) ∈ l.zip (l.map f) → b = f a
  | [], _, _, h => by simp at h
  | a' :: l, a, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact mem_zip_map f h

section step

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t} {n : ℕ}
  {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i)
  {KL : List (Multiset (Fin n))} {C : Multiset (MM n)} (hcomp : CompOK KL C)
  {R : Multiset (Multiset α)}
  (hx : nonunit x.blocks = liftM g (KL : Multiset (Multiset (Fin n))) + R)
  (hKR : ∀ A ∈ R, ∀ B ∈ liftM g (KL : Multiset (Multiset (Fin n))), (A ∩ B).card ≤ 1)

include hhg hcomp hx hKR in
/-- **Lemma 6.13** (for an isomorphism between normal forms, restricted to a small component):
some automorphism `σ` of `↓K` makes `Φ` good on `↓K`. -/
theorem local_good {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))}
    {ext : List (List Bool)} (hK : KindOK C pairs auts ext)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) (hext : ∀ c ∈ ext, Realized Φ g pairs c → False) :
    ∃ σ ∈ auts, ∀ N ∈ C, ∀ e e' : Set.Iic x, nonunit e.1.blocks = liftM g N →
      nonunit e'.1.blocks = liftM g (applySw σ N) → (IsSimple e.1 ↔ IsSimple (Φ e').1) := by
  classical
  let c := pairs.map (fun pq => decide (∃ p : Set.Iic x,
    nonunit p.1.blocks = liftM g pq.1 ∧ ¬ IsSimple (Φ p).1))
  have hlen : c.length = pairs.length := List.length_map _
  have hR : Realized Φ g pairs c := by
    intro pq b hm p hp
    rw [mem_zip_map _ hm, decide_eq_true_iff]
    constructor
    · rintro ⟨p', hp', hns⟩
      rwa [iic_eq_of_nonunit (hp.trans hp'.symm)]
    · intro hns; exact ⟨p, hp, hns⟩
  have hc : c ∈ allPat pairs.length := by rw [← hlen]; exact mem_allPat c
  rcases hK.2.2.2.2.2 c hc with ⟨σ, hσ, hfix⟩ | h4 | hce
  · refine ⟨σ, hσ, fun N hN e e' he he' => ?_⟩
    have hσN : applySw σ N ∈ C := ((hK.2.2.2.2.1 σ hσ).2.1 N hN).1
    rw [simg_spec hhg hcomp hx hKR hK hxN hyN Φ hR hlen hσN e' he', ← hfix N hN,
      decide_eq_true_iff]
    unfold IsSimple; rw [he, liftM_card]
  · exact (p4_false hhg hcomp hx hKR hK hxN hyN Φ hR hlen h4).elim
  · exact (hext c hce hR).elim

include hhg hcomp hx hKR in
/-- One repair step: composing with an automorphism `α` of `↓x` that acts on the small component
`K` and is the identity elsewhere strictly lowers the number of bad elements. -/
theorem step_gen {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))}
    {ext : List (List Bool)} (hK : KindOK C pairs auts ext)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) (hext : ∀ c ∈ ext, Realized Φ g pairs c → False)
    (e0 : Set.Iic x) (he0 : IsBad Φ e0)
    (he0K : Pack (nonunit e0.1.blocks) (liftM g (KL : Multiset (Multiset (Fin n))))) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard := by
  obtain ⟨σ, hσ, hloc⟩ := local_good hhg hcomp hx hKR hK hxN hyN Φ hext
  obtain ⟨hK1, -, -, -, hK5, -⟩ := hK
  obtain ⟨hσ0, hσC, hσP⟩ := hK5 σ hσ
  set KK := liftM g (KL : Multiset (Multiset (Fin n))) with hKKdef
  have hKK2 : ∀ D ∈ KK, 2 ≤ D.card := fun D hD =>
    two_le_of_nonunit x D (by rw [hx]; exact Multiset.mem_add.mpr (Or.inl hD))
  have hle : KK ≤ x.blocks :=
    (by rw [hx]; exact Multiset.le_add_right _ _ : KK ≤ nonunit x.blocks).trans
      (Multiset.filter_le _ _)
  let xK := ofBlocks KK (ne_zero_of_two_le_all hKK2)
  let xR := ofBlocks (x.blocks - KK)
    (fun D hD => x.blocks_ne_zero D (Multiset.mem_of_le tsub_le_self hD))
  have hxy : x.blocks = xK.blocks + xR.blocks := (add_tsub_cancel_of_le hle).symm
  have hRn : nonunit xR.blocks = R := by
    show (x.blocks - KK).filter (fun D => 2 ≤ D.card) = R
    rw [Multiset.filter_sub, Multiset.filter_eq_self.mpr hKK2]
    show nonunit x.blocks - KK = R
    rw [hx, add_tsub_cancel_left]
  have hXY : ∀ A ∈ xK.blocks, ∀ B ∈ xR.blocks, (A ∩ B).card ≤ 1 := by
    intro A hA B hB
    by_cases hB2 : 2 ≤ B.card
    · have hBR : B ∈ R := by rw [← hRn]; exact Multiset.mem_filter.mpr ⟨hB, hB2⟩
      rw [Multiset.inter_comm]; exact hKR B hBR A hA
    · exact (Multiset.card_le_card Multiset.inter_le_right).trans (by omega)
  let S := splitIso x xK xR hxy hXY
  have hSb : ∀ p, nonunit (S p).1.blocks = nonunit p.1.1.blocks + nonunit p.2.1.blocks := by
    intro p
    show ((p.1.1.blocks + p.2.1.blocks).filter (fun D => 2 ≤ D.card)) = _
    rw [Multiset.filter_add]; rfl
  have hnK : nonunit xK.blocks = KK := nonunit_ofBlocks hKK2
  -- the automorphism `β` of `↓K`
  let F : Multiset (Multiset α) → Multiset (Multiset α) :=
    fun N => liftM g (applySw σ (N.map (Multiset.map h)))
  have hFl : ∀ N₀, F (liftM g N₀) = liftM g (applySw σ N₀) := by
    intro N₀; simp only [F, liftM_unlift hhg]
  have hlift : ∀ N, NM xK N → ∃ N₀ ∈ C, liftM g N₀ = N := by
    rintro N ⟨h2, hp⟩
    rw [hnK] at hp
    exact lift_mem_C hhg hcomp h2 hp
  have hNM : ∀ N₀ ∈ C, NM xK (liftM g N₀) := by
    intro N₀ hN₀
    refine ⟨fun D hD => ?_, by rw [hnK]; exact pack_K_of_lift hN₀ hcomp⟩
    obtain ⟨D₀, hD₀, rfl⟩ := Multiset.mem_map.mp hD
    rw [Multiset.card_map]; exact hK1 N₀ hN₀ D₀ hD₀
  have hF : ∀ N, NM xK N → NM xK (F N) := by
    intro N hN
    obtain ⟨N₀, hN₀, rfl⟩ := hlift N hN
    rw [hFl]; exact hNM _ (hσC N₀ hN₀).1
  have hFF : ∀ N, NM xK N → F (F N) = N := by
    intro N hN
    obtain ⟨N₀, hN₀, rfl⟩ := hlift N hN
    simp only [F, liftM_unlift hhg, (hσC N₀ hN₀).2]
  have hFm : ∀ N N', NM xK N → NM xK N' → Pack N N' → Pack (F N) (F N') := by
    intro N N' hN hN' hp
    obtain ⟨N₀, hN₀, rfl⟩ := hlift N hN
    obtain ⟨N₀', hN₀', rfl⟩ := hlift N' hN'
    rw [hFl, hFl, pack_liftM_iff hhg]
    exact hσP N₀ hN₀ N₀' hN₀' ((pack_liftM_iff hhg).mp hp)
  obtain ⟨β', hβ'⟩ := iic_iso_of_nm xK xK F F hF hF hFF hFF hFm hFm
  let A := S.symm.trans ((prodIsoLeft β').trans S)
  refine ⟨A, ?_⟩
  have hAe : ∀ e, A e = S (β' (S.symm e).1, (S.symm e).2) := fun e => rfl
  have hAsymm : ∀ e, (S.symm (A e)).2 = (S.symm e).2 := by
    intro e; rw [hAe, OrderIso.symm_apply_apply]
  have hcardβ : ∀ a : Set.Iic xK,
      ((nonunit (β' a).1.blocks).card = 0 ↔ (nonunit a.1.blocks).card = 0) := by
    intro a
    obtain ⟨N₀, hN₀, hN⟩ := hlift _ (nm_nonunit a)
    rw [hβ', ← hN, hFl, liftM_card, liftM_card, Multiset.card_eq_zero, Multiset.card_eq_zero]
    constructor
    · intro h0
      rw [← (hσC N₀ hN₀).2, h0, hσ0]
    · intro h0; rw [h0, hσ0]
  -- outside `↓K` the simplicity is unchanged by `A`
  have hout : ∀ e, nonunit (S.symm e).2.1.blocks ≠ 0 → (IsSimple e.1 ↔ IsSimple (A e).1) := by
    intro e hb
    have he : e = S ((S.symm e).1, (S.symm e).2) := (S.apply_symm_apply e).symm
    have hb' := Multiset.card_pos.mpr hb
    have hc := hcardβ (S.symm e).1
    have e1 : (nonunit e.1.blocks).card = (nonunit (S.symm e).1.1.blocks).card +
        (nonunit (S.symm e).2.1.blocks).card := by
      conv_lhs => rw [he]
      rw [hSb, Multiset.card_add]
    have e2 : (nonunit (A e).1.blocks).card = (nonunit (β' (S.symm e).1).1.blocks).card +
        (nonunit (S.symm e).2.1.blocks).card := by
      rw [hAe, hSb, Multiset.card_add]
    unfold IsSimple
    rw [e1, e2]
    omega
  -- inside `↓K` the composite is good
  have hin : ∀ e, nonunit (S.symm e).2.1.blocks = 0 → (IsSimple e.1 ↔ IsSimple (Φ (A e)).1) := by
    intro e hb
    have he : e = S ((S.symm e).1, (S.symm e).2) := (S.apply_symm_apply e).symm
    obtain ⟨N₀, hN₀, hN⟩ := hlift _ (nm_nonunit (S.symm e).1)
    refine hloc N₀ hN₀ e (A e) ?_ ?_
    · rw [he, hSb, hb, add_zero]; exact hN.symm
    · rw [hAe, hSb, hb, add_zero, hβ', ← hN, hFl]
  -- the bad element `e0` lies in `↓K`
  have he0in : nonunit (S.symm e0).2.1.blocks = 0 := by
    have he : e0 = S ((S.symm e0).1, (S.symm e0).2) := (S.apply_symm_apply e0).symm
    apply Multiset.eq_zero_of_forall_notMem
    intro D hD
    have hDe : D ∈ nonunit e0.1.blocks := by
      rw [he, hSb]; exact Multiset.mem_add.mpr (Or.inr hD)
    obtain ⟨B, hB, hDB⟩ := pack_block_le he0K hDe
    have hpR : Pack (nonunit (S.symm e0).2.1.blocks) R := by
      rw [← hRn]; exact (le_iff_pack _ _).mp (S.symm e0).2.2
    obtain ⟨A', hA', hDA⟩ := pack_block_le hpR hD
    have h1 := hKR A' hA' B hB
    have h2 := two_le_of_nonunit _ D hD
    have h3 : D.card ≤ (A' ∩ B).card := Multiset.card_le_card (Multiset.le_inter hDA hDB)
    omega
  -- counting
  have hsub : A '' {e | IsBad (A.trans Φ) e} ⊆ {e | IsBad Φ e} \ {e0} := by
    rintro _ ⟨e, he, rfl⟩
    replace he : IsBad (A.trans Φ) e := he
    have hb : nonunit (S.symm e).2.1.blocks ≠ 0 := by
      intro hb
      exact he (hin e hb)
    refine ⟨?_, ?_⟩
    · show ¬ (IsSimple (A e).1 ↔ IsSimple (Φ (A e)).1)
      rw [← hout e hb]; exact he
    · intro h0
      rw [Set.mem_singleton_iff] at h0
      apply hb
      rw [← hAsymm e, h0]; exact he0in
  calc {e | IsBad (A.trans Φ) e}.ncard
      = (A '' {e | IsBad (A.trans Φ) e}).ncard := (Set.ncard_image_of_injective _ A.injective).symm
    _ ≤ ({e | IsBad Φ e} \ {e0}).ncard := Set.ncard_le_ncard hsub
    _ < {e | IsBad Φ e}.ncard := Set.ncard_sdiff_singleton_lt_of_mem he0

end step

end OMA.S_oeis_a369713


namespace OMA.S_oeis_a369713

set_option Elab.async false

section kinds

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t}

/-- Colour maps for one and three colours (`g2`, `h2` serve two colours). -/
def g1 (u : α) : Fin 1 → α := fun _ => u

def h1 : α → Fin 1 := fun _ => 0

theorem h1_g1 (u : α) (i : Fin 1) : (h1 : α → Fin 1) (g1 u i) = i := Subsingleton.elim _ _

def g3 (u v w : α) : Fin 3 → α := fun i => if i = 0 then u else if i = 1 then v else w

def h3 (u v : α) : α → Fin 3 := fun a => if a = u then 0 else if a = v then 1 else 2

theorem h3_g3 {u v w : α} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (i : Fin 3) :
    h3 u v (g3 u v w i) = i := by
  fin_cases i <;> simp [g3, h3, huv, huw, hvw, Ne.symm huv, Ne.symm huw, Ne.symm hvw]

/-- The repair step, given the finite data of the kind of `K`. -/
theorem step_of_data {n : ℕ} {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i)
    {KL : List (Multiset (Fin n))} {C : Multiset (MM n)} (hcomp : CompOK KL C)
    {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))} {ext : List (List Bool)}
    (hK : KindOK C pairs auts ext) {K : Multiset (Multiset α)}
    (hKeq : liftM g (KL : Multiset (Multiset (Fin n))) = K)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) (hSK : SplitOff (nonunit x.blocks) K)
    (hext : ∀ c ∈ ext, Realized Φ g pairs c → False)
    (e0 : Set.Iic x) (he0 : IsBad Φ e0) (he0K : Pack (nonunit e0.1.blocks) K) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard := by
  subst hKeq
  obtain ⟨R, hx, hKR⟩ := hSK
  exact step_gen hhg hcomp hx hKR hK hxN hyN Φ hext e0 he0 he0K

theorem multi_of_not_simple (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x)
    (hns : ¬ IsSimple (Φ e).1) (hrk : 1 ≤ rk e.1) : IsMulti (Φ e).1 := by
  unfold IsMulti
  unfold IsSimple at hns
  have hne : nonunit (Φ e).1.blocks ≠ 0 := by
    intro h0
    have h1 := rk_of_nonunit (Φ e).1 h0
    rw [rk_iso_iic Φ e] at h1
    simp at h1
    omega
  have := Multiset.card_pos.mpr hne
  omega

/-- The component `⟨u⁴, u²⟩` and a component of Proposition 6.6 cannot both split off. -/
theorem u4u2_conflict {Z : Multiset (Multiset α)} {u : α} {R : Multiset (Multiset α)}
    (hZ : Z = {{u, u, u, u}, {u, u}} + R) {K' : Multiset (Multiset α)}
    (hK' : K' = {{u, u, u, u, u}} ∨ K' = {{u, u, u}, {u, u}} ∨ K' = {{u, u, u}, {u, u, u}})
    (hS : SplitOff Z K') : False := by
  obtain ⟨R', hZ', hKR'⟩ := hS
  have hm : ({u, u, u, u} : Multiset α) ∈ K' + R' := by rw [← hZ', hZ]; simp
  obtain ⟨B, hB, hle⟩ : ∃ B ∈ K', ({u, u, u} : Multiset α) ≤ B := by
    rcases hK' with rfl | rfl | rfl
    · exact ⟨_, Multiset.mem_singleton_self _,
        (Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)⟩
    · exact ⟨{u, u, u}, by simp, le_rfl⟩
    · exact ⟨{u, u, u}, by simp, le_rfl⟩
  rcases Multiset.mem_add.mp hm with h | h
  · rcases hK' with rfl | rfl | rfl
    · have := congrArg Multiset.card (Multiset.mem_singleton.mp h); simp at this
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
      rcases h with h | h <;> · have := congrArg Multiset.card h; simp at this
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        or_self] at h
      have := congrArg Multiset.card h; simp at this
  · have h1 := hKR' _ h B hB
    have h3 : ({u, u, u} : Multiset α) ≤ {u, u, u, u} ∩ B :=
      Multiset.le_inter (Multiset.le_cons_self _ _) hle
    have h4 := Multiset.card_le_card h3
    have h5 : ({u, u, u} : Multiset α).card = 3 := rfl
    omega

/-- For `⟨u⁴, u²⟩`, a crossing at `(⟨u³⟩, ⟨u², u²⟩)` contradicts Proposition 6.6. -/
theorem ext_U4U2 (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) {u : α} {R : Multiset (Multiset α)}
    (hx : nonunit x.blocks = {{u, u, u, u}, {u, u}} + R) :
    ∀ c ∈ EU4U2, Realized Φ (g1 u) PU4U2 c → False := by
  intro c hc hR
  have hm : ((({{0, 0, 0}} : MM 1), ({{0, 0}, {0, 0}} : MM 1)), true) ∈ PU4U2.zip c := by
    simp only [EU4U2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have hp2 : ∀ D ∈ ({{u, u, u}} : Multiset (Multiset α)), 2 ≤ D.card := by simp
  have hpx : Pack ({{u, u, u}} : Multiset (Multiset α)) (nonunit x.blocks) := by
    rw [hx]
    exact pack_single_of_le (E := {u, u, u, u}) (by simp) (Multiset.le_cons_self _ _)
  obtain ⟨p, -, hp⟩ := exists_below_of (⟨x, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic x) _ hp2 hpx
  have hns : ¬ IsSimple (Φ p).1 :=
    (hR _ true hm p (by rw [hp]; simp [liftM, g1])).mp rfl
  have hrk : 1 ≤ rk p.1 := by rw [rk_of_nonunit p.1 hp]; simp
  obtain ⟨q, k, h1, h2⟩ := theoremA_simple hxN hyN Φ p hp (multi_of_not_simple Φ p hns hrk)
  rw [hp] at h1
  have hq : nonunit q.1.blocks = {{u, u}, {u, u}} ∧ k = 0 := by
    rcases h1 with ⟨hk, u', hP, hQ⟩ | ⟨hk, u', v', huv', hP, hQ⟩ | ⟨hk, u', hP, hQ⟩
    · have hD : ({u, u, u} : Multiset α) = {u', u', u'} := Multiset.singleton_inj.mp hP
      have : u' = u := by
        have h' : u' ∈ ({u, u, u} : Multiset α) := by rw [hD]; simp
        simpa using h'
      subst this
      exact ⟨hQ, hk⟩
    · exfalso
      have hD : ({u, u, u} : Multiset α) = {u', u', v'} := Multiset.singleton_inj.mp hP
      have h1' : u' ∈ ({u, u, u} : Multiset α) := by rw [hD]; simp
      have h2' : v' ∈ ({u, u, u} : Multiset α) := by rw [hD]; simp
      simp at h1' h2'
      exact huv' (h1'.trans h2'.symm)
    · exfalso
      have := congrArg Multiset.card (Multiset.singleton_inj.mp hP)
      simp at this
  obtain ⟨hq, rfl⟩ := hq
  obtain ⟨K', hK', hS⟩ := prop66 hxN hyN Φ p q hp hq h2
  exact u4u2_conflict hx hK' hS

/-- **One repair step** for any of the nine kinds. -/
theorem step_kind (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) {K : Multiset (Multiset α)} (hNK : NineKind K)
    (hSK : SplitOff (nonunit x.blocks) K) (e0 : Set.Iic x) (he0 : IsBad Φ e0)
    (he0K : Pack (nonunit e0.1.blocks) K) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard := by
  rcases hNK with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩ |
    ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨u, v, w, huv, huw, hvw, rfl⟩ | ⟨u, v, huv, rfl⟩
  · exact step_of_data (h1_g1 u) comp_U5 kindOK_U5 (by simp [liftM, KU5, g1] <;> rfl) hxN hyN Φ hSK
      (by simp [EU5]) e0 he0 he0K
  · exact step_of_data (h1_g1 u) comp_U3U2 kindOK_U3U2 (by simp [liftM, KU3U2, g1] <;> rfl) hxN hyN Φ
      hSK (by simp [EU3U2]) e0 he0 he0K
  · exact step_of_data (h1_g1 u) comp_U3U3 kindOK_U3U3 (by simp [liftM, KU3U3, g1] <;> rfl) hxN hyN Φ
      hSK (by simp [EU3U3]) e0 he0 he0K
  · have ⟨R, hx, _⟩ := hSK
    exact step_of_data (h1_g1 u) comp_U4U2 kindOK_U4U2 (by simp [liftM, KU4U2, g1] <;> rfl) hxN hyN Φ
      hSK (ext_U4U2 hxN hyN Φ hx) e0 he0 he0K
  · exact step_of_data (h2_g2 huv) comp_UUVU kindOK_UUVU (by simp [liftM, KUUVU, g2] <;> rfl) hxN hyN Φ
      hSK (by simp [EUUVU]) e0 he0 he0K
  · exact step_of_data (h2_g2 huv) comp_UUVUV kindOK_UUVUV (by simp [liftM, KUUVUV, g2] <;> rfl) hxN hyN
      Φ hSK (by simp [EUUVUV]) e0 he0 he0K
  · exact step_of_data (h2_g2 huv) comp_UUVUVV kindOK_UUVUVV (by simp [liftM, KUUVUVV, g2] <;> rfl) hxN
      hyN Φ hSK (by simp [EUUVUVV]) e0 he0 he0K
  · exact step_of_data (h3_g3 huv huw hvw) comp_UUVUUW kindOK_UUVUUW
      (by simp [liftM, KUUVUUW, g3] <;> rfl) hxN hyN Φ hSK (by simp [EUUVUUW]) e0 he0 he0K
  · exact step_of_data (h2_g2 huv) comp_UUVUUV kindOK_UUVUUV (by simp [liftM, KUUVUUV, g2] <;> rfl) hxN
      hyN Φ hSK (by simp [EUUVUUV]) e0 he0 he0K

end kinds

end OMA.S_oeis_a369713
