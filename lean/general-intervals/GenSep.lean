import GenGlue

/-!
# Theorem 5.2 (separated groups)

Part 1: packing lemmas, the encoding of submultisets of `u^k v^ε` by pairs of numbers, and a
decision procedure `packsE` for packing of encoded families.
-/

namespace OMA.S_oeis_a369713.Gen

section sep

variable {α : Type*} [AddCancelCommMonoid α] [DecidableEq α]

/-! ### Packing -/

theorem packs_zero (E : Multiset (Multiset α)) : Packs 0 E :=
  ⟨E.map fun T => (0, T), by simp [Multiset.map_map], by simp [Multiset.map_map], by simp⟩

theorem packs_add {a b c d : Multiset (Multiset α)} (h1 : Packs a b) (h2 : Packs c d) :
    Packs (a + c) (b + d) := by
  obtain ⟨Q₁, h11, h12, h13⟩ := h1
  obtain ⟨Q₂, h21, h22, h23⟩ := h2
  refine ⟨Q₁ + Q₂, by simp [h11, h21], by simp [h12, h22], fun p hp => ?_⟩
  rcases Multiset.mem_add.mp hp with hp | hp
  · exact h13 p hp
  · exact h23 p hp

theorem packs_split {z A B : Multiset (Multiset α)} (h : Packs z (A + B)) :
    ∃ z₁ z₂, z = z₁ + z₂ ∧ Packs z₁ A ∧ Packs z₂ B := by
  obtain ⟨Q, hz, hE, hQ⟩ := h
  obtain ⟨Q₁, Q₂, rfl, h1, h2⟩ := map_eq_add_lift hE
  refine ⟨(Q₁.map Prod.fst).sum, (Q₂.map Prod.fst).sum, by rw [← hz]; simp,
    ⟨Q₁, rfl, h1, fun p hp => hQ p (Multiset.mem_add.mpr (Or.inl hp))⟩,
    ⟨Q₂, rfl, h2, fun p hp => hQ p (Multiset.mem_add.mpr (Or.inr hp))⟩⟩

theorem packs_single_iff {z : Multiset (Multiset α)} {T : Multiset α} :
    Packs z {T} ↔ z.sum ≤ T := by
  constructor
  · intro h; simpa using packs_sum_le h
  · intro h; exact ⟨{(z, T)}, by simp, by simp, by simpa using h⟩

theorem packs_mem {z E : Multiset (Multiset α)} (h : Packs z E) {g : Multiset α} (hg : g ∈ z) :
    ∃ T ∈ E, g ≤ T := by
  obtain ⟨Q, hz, hE, hQ⟩ := h
  rw [← hz] at hg
  obtain ⟨D, hD, hgD⟩ := mem_msum.mp hg
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hD
  exact ⟨p.2, by rw [← hE]; exact Multiset.mem_map_of_mem _ hp,
    (Multiset.le_sum_of_mem hgD).trans (hQ p hp)⟩

theorem packs_cons_iff {g : Multiset α} {z E : Multiset (Multiset α)} :
    Packs (g ::ₘ z) E ↔ ∃ T ∈ E, g ≤ T ∧ Packs z ((T - g) ::ₘ E.erase T) := by
  constructor
  · rintro ⟨Q, hz, hE, hQ⟩
    have hg : g ∈ (Q.map Prod.fst).sum := by rw [hz]; exact Multiset.mem_cons_self _ _
    obtain ⟨D, hD, hgD⟩ := mem_msum.mp hg
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hD
    have hQp := Multiset.cons_erase hp
    have hT : p.2 ∈ E := by rw [← hE]; exact Multiset.mem_map_of_mem _ hp
    have hp1 := Multiset.cons_erase hgD
    have hsum : p.1.sum = g + (p.1.erase g).sum := by
      conv_lhs => rw [← hp1]
      rw [Multiset.sum_cons]
    refine ⟨p.2, hT, (Multiset.le_sum_of_mem hgD).trans (hQ p hp),
      ⟨(p.1.erase g, p.2 - g) ::ₘ Q.erase p, ?_, ?_, ?_⟩⟩
    · have e : (Q.map Prod.fst).sum = p.1 + ((Q.erase p).map Prod.fst).sum := by
        conv_lhs => rw [← hQp]
        simp
      rw [hz] at e
      rw [Multiset.map_cons, Multiset.sum_cons]
      have := congrArg (fun s => s.erase g) e
      simp only [Multiset.erase_cons_head] at this
      rw [this, Multiset.erase_add_left_pos _ hgD]
    · have e : E = p.2 ::ₘ (Q.erase p).map Prod.snd := by
        rw [← hE]; conv_lhs => rw [← hQp]
        simp
      rw [Multiset.map_cons]
      congr 1
      rw [e, Multiset.erase_cons_head]
    · intro q hq
      rcases Multiset.mem_cons.mp hq with rfl | hq
      · have := hQ p hp
        rw [hsum] at this
        exact le_tsub_of_add_le_left this
      · exact hQ q (Multiset.mem_of_mem_erase hq)
  · rintro ⟨T, hT, hgT, Q, hz, hE, hQ⟩
    have hm : T - g ∈ Q.map Prod.snd := by rw [hE]; exact Multiset.mem_cons_self _ _
    obtain ⟨p, hp, hp2⟩ := Multiset.mem_map.mp hm
    have hQp := Multiset.cons_erase hp
    have hrest : (Q.erase p).map Prod.snd = E.erase T := by
      have : Q.map Prod.snd = p.2 ::ₘ (Q.erase p).map Prod.snd := by
        conv_lhs => rw [← hQp]
        simp
      rw [hE, hp2] at this
      exact ((Multiset.cons_inj_right _).mp this).symm
    refine ⟨(g ::ₘ p.1, T) ::ₘ Q.erase p, ?_, ?_, ?_⟩
    · have e : (Q.map Prod.fst).sum = p.1 + ((Q.erase p).map Prod.fst).sum := by
        conv_lhs => rw [← hQp]
        simp
      rw [Multiset.map_cons, Multiset.sum_cons, ← hz, e]
      simp
    · rw [Multiset.map_cons, hrest]; exact Multiset.cons_erase hT
    · intro q hq
      rcases Multiset.mem_cons.mp hq with rfl | hq
      · have := hQ p hp
        rw [hp2] at this
        simp only [Multiset.sum_cons]
        calc g + p.1.sum ≤ g + (T - g) := (add_le_add_iff_left g).mpr this
          _ = T := add_tsub_cancel_of_le hgT
      · exact hQ q (Multiset.mem_of_mem_erase hq)

theorem packs_erase {z E : Multiset (Multiset α)} (h : Packs z E) {g : Multiset α} (hg : g ∈ z) :
    Packs (z.erase g) E := by
  obtain ⟨Q, hz, hE, hQ⟩ := h
  rw [← hz] at hg
  obtain ⟨D, hD, hgD⟩ := mem_msum.mp hg
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hD
  have hQp := Multiset.cons_erase hp
  refine ⟨(p.1.erase g, p.2) ::ₘ Q.erase p, ?_, ?_, ?_⟩
  · have e : (Q.map Prod.fst).sum = p.1 + ((Q.erase p).map Prod.fst).sum := by
      conv_lhs => rw [← hQp]
      simp
    rw [← hz, e, Multiset.erase_add_left_pos _ hgD]; simp
  · rw [← hE]; conv_rhs => rw [← hQp]
    simp
  · intro q hq
    rcases Multiset.mem_cons.mp hq with rfl | hq
    · exact (msum_le_of_le (Multiset.erase_le _ _)).trans (hQ p hp)
    · exact hQ q (Multiset.mem_of_mem_erase hq)

theorem packs_le {z z' E : Multiset (Multiset α)} (h : Packs z E) (hle : z' ≤ z) : Packs z' E := by
  obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  clear hle
  induction r using Multiset.induction_on with
  | empty => simpa using h
  | cons a r ih =>
    apply ih
    have := packs_erase h (g := a) (by simp)
    rwa [Multiset.add_cons, Multiset.erase_cons_head] at this

/-! ### Encoding by pairs of numbers -/

variable (u v : α)

/-- `pi (a, b) = u^a v^b`. -/
def pi (x : ℕ × ℕ) : Multiset α := Multiset.replicate x.1 u + Multiset.replicate x.2 v

/-- `enc g = (count u g, count v g)`. -/
def enc (g : Multiset α) : ℕ × ℕ := (g.count u, g.count v)

variable {u v}

theorem count_pi (huv : u ≠ v) (x : ℕ × ℕ) (w : α) :
    (pi u v x).count w = if w = u then x.1 else if w = v then x.2 else 0 := by
  unfold pi
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp_all [eq_comm]

theorem pi_le_iff (huv : u ≠ v) {x y : ℕ × ℕ} : pi u v x ≤ pi u v y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2 := by
  rw [Multiset.le_iff_count]
  constructor
  · intro h
    have h1 := h u
    have h2 := h v
    simp only [count_pi huv, if_true, Ne.symm huv, if_false] at h1 h2
    exact ⟨h1, h2⟩
  · intro h w
    rw [count_pi huv, count_pi huv]
    split_ifs <;> omega

theorem pi_ext (huv : u ≠ v) {g h : Multiset α} (h1 : g.count u = h.count u)
    (h2 : g.count v = h.count v) (h3 : ∀ w, w ≠ u → w ≠ v → g.count w = h.count w) : g = h := by
  ext w
  by_cases a : w = u
  · subst a; exact h1
  · by_cases b : w = v
    · subst b; exact h2
    · exact h3 w a b

theorem pi_inj (huv : u ≠ v) : Function.Injective (pi u v) := by
  intro x y h
  have h1 := congrArg (Multiset.count u) h
  have h2 := congrArg (Multiset.count v) h
  simp only [count_pi huv, if_true, Ne.symm huv, if_false] at h1 h2
  exact Prod.ext h1 h2

theorem pi_sub (huv : u ≠ v) {x y : ℕ × ℕ} :
    pi u v y - pi u v x = pi u v (y.1 - x.1, y.2 - x.2) := by
  ext w
  rw [Multiset.count_sub, count_pi huv, count_pi huv, count_pi huv]
  split_ifs <;> simp

theorem pi_add (huv : u ≠ v) (x y : ℕ × ℕ) :
    pi u v x + pi u v y = pi u v (x.1 + y.1, x.2 + y.2) := by
  ext w
  rw [Multiset.count_add, count_pi huv, count_pi huv, count_pi huv]
  split_ifs <;> simp

theorem enc_pi (huv : u ≠ v) (x : ℕ × ℕ) : enc u v (pi u v x) = x := by
  unfold enc
  rw [count_pi huv, count_pi huv]
  simp [Ne.symm huv]

theorem pi_enc (huv : u ≠ v) {g : Multiset α} {y : ℕ × ℕ} (h : g ≤ pi u v y) :
    pi u v (enc u v g) = g := by
  apply pi_ext huv
  · rw [count_pi huv]; simp [enc]
  · rw [count_pi huv]; simp [enc, Ne.symm huv]
  · intro w h1 h2
    rw [count_pi huv]; simp only [h1, h2, if_false]
    have := Multiset.count_le_of_le w h
    rw [count_pi huv] at this; simp only [h1, h2, if_false] at this
    omega

theorem sum_pi (x : ℕ × ℕ) : (pi u v x).sum = x.1 • u + x.2 • v := by
  simp [pi, Multiset.sum_replicate]

theorem card_pi (x : ℕ × ℕ) : (pi u v x).card = x.1 + x.2 := by
  simp [pi]

/-! ### Deciding packing of encoded families -/

/-- Packing of encoded families: put the first member into some member of `E`. -/
def packsE : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | g :: F, E => E.any fun e =>
      (decide (g.1 ≤ e.1) && decide (g.2 ≤ e.2)) && packsE F ((e.1 - g.1, e.2 - g.2) :: @List.erase _ instBEqOfDecidableEq E e)

theorem bridge_eq (huv : u ≠ v) (g e : ℕ × ℕ) (E : List (ℕ × ℕ)) :
    (((e.1 - g.1, e.2 - g.2) :: @List.erase _ instBEqOfDecidableEq E e : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) =
      (pi u v e - pi u v g) ::ₘ ((E : Multiset (ℕ × ℕ)).map (pi u v)).erase (pi u v e) := by
  rw [← Multiset.cons_coe, Multiset.map_cons, ← Multiset.coe_erase,
    Multiset.map_erase _ (pi_inj huv), pi_sub huv]

theorem packs_bridge (huv : u ≠ v) (F E : List (ℕ × ℕ)) :
    Packs ((F : Multiset (ℕ × ℕ)).map (pi u v)) ((E : Multiset (ℕ × ℕ)).map (pi u v)) ↔
      packsE F E = true := by
  induction F generalizing E with
  | nil => simp only [packsE, Multiset.coe_nil, Multiset.map_zero, iff_true]; exact packs_zero _
  | cons g F ih =>
    rw [← Multiset.cons_coe, Multiset.map_cons, packs_cons_iff]
    simp only [packsE, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨T, hT, hgT, hp⟩
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hT
      rw [pi_le_iff huv] at hgT
      refine ⟨e, he, hgT, ?_⟩
      rw [← ih, bridge_eq huv]
      exact hp
    · rintro ⟨e, he, hgT, hp⟩
      refine ⟨pi u v e, Multiset.mem_map_of_mem _ he, (pi_le_iff huv).mpr hgT, ?_⟩
      rw [← ih, bridge_eq huv] at hp
      exact hp

/-! ### The finite check (step 4)

`phiE` swaps `u^a v^b` with `{u², u^{a-1} v^b}` for `a ≥ 3`, on encoded families. The checks
below are evaluated by the kernel (`decide +kernel`). -/

/-- The swapped pairs of encoded families. -/
def swapPairs : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([(3,0)], [(2,0),(2,0)]), ([(4,0)], [(2,0),(3,0)]), ([(3,1)], [(2,0),(2,1)]),
   ([(4,1)], [(2,0),(3,1)])]

def swapL : List (List (ℕ × ℕ) × List (ℕ × ℕ)) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], F => F
  | (a, b) :: P, F =>
    if (F : Multiset (ℕ × ℕ)) = a then b else if (F : Multiset (ℕ × ℕ)) = b then a else swapL P F

def phiE (F : List (ℕ × ℕ)) : List (ℕ × ℕ) := swapL swapPairs F

def candS : List (ℕ × ℕ) := [(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]

/-- All encoded families with at most two members from `candS`. -/
def cand : List (List (ℕ × ℕ)) :=
  [[]] ++ candS.map (fun x => [x]) ++ candS.flatMap (fun x => candS.map fun y => [x, y])

def typeOK (k ε : ℕ) (F : List (ℕ × ℕ)) : Bool := F.all fun x => 2 ≤ x.1 && x.1 ≤ k && x.2 ≤ ε

def withUV (F : List (ℕ × ℕ)) (a : ℕ) : List (ℕ × ℕ) := F ++ List.replicate a (1,1)

def checkA (k ε : ℕ) (H H₂ : List (ℕ × ℕ)) : Bool :=
  cand.all fun F => !typeOK k ε F || (List.range 2).all fun a =>
    !packsE (withUV F a) H || (packsE (withUV (phiE F) a) H₂ && typeOK k ε (phiE F))

def checkB (k ε : ℕ) (H : List (ℕ × ℕ)) : Bool :=
  cand.all fun F => cand.all fun E => !typeOK k ε F || !typeOK k ε E || !packsE E H ||
    (List.range 2).all fun a => !packsE (withUV F a) E || packsE (withUV (phiE F) a) (phiE E)

def checkI (k ε : ℕ) (H : List (ℕ × ℕ)) : Bool :=
  cand.all fun F => !typeOK k ε F || !packsE F H ||
    decide (((phiE (phiE F)) : Multiset (ℕ × ℕ)) = F)

theorem useA {k ε : ℕ} {H H₂ : List (ℕ × ℕ)} (h : checkA k ε H H₂ = true) {F : List (ℕ × ℕ)}
    (hF : F ∈ cand) (ht : typeOK k ε F = true) {a : ℕ} (ha : a < 2)
    (hp : packsE (withUV F a) H = true) :
    packsE (withUV (phiE F) a) H₂ = true ∧ typeOK k ε (phiE F) = true := by
  have h1 := List.all_eq_true.mp h F hF
  rw [ht] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 a ha
  rw [hp] at h2
  simpa using h2

theorem useB {k ε : ℕ} {H : List (ℕ × ℕ)} (h : checkB k ε H = true) {F E : List (ℕ × ℕ)}
    (hF : F ∈ cand) (hE : E ∈ cand) (htF : typeOK k ε F = true) (htE : typeOK k ε E = true)
    (hEH : packsE E H = true) {a : ℕ} (ha : a < 2) (hp : packsE (withUV F a) E = true) :
    packsE (withUV (phiE F) a) (phiE E) = true := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h F hF) E hE
  rw [htF, htE, hEH] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 a ha
  rw [hp] at h2
  simpa using h2

theorem useI {k ε : ℕ} {H : List (ℕ × ℕ)} (h : checkI k ε H = true) {F : List (ℕ × ℕ)}
    (hF : F ∈ cand) (ht : typeOK k ε F = true) (hp : packsE F H = true) :
    ((phiE (phiE F) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = F := by
  have h1 := List.all_eq_true.mp h F hF
  rw [ht, hp] at h1
  simpa using h1

theorem typeOK_iff {k ε : ℕ} {F : List (ℕ × ℕ)} :
    typeOK k ε F = true ↔ ∀ x ∈ F, 2 ≤ x.1 ∧ x.1 ≤ k ∧ x.2 ≤ ε := by
  simp [typeOK, List.all_eq_true, and_assoc]

theorem swapL_congr (P : List (List (ℕ × ℕ) × List (ℕ × ℕ))) {F₁ F₂ : List (ℕ × ℕ)}
    (h : (F₁ : Multiset (ℕ × ℕ)) = F₂) :
    ((swapL P F₁ : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = swapL P F₂ := by
  induction P with
  | nil => exact h
  | cons p P ih =>
    obtain ⟨a, b⟩ := p
    simp only [swapL, h]
    split_ifs <;> first | rfl | exact ih

theorem cand_cover {F : Multiset (ℕ × ℕ)} (hS : ∀ x ∈ F, x ∈ candS) (hc : F.card ≤ 2) :
    ∃ F₀ ∈ cand, (F₀ : Multiset (ℕ × ℕ)) = F := by
  rcases Nat.lt_or_ge F.card 1 with h0 | h1
  · refine ⟨[], by simp [cand], ?_⟩
    rw [Multiset.card_eq_zero.mp (show F.card = 0 by omega)]; rfl
  rcases Nat.lt_or_ge F.card 2 with h1' | h2
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp (show F.card = 1 by omega)
    refine ⟨[x], ?_, rfl⟩
    have hx := hS x (by simp)
    simp only [cand, List.mem_append, List.mem_map, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp (show F.card = 2 by omega)
    refine ⟨[x, y], ?_, rfl⟩
    have hx := hS x (by simp)
    have hy := hS y (by simp)
    simp only [cand, List.mem_append, List.mem_map, List.mem_flatMap]
    exact Or.inr ⟨x, hx, y, hy, rfl⟩

/-! ### Groups of type `G` -/

/-- `g` is of type `G`: a group contained in `G`, different from `uv`. -/
def TypeG (G : Multiset α) (u v : α) (g : Multiset α) : Prop :=
  2 ≤ g.card ∧ g ≤ G ∧ g ≠ u ::ₘ v ::ₘ 0

instance (G : Multiset α) (u v : α) : DecidablePred (TypeG G u v) :=
  fun g => by unfold TypeG; infer_instance

theorem uv_eq (u v : α) : (u ::ₘ v ::ₘ 0 : Multiset α) = pi u v (1, 1) := by
  simp [pi, Multiset.singleton_add]

theorem typeG_enc (huv : u ≠ v) {k ε : ℕ} (hε : ε ≤ 1) {g : Multiset α}
    (hg : TypeG (pi u v (k, ε)) u v g) :
    pi u v (enc u v g) = g ∧ 2 ≤ (enc u v g).1 ∧ (enc u v g).1 ≤ k ∧ (enc u v g).2 ≤ ε := by
  obtain ⟨h2, hle, hne⟩ := hg
  have he := pi_enc huv hle
  have hle' := hle
  rw [← he, pi_le_iff huv] at hle'
  refine ⟨he, ?_, hle'.1, hle'.2⟩
  have hc := card_pi (u := u) (v := v) (enc u v g)
  rw [he] at hc
  by_contra hlt
  apply hne
  rw [uv_eq, ← he]
  congr 1
  apply Prod.ext <;> simp <;> omega

theorem typeG_of (huv : u ≠ v) {k ε : ℕ} {x : ℕ × ℕ} (h2 : 2 ≤ x.1) (hk : x.1 ≤ k)
    (hε : x.2 ≤ ε) : TypeG (pi u v (k, ε)) u v (pi u v x) := by
  refine ⟨by rw [card_pi]; omega, (pi_le_iff huv).mpr ⟨hk, hε⟩, ?_⟩
  rw [uv_eq]
  intro h
  have := congrArg Prod.fst (pi_inj huv h)
  simp at this; omega

theorem count_u_sum_ge {z : Multiset (Multiset α)} (h : ∀ g ∈ z, 2 ≤ g.count u) :
    2 * z.card ≤ z.sum.count u := by
  induction z using Multiset.induction_on with
  | empty => simp
  | cons g z ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_add]
    have := h g (Multiset.mem_cons_self _ _)
    have := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    omega

theorem typeG_count (huv : u ≠ v) {k ε : ℕ} (hε : ε ≤ 1) {g : Multiset α}
    (hg : TypeG (pi u v (k, ε)) u v g) : 2 ≤ g.count u := by
  obtain ⟨he, h2, -⟩ := typeG_enc huv hε hg
  simpa [enc] using h2

/-- The swap on families of groups of type `G`. -/
noncomputable def phi (u v : α) (zG : Multiset (Multiset α)) : Multiset (Multiset α) :=
  ((phiE (zG.map (enc u v)).toList : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v)

theorem phi_eq {zG : Multiset (Multiset α)} {F₀ : List (ℕ × ℕ)}
    (h : (F₀ : Multiset (ℕ × ℕ)) = zG.map (enc u v)) :
    phi u v zG = ((phiE F₀ : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) := by
  unfold phi phiE
  rw [swapL_congr swapPairs (F₂ := F₀) (by rw [Multiset.coe_toList, h])]

theorem withUV_map (F : List (ℕ × ℕ)) (a : ℕ) :
    ((withUV F a : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) =
      (F : Multiset (ℕ × ℕ)).map (pi u v) + Multiset.replicate a (pi u v (1, 1)) := by
  rw [withUV, ← Multiset.coe_add, Multiset.map_add, Multiset.coe_replicate, Multiset.map_replicate]

/-- An encoded family of groups of type `G` of bounded content is in `cand`. -/
theorem enc_cover (huv : u ≠ v) {k ε : ℕ} (hk : k ≤ 4) (hε : ε ≤ 1)
    {zG : Multiset (Multiset α)} (hG : ∀ g ∈ zG, TypeG (pi u v (k, ε)) u v g)
    (hc : zG.sum.count u ≤ 5) :
    ∃ F₀ ∈ cand, (F₀ : Multiset (ℕ × ℕ)) = zG.map (enc u v) ∧ typeOK k ε F₀ = true ∧
      zG = (F₀ : Multiset (ℕ × ℕ)).map (pi u v) := by
  have hcard : zG.card ≤ 2 := by
    have := count_u_sum_ge (z := zG) fun g hg => typeG_count huv hε (hG g hg)
    omega
  have hS : ∀ x ∈ zG.map (enc u v), x ∈ candS := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨-, h2, h3, h4⟩ := typeG_enc huv hε (hG g hg)
    generalize enc u v g = p at h2 h3 h4 ⊢
    obtain ⟨a, b⟩ := p
    dsimp only at h2 h3 h4
    simp only [candS, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] <;> omega
  obtain ⟨F₀, hF₀, he⟩ := cand_cover hS (by simpa using hcard)
  refine ⟨F₀, hF₀, he, ?_, ?_⟩
  · rw [typeOK_iff]
    intro x hx
    have : x ∈ zG.map (enc u v) := by rw [← he]; exact hx
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp this
    obtain ⟨-, h2, h3, h4⟩ := typeG_enc huv hε (hG g hg)
    exact ⟨h2, h3, h4⟩
  · rw [he, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id zG]
    exact Multiset.map_congr rfl fun g hg => ((typeG_enc huv hε (hG g hg)).1).symm

/-! ### The map on families -/

/-- `z ↦ φ(z_G) + (the other members)`. -/
noncomputable def fmap (u v : α) (k ε : ℕ) (z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  phi u v (z.filter (TypeG (pi u v (k, ε)) u v)) +
    z.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g)

theorem count_v_rep (huv : u ≠ v) (a : ℕ) :
    (Multiset.replicate a (pi u v (1, 1))).sum.count v = a := by
  rw [Multiset.sum_replicate, Multiset.count_nsmul, count_pi huv]
  simp [Ne.symm huv]

theorem not_typeG_eq (huv : u ≠ v) {k ε : ℕ} {g : Multiset α} (h2 : 2 ≤ g.card)
    (hle : g ≤ pi u v (k, ε)) (h : ¬ TypeG (pi u v (k, ε)) u v g) : g = pi u v (1, 1) := by
  by_contra hne
  exact h ⟨h2, hle, by rw [uv_eq]; exact hne⟩

/-- The decomposition of a family in `D` (step 3 of the proof). -/
theorem side_decomp (huv : u ≠ v) {k ε : ℕ} (hk4 : k ≤ 4) (hε : ε ≤ 1) {Wx yx : Multiset α}
    {Hx : List (ℕ × ℕ)}
    (hR : ∀ R, Real2 Wx yx R → ∃ R₀, R = (Hx : Multiset (ℕ × ℕ)).map (pi u v) + R₀ ∧
      ∀ B ∈ R₀, B.count u ≤ 1)
    (hHG : ∀ h ∈ Hx, h.1 ≤ k ∧ h.2 ≤ ε)
    (hHs : ((Hx : Multiset (ℕ × ℕ)).map (pi u v)).sum.count u ≤ 5 ∧
      ((Hx : Multiset (ℕ × ℕ)).map (pi u v)).sum.count v ≤ 1)
    {z : Multiset (Multiset α)} (hz : z ∈ DSet Wx yx) :
    ∃ (R₀ z₂ : Multiset (Multiset α)) (a : ℕ) (F₀ : List (ℕ × ℕ)),
      Real2 Wx yx ((Hx : Multiset (ℕ × ℕ)).map (pi u v) + R₀) ∧ (∀ B ∈ R₀, B.count u ≤ 1) ∧
      Packs z₂ R₀ ∧ (∀ g ∈ z₂, ¬ TypeG (pi u v (k, ε)) u v g) ∧ a < 2 ∧ F₀ ∈ cand ∧
      typeOK k ε F₀ = true ∧
      z.filter (TypeG (pi u v (k, ε)) u v) = (F₀ : Multiset (ℕ × ℕ)).map (pi u v) ∧
      (F₀ : Multiset (ℕ × ℕ)) = (z.filter (TypeG (pi u v (k, ε)) u v)).map (enc u v) ∧
      z.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g) =
        Multiset.replicate a (pi u v (1, 1)) + z₂ ∧
      packsE (withUV F₀ a) Hx = true ∧ packsE F₀ Hx = true := by
  obtain ⟨hz2, R, hRr, hp⟩ := hz
  obtain ⟨R₀, rfl, hR₀⟩ := hR R hRr
  obtain ⟨z₁, z₂, rfl, hp₁, hp₂⟩ := packs_split hp
  have hz2TG : ∀ g ∈ z₂, ¬ TypeG (pi u v (k, ε)) u v g := by
    intro g hg htg
    obtain ⟨T, hT, hgT⟩ := packs_mem hp₂ hg
    have := Multiset.count_le_of_le u hgT
    have := hR₀ T hT
    have := typeG_count huv hε htg
    omega
  have hz1 : ∀ g ∈ z₁.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g), g = pi u v (1, 1) := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Multiset.mem_filter.mp hg
    obtain ⟨T, hT, hgT⟩ := packs_mem hp₁ hg1
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.mp hT
    exact not_typeG_eq huv (hz2 g (Multiset.mem_add.mpr (Or.inl hg1)))
      (hgT.trans ((pi_le_iff huv).mpr (hHG h hh))) hg2
  set a := (z₁.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g)).card
  have e1 : (z₁ + z₂).filter (TypeG (pi u v (k, ε)) u v) = z₁.filter (TypeG (pi u v (k, ε)) u v) := by
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hz2TG, add_zero]
  have e2 : z₁.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g) =
      Multiset.replicate a (pi u v (1, 1)) := Multiset.eq_replicate_card.mpr hz1
  have e3 : (z₁ + z₂).filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g) =
      Multiset.replicate a (pi u v (1, 1)) + z₂ := by
    rw [Multiset.filter_add, e2, Multiset.filter_eq_self.mpr hz2TG]
  have hz1eq : z₁ = z₁.filter (TypeG (pi u v (k, ε)) u v) + Multiset.replicate a (pi u v (1, 1)) := by
    rw [← e2, Multiset.filter_add_not]
  have hpz : Packs (z₁.filter (TypeG (pi u v (k, ε)) u v) + Multiset.replicate a (pi u v (1, 1)))
      ((Hx : Multiset (ℕ × ℕ)).map (pi u v)) := by rw [← hz1eq]; exact hp₁
  have hc := packs_sum_le hpz
  have hcu := Multiset.count_le_of_le u hc
  have hcv := Multiset.count_le_of_le v hc
  rw [Multiset.sum_add, Multiset.count_add] at hcu hcv
  rw [count_v_rep huv] at hcv
  obtain ⟨F₀, hF₀, he, ht, hpi⟩ := enc_cover huv hk4 hε
    (zG := z₁.filter (TypeG (pi u v (k, ε)) u v)) (fun g hg => (Multiset.mem_filter.mp hg).2)
    (by omega)
  refine ⟨R₀, z₂, a, F₀, hRr, hR₀, hp₂, hz2TG, by omega, hF₀, ht, by rw [e1, hpi], by rw [e1, he],
    e3, ?_, ?_⟩
  · rw [← packs_bridge huv, withUV_map, ← hpi]; exact hpz
  · rw [← packs_bridge huv, ← hpi]
    exact packs_le hpz (Multiset.le_add_right _ _)

theorem phi_typeG (huv : u ≠ v) {k ε : ℕ} {F : List (ℕ × ℕ)} (ht : typeOK k ε F = true) :
    ∀ g ∈ (F : Multiset (ℕ × ℕ)).map (pi u v), TypeG (pi u v (k, ε)) u v g := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hg
  obtain ⟨h1, h2, h3⟩ := typeOK_iff.mp ht x hx
  exact typeG_of huv h1 h2 h3

theorem side_mem (huv : u ≠ v) {k ε : ℕ} {Wx yx : Multiset α} {Hx : List (ℕ × ℕ)}
    (hR : ∀ R, Real2 Wx yx R → ∃ R₀, R = (Hx : Multiset (ℕ × ℕ)).map (pi u v) + R₀ ∧
      ∀ B ∈ R₀, B.count u ≤ 1)
    (hHG : ∀ h ∈ Hx, h.1 ≤ k ∧ h.2 ≤ ε)
    {z : Multiset (Multiset α)} (hz : z ∈ DSet Wx yx) :
    ∀ T ∈ z, T ≤ pi u v (k, ε) ∨ T.count u ≤ 1 := by
  obtain ⟨-, R, hRr, hp⟩ := hz
  obtain ⟨R₀, rfl, hR₀⟩ := hR R hRr
  obtain ⟨z₁, z₂, rfl, hp₁, hp₂⟩ := packs_split hp
  intro T hT
  rcases Multiset.mem_add.mp hT with hT | hT
  · obtain ⟨T', hT', hle⟩ := packs_mem hp₁ hT
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.mp hT'
    exact Or.inl (hle.trans ((pi_le_iff huv).mpr (hHG h hh)))
  · obtain ⟨T', hT', hle⟩ := packs_mem hp₂ hT
    exact Or.inr ((Multiset.count_le_of_le u hle).trans (hR₀ T' hT'))

theorem side_f1 (huv : u ≠ v) {k ε : ℕ} (hk4 : k ≤ 4) (hε : ε ≤ 1) {Wx yx Wy yy : Multiset α}
    {Hx Hy : List (ℕ × ℕ)}
    (hR : ∀ R, Real2 Wx yx R → ∃ R₀, R = (Hx : Multiset (ℕ × ℕ)).map (pi u v) + R₀ ∧
      ∀ B ∈ R₀, B.count u ≤ 1)
    (hHG : ∀ h ∈ Hx, h.1 ≤ k ∧ h.2 ≤ ε)
    (hHs : ((Hx : Multiset (ℕ × ℕ)).map (pi u v)).sum.count u ≤ 5 ∧
      ((Hx : Multiset (ℕ × ℕ)).map (pi u v)).sum.count v ≤ 1)
    (hT : ∀ R₀, Real2 Wx yx ((Hx : Multiset (ℕ × ℕ)).map (pi u v) + R₀) →
      Real2 Wy yy ((Hy : Multiset (ℕ × ℕ)).map (pi u v) + R₀))
    (hA : checkA k ε Hx Hy = true) {z : Multiset (Multiset α)} (hz : z ∈ DSet Wx yx) :
    fmap u v k ε z ∈ DSet Wy yy := by
  obtain ⟨R₀, z₂, a, F₀, hRr, -, hp₂, -, ha, hF₀, ht, -, e2, e3, hpa, -⟩ :=
    side_decomp huv hk4 hε hR hHG hHs hz
  obtain ⟨hpb, ht'⟩ := useA hA hF₀ ht ha hpa
  have hphi := phi_eq (u := u) (v := v) e2
  refine ⟨?_, _, hT R₀ hRr, ?_⟩
  · intro g hg
    unfold fmap at hg
    rcases Multiset.mem_add.mp hg with hg | hg
    · rw [hphi] at hg; exact (phi_typeG huv ht' g hg).1
    · exact hz.1 g (Multiset.mem_of_mem_filter hg)
  · unfold fmap
    rw [hphi, e3, ← add_assoc]
    refine packs_add ?_ hp₂
    rw [← withUV_map, packs_bridge huv]; exact hpb

theorem side_f2 (huv : u ≠ v) {k ε : ℕ} (hk4 : k ≤ 4) (hε : ε ≤ 1) {Wx yx : Multiset α}
    {Hx : List (ℕ × ℕ)}
    (hR : ∀ R, Real2 Wx yx R → ∃ R₀, R = (Hx : Multiset (ℕ × ℕ)).map (pi u v) + R₀ ∧
      ∀ B ∈ R₀, B.count u ≤ 1)
    (hHG : ∀ h ∈ Hx, h.1 ≤ k ∧ h.2 ≤ ε)
    (hHs : ((Hx : Multiset (ℕ × ℕ)).map (pi u v)).sum.count u ≤ 5 ∧
      ((Hx : Multiset (ℕ × ℕ)).map (pi u v)).sum.count v ≤ 1)
    (hB : checkB k ε Hx = true) {z z' : Multiset (Multiset α)} (hz : z ∈ DSet Wx yx)
    (hz' : z' ∈ DSet Wx yx) (hp : Packs z z') : Packs (fmap u v k ε z) (fmap u v k ε z') := by
  obtain ⟨-, -, -, F₀, -, -, -, -, -, hF₀, ht, e1, e2, -, -, -⟩ :=
    side_decomp huv hk4 hε hR hHG hHs hz
  obtain ⟨-, -, -, F₀', -, -, -, -, -, hF₀', ht', e1', e2', -, -, hpF'⟩ :=
    side_decomp huv hk4 hε hR hHG hHs hz'
  have hmem := side_mem huv hR hHG hz'
  have hz2 := hz.1
  have hz'2 := hz'.1
  rw [← Multiset.filter_add_not (TypeG (pi u v (k, ε)) u v) z'] at hp
  obtain ⟨a, b, rfl, hpa, hpb⟩ := packs_split hp
  have hb : ∀ g ∈ b, ¬ TypeG (pi u v (k, ε)) u v g := by
    intro g hg htg
    obtain ⟨T, hT, hgT⟩ := packs_mem hpb hg
    obtain ⟨hT1, hT2⟩ := Multiset.mem_filter.mp hT
    have c1 := Multiset.count_le_of_le u hgT
    have c2 := typeG_count huv hε htg
    rcases hmem T hT1 with hle | hc
    · have := not_typeG_eq huv (hz'2 T hT1) hle hT2
      rw [this, count_pi huv] at c1
      simp at c1; omega
    · omega
  have ha : ∀ g ∈ a.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g), g = pi u v (1, 1) := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Multiset.mem_filter.mp hg
    obtain ⟨T, hT, hgT⟩ := packs_mem hpa hg1
    exact not_typeG_eq huv (hz2 g (Multiset.mem_add.mpr (Or.inl hg1)))
      (hgT.trans (Multiset.mem_filter.mp hT).2.2.1) hg2
  set β := (a.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g)).card
  have e4 : a.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g) =
      Multiset.replicate β (pi u v (1, 1)) := Multiset.eq_replicate_card.mpr ha
  have e5 : a.filter (TypeG (pi u v (k, ε)) u v) = (F₀ : Multiset (ℕ × ℕ)).map (pi u v) := by
    rw [← e1, Multiset.filter_add, Multiset.filter_eq_nil.mpr hb, add_zero]
  have hpa' : Packs ((F₀ : Multiset (ℕ × ℕ)).map (pi u v) + Multiset.replicate β (pi u v (1, 1)))
      ((F₀' : Multiset (ℕ × ℕ)).map (pi u v)) := by
    rw [← e5, ← e4, Multiset.filter_add_not, ← e1']; exact hpa
  have hβ : β < 2 := by
    have c1 := Multiset.count_le_of_le v (packs_sum_le hpa')
    have c2 := Multiset.count_le_of_le v
      (packs_sum_le ((packs_bridge huv F₀' Hx).mpr hpF'))
    rw [Multiset.sum_add, Multiset.count_add, count_v_rep huv] at c1
    have := hHs.2
    omega
  have hq := useB hB hF₀ hF₀' ht ht' hpF' hβ
    ((packs_bridge huv _ _).mp (by rw [withUV_map]; exact hpa'))
  rw [← packs_bridge huv, withUV_map] at hq
  unfold fmap
  rw [phi_eq (u := u) (v := v) e2, phi_eq (u := u) (v := v) e2', Multiset.filter_add, e4,
    Multiset.filter_eq_self.mpr hb, ← add_assoc]
  exact packs_add hq hpb

theorem map_injOn {β γ : Type*} [DecidableEq β] (f : β → γ) (P : β → Prop)
    (hinj : ∀ a b, P a → P b → f a = f b → a = b) {A B : Multiset β} (hA : ∀ a ∈ A, P a)
    (hB : ∀ b ∈ B, P b) (h : A.map f = B.map f) : A = B := by
  induction A using Multiset.induction_on generalizing B with
  | empty =>
    simp only [Multiset.map_zero] at h
    exact (Multiset.map_eq_zero.mp h.symm).symm
  | cons a A ih =>
    have hm : f a ∈ B.map f := by rw [← h]; simp
    obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp hm
    have hab := hinj b a (hB b hb) (hA a (Multiset.mem_cons_self _ _)) hfb
    subst hab
    have hBe := Multiset.cons_erase hb
    rw [← hBe, Multiset.map_cons, Multiset.map_cons] at h
    rw [← hBe, ih (fun x hx => hA x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hB x (Multiset.mem_of_mem_erase hx)) ((Multiset.cons_inj_right _).mp h)]

/-- **Lemma 2.5**: in a sum-free interval `[z]` determines `C(z)` and the sums. -/
theorem lemma25 {Wx yx : Multiset α} (hsf : SumFree Wx yx) {z w : Multiset (Multiset α)}
    (hz : z ∈ DSet Wx yx) (hw : w ∈ DSet Wx yx) (h : br Wx z = br Wx w) :
    z.sum = w.sum ∧ z.map Multiset.sum = w.map Multiset.sum := by
  have key : ∀ x ∈ DSet Wx yx, (br Wx x).filter (· ∈ Wx) = Wx - x.sum ∧
      (br Wx x).filter (· ∉ Wx) = x.map Multiset.sum := by
    intro x hx
    have hM := DSet_mem_M hx
    have h1 : (x.map Multiset.sum).filter (· ∈ Wx) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro s hs
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hs
      exact hsf g (hM g hg)
    have h2 : (Wx - x.sum).filter (· ∈ Wx) = Wx - x.sum :=
      Multiset.filter_eq_self.mpr fun s hs => Multiset.mem_of_le tsub_le_self hs
    have h3 : (x.map Multiset.sum).filter (· ∉ Wx) = x.map Multiset.sum := by
      rw [Multiset.filter_eq_self]
      intro s hs
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hs
      exact hsf g (hM g hg)
    have h4 : (Wx - x.sum).filter (· ∉ Wx) = 0 :=
      Multiset.filter_eq_nil.mpr fun s hs h => h (Multiset.mem_of_le tsub_le_self hs)
    unfold br
    rw [Multiset.filter_add, Multiset.filter_add, h1, h2, h3, h4]
    simp
  obtain ⟨a1, a2⟩ := key z hz
  obtain ⟨b1, b2⟩ := key w hw
  rw [h] at a1 a2
  refine ⟨?_, a2.symm.trans b2⟩
  rw [← tsub_tsub_cancel_of_le (DSet_sum_le hz), ← tsub_tsub_cancel_of_le (DSet_sum_le hw),
    ← a1, b1]

theorem side_f3 {k ε : ℕ} {Wx yx Wy : Multiset α} (hsf : SumFree Wx yx)
    (hC2 : ∀ g h, TypeG (pi u v (k, ε)) u v g → g ∈ MSet Wx yx → h ∈ MSet Wx yx →
      ¬ TypeG (pi u v (k, ε)) u v h → g.sum ≠ h.sum)
    (hinj : ∀ g h, TypeG (pi u v (k, ε)) u v g → TypeG (pi u v (k, ε)) u v h →
      g.sum = h.sum → g = h)
    {z w : Multiset (Multiset α)} (hz : z ∈ DSet Wx yx) (hw : w ∈ DSet Wx yx)
    (h : br Wx z = br Wx w) : br Wy (fmap u v k ε z) = br Wy (fmap u v k ε w) := by
  classical
  obtain ⟨hs, hm⟩ := lemma25 hsf hz hw h
  let p : α → Prop := fun s => ∃ g ∈ MSet Wx yx, TypeG (pi u v (k, ε)) u v g ∧ g.sum = s
  have hfil : ∀ x ∈ DSet Wx yx,
      (x.map Multiset.sum).filter p = (x.filter (TypeG (pi u v (k, ε)) u v)).map Multiset.sum ∧
      (x.map Multiset.sum).filter (fun s => ¬ p s) =
        (x.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g)).map Multiset.sum := by
    intro x hx
    have hM := DSet_mem_M hx
    have hiff : ∀ g ∈ x, p g.sum ↔ TypeG (pi u v (k, ε)) u v g := by
      intro g hg
      constructor
      · rintro ⟨g', hg'M, htg', heq⟩
        by_contra hn
        exact hC2 g' g htg' hg'M (hM g hg) hn heq
      · intro htg; exact ⟨g, hM g hg, htg, rfl⟩
    constructor
    · rw [Multiset.filter_map]; congr 1
      exact Multiset.filter_congr fun g hg => hiff g hg
    · rw [Multiset.filter_map]; congr 1
      exact Multiset.filter_congr fun g hg => not_congr (hiff g hg)
  obtain ⟨z1, z2⟩ := hfil z hz
  obtain ⟨w1, w2⟩ := hfil w hw
  rw [hm] at z1 z2
  have hG : z.filter (TypeG (pi u v (k, ε)) u v) = w.filter (TypeG (pi u v (k, ε)) u v) :=
    map_injOn Multiset.sum (TypeG (pi u v (k, ε)) u v) hinj
      (fun g hg => (Multiset.mem_filter.mp hg).2) (fun g hg => (Multiset.mem_filter.mp hg).2)
      (z1.symm.trans w1)
  have hN : (z.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g)).map Multiset.sum =
      (w.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g)).map Multiset.sum := z2.symm.trans w2
  have hNs : (z.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g)).sum =
      (w.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g)).sum := by
    have e1 := congrArg Multiset.sum (Multiset.filter_add_not (TypeG (pi u v (k, ε)) u v) z)
    have e2 := congrArg Multiset.sum (Multiset.filter_add_not (TypeG (pi u v (k, ε)) u v) w)
    rw [Multiset.sum_add] at e1 e2
    rw [hG] at e1
    rw [← e1, ← e2] at hs
    exact add_left_cancel hs
  unfold br fmap
  rw [Multiset.sum_add, Multiset.sum_add, Multiset.map_add, Multiset.map_add, hG, hNs, hN]

theorem side_gf (huv : u ≠ v) {k ε : ℕ} (hk4 : k ≤ 4) (hε : ε ≤ 1) {Wx yx : Multiset α}
    {Hx Hy : List (ℕ × ℕ)}
    (hR : ∀ R, Real2 Wx yx R → ∃ R₀, R = (Hx : Multiset (ℕ × ℕ)).map (pi u v) + R₀ ∧
      ∀ B ∈ R₀, B.count u ≤ 1)
    (hHG : ∀ h ∈ Hx, h.1 ≤ k ∧ h.2 ≤ ε)
    (hHs : ((Hx : Multiset (ℕ × ℕ)).map (pi u v)).sum.count u ≤ 5 ∧
      ((Hx : Multiset (ℕ × ℕ)).map (pi u v)).sum.count v ≤ 1)
    (hA : checkA k ε Hx Hy = true) (hI : checkI k ε Hx = true)
    {z : Multiset (Multiset α)} (hz : z ∈ DSet Wx yx) : fmap u v k ε (fmap u v k ε z) = z := by
  obtain ⟨-, -, a, F₀, -, -, -, -, ha, hF₀, ht, e1, e2, -, hpa, hpF⟩ :=
    side_decomp huv hk4 hε hR hHG hHs hz
  have ht' := (useA hA hF₀ ht ha hpa).2
  have hTG := phi_typeG (u := u) (v := v) huv ht'
  have hphi := phi_eq (u := u) (v := v) e2
  have f1 : (fmap u v k ε z).filter (TypeG (pi u v (k, ε)) u v) =
      ((phiE F₀ : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) := by
    unfold fmap
    rw [hphi, Multiset.filter_add, Multiset.filter_eq_self.mpr hTG, Multiset.filter_filter]
    rw [Multiset.filter_eq_nil.mpr (fun g _ h => h.2 h.1), add_zero]
  have f2 : (fmap u v k ε z).filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g) =
      z.filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g) := by
    unfold fmap
    rw [hphi, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun g hg h => h (hTG g hg)),
      zero_add, Multiset.filter_eq_self.mpr (fun g hg => (Multiset.mem_filter.mp hg).2)]
  have hI' := useI hI hF₀ ht hpF
  have e3 : phi u v (((phiE F₀ : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v)) =
      z.filter (TypeG (pi u v (k, ε)) u v) := by
    rw [phi_eq (u := u) (v := v) (F₀ := phiE F₀), hI', e1]
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id ((phiE F₀ : List (ℕ × ℕ)) : Multiset (ℕ × ℕ))]
    exact Multiset.map_congr rfl fun x _ => (enc_pi huv x).symm
  show phi u v ((fmap u v k ε z).filter (TypeG (pi u v (k, ε)) u v)) +
    (fmap u v k ε z).filter (fun g => ¬ TypeG (pi u v (k, ε)) u v g) = z
  rw [f1, f2, e3, Multiset.filter_add_not]

/-! ### The two sides -/

theorem cons_sub_cons' (a : α) (A B : Multiset α) : (a ::ₘ A) - (a ::ₘ B) = A - B := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_tsub_add_eq_tsub_left]

theorem pi_cons (huv : u ≠ v) {k ε : ℕ} (hk : 1 ≤ k) :
    pi u v (2, 0) + pi u v (k - 1, ε) = u ::ₘ pi u v (k, ε) := by
  rw [pi_add huv]
  apply pi_ext huv
  · rw [count_pi huv, Multiset.count_cons_self, count_pi huv]; simp; omega
  · rw [count_pi huv, Multiset.count_cons_of_ne (Ne.symm huv), count_pi huv]; simp [Ne.symm huv]
  · intro w h1 h2
    rw [count_pi huv, Multiset.count_cons_of_ne h1, count_pi huv]; simp [h1, h2]

theorem sum_uu : (pi u v (2, 0)).sum = u + u := by
  rw [sum_pi]; simp [two_nsmul]

/-- A realization, given by all its classes, gives one listing the classes of size `≥ 2`. -/
theorem isReal_real2 {W y : Multiset α} {R : Multiset (Multiset α)} (h : IsReal W y R) :
    Real2 W y (R.filter fun B => 2 ≤ B.card) := by
  obtain ⟨h0, hs, hm⟩ := h
  have hN : ∀ c ∈ R.filter (fun B => ¬ 2 ≤ B.card), c.card = 1 := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Multiset.mem_filter.mp hc
    have := Multiset.card_pos.mpr (h0 c hc1)
    omega
  have e := Multiset.filter_add_not (fun B : Multiset α => 2 ≤ B.card) R
  have hsum : (R.filter fun B => 2 ≤ B.card).sum + (R.filter fun B => ¬ 2 ≤ B.card).sum = W := by
    rw [← Multiset.sum_add, e, hs]
  refine ⟨fun g hg => (Multiset.mem_filter.mp hg).2, by rw [← hsum]; exact Multiset.le_add_right _ _, ?_⟩
  unfold br
  rw [← hsum, add_tsub_cancel_left, ← map_sum_eq_sum_of_card_one hN, add_comm,
    ← Multiset.map_add, e, hm]

section sides

variable (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0)

theorem coe_pair_add {β : Type*} (a b : β) (R : Multiset β) :
    (([a, b] : List β) : Multiset β) + R = a ::ₘ b ::ₘ R := by
  rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add,
    Multiset.cons_add, zero_add]

theorem H_W (k ε : ℕ) (R₀ : Multiset (Multiset α)) :
    (([(k, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) + R₀ = pi u v (k, ε) ::ₘ R₀ := by
  simp

theorem H_W' (k ε : ℕ) (R₀ : Multiset (Multiset α)) :
    (([(2, 0), (k - 1, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) + R₀ =
      pi u v (2, 0) ::ₘ pi u v (k - 1, ε) ::ₘ R₀ := by
  simp only [Multiset.map_coe, List.map_cons, List.map_nil]
  exact coe_pair_add _ _ _

variable {W y : Multiset α}

theorem side_W_shape {k ε : ℕ} (hk : k = 3 ∨ k = 4)
    (C1 : ∀ R, IsReal W y R → pi u v (k, ε) ∈ R ∧ ∀ B ∈ R.erase (pi u v (k, ε)), B.count u ≤ 1) :
    ∀ R, Real2 W y R → ∃ R₀, R = (([(k, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) + R₀ ∧
      ∀ B ∈ R₀, B.count u ≤ 1 := by
  intro R hR
  obtain ⟨h1, h2⟩ := C1 _ (real2_isReal hR)
  have hG : pi u v (k, ε) ∈ R := by
    rcases Multiset.mem_add.mp h1 with h | h
    · exact h
    · obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp h
      have := congrArg Multiset.card ha
      rw [card_pi] at this; simp at this; omega
  refine ⟨R.erase (pi u v (k, ε)), ?_, fun B hB => h2 B ?_⟩
  · rw [H_W, Multiset.cons_erase hG]
  · rw [Multiset.erase_add_left_pos _ hG]; exact Multiset.mem_add.mpr (Or.inl hB)

theorem side_W'_shape {k ε : ℕ} (hk : k = 3 ∨ k = 4) {W' y' : Multiset α}
    (C3a : ∀ R, IsReal W' y' R → pi u v (2, 0) ∈ R ∧
      pi u v (k - 1, ε) ∈ R.erase (pi u v (2, 0)) ∧
      ∀ B ∈ (R.erase (pi u v (2, 0))).erase (pi u v (k - 1, ε)), B.count u ≤ 1) :
    ∀ R, Real2 W' y' R → ∃ R₀,
      R = (([(2, 0), (k - 1, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) + R₀ ∧
      ∀ B ∈ R₀, B.count u ≤ 1 := by
  intro R hR
  obtain ⟨h1, h2, h3⟩ := C3a _ (real2_isReal hR)
  have notS : ∀ g ∈ (W' - R.sum).map ({·} : α → Multiset α), g.card = 1 := by
    intro g hg
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hg
    simp
  have huu : pi u v (2, 0) ∈ R := by
    rcases Multiset.mem_add.mp h1 with h | h
    · exact h
    · have := notS _ h; rw [card_pi] at this; simp at this
  rw [Multiset.erase_add_left_pos _ huu] at h2 h3
  have hG' : pi u v (k - 1, ε) ∈ R.erase (pi u v (2, 0)) := by
    rcases Multiset.mem_add.mp h2 with h | h
    · exact h
    · have := notS _ h; rw [card_pi] at this; simp at this; omega
  rw [Multiset.erase_add_left_pos _ hG'] at h3
  refine ⟨(R.erase (pi u v (2, 0))).erase (pi u v (k - 1, ε)), ?_,
    fun B hB => h3 B (Multiset.mem_add.mpr (Or.inl hB))⟩
  rw [H_W', Multiset.cons_erase hG', Multiset.cons_erase huu]

/-- The realizations correspond: `{G} + R₀` and `{u², G'} + R₀`. -/
theorem real2_W_to_W' (huv : u ≠ v) {k ε : ℕ} (hk : k = 3 ∨ k = 4)
    (hb : (pi u v (k, ε)).sum ∈ y) (R₀ : Multiset (Multiset α)) :
    Real2 W y ((([(k, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) + R₀) ↔
      Real2 (u ::ₘ W) ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ y.erase (pi u v (k, ε)).sum)
        ((([(2, 0), (k - 1, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v) + R₀) := by
  have hk1 : 1 ≤ k := by omega
  rw [H_W, H_W']
  have hs : (pi u v (2, 0) ::ₘ pi u v (k - 1, ε) ::ₘ R₀).sum =
      u ::ₘ (pi u v (k, ε) ::ₘ R₀).sum := by
    rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, pi_cons huv hk1,
      Multiset.cons_add]
  have hcG : 3 ≤ (pi u v (k, ε)).card := by rw [card_pi]; simp only; omega
  have hcG' : 2 ≤ (pi u v (k - 1, ε)).card := by rw [card_pi]; simp only; omega
  have hcu : 2 ≤ (pi u v (2, 0)).card := by rw [card_pi]; simp
  constructor
  · rintro ⟨hc, hle, hbr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      simp only [Multiset.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · exact hcu
      · exact hcG'
      · exact hc g (Multiset.mem_cons_of_mem hg)
    · rw [hs]; exact (Multiset.cons_le_cons_iff u).mpr hle
    · have hy : y.erase (pi u v (k, ε)).sum =
          (W - (pi u v (k, ε) ::ₘ R₀).sum) + R₀.map Multiset.sum := by
        rw [← hbr]; unfold br
        rw [Multiset.map_cons, Multiset.erase_add_right_pos _ (Multiset.mem_cons_self _ _),
          Multiset.erase_cons_head]
      unfold br
      rw [hs, cons_sub_cons', hy]
      simp only [Multiset.map_cons, sum_uu, Multiset.add_cons]
  · rintro ⟨hc, hle, hbr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rcases Multiset.mem_cons.mp hg with rfl | hg
      · omega
      · exact hc g (by simp [hg])
    · rw [hs] at hle; exact (Multiset.cons_le_cons_iff u).mp hle
    · unfold br at hbr ⊢
      rw [hs, cons_sub_cons'] at hbr
      simp only [Multiset.map_cons, sum_uu, Multiset.add_cons] at hbr
      have h' := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hbr)
      rw [← Multiset.cons_erase hb, ← h', Multiset.map_cons, Multiset.add_cons]

theorem M'_sub (huv : u ≠ v) {k ε : ℕ} (hk : k = 3 ∨ k = 4) (hb : (pi u v (k, ε)).sum ∈ y)
    (C3a : ∀ R, IsReal (u ::ₘ W) ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ
        y.erase (pi u v (k, ε)).sum) R → pi u v (2, 0) ∈ R ∧
      pi u v (k - 1, ε) ∈ R.erase (pi u v (2, 0)) ∧
      ∀ B ∈ (R.erase (pi u v (2, 0))).erase (pi u v (k - 1, ε)), B.count u ≤ 1)
    {g : Multiset α}
    (hg : g ∈ MSet (u ::ₘ W) ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ y.erase (pi u v (k, ε)).sum)) :
    g ∈ MSet W y := by
  obtain ⟨h2, R, hR, B, hB, hgB⟩ := hg
  have hE := isReal_real2 hR
  have hBE : B ∈ R.filter fun B => 2 ≤ B.card :=
    Multiset.mem_filter.mpr ⟨hB, h2.trans (Multiset.card_le_card hgB)⟩
  obtain ⟨R₀, hR₀, -⟩ := side_W'_shape hk C3a _ hE
  rw [hR₀] at hE hBE
  have hW := (real2_W_to_W' huv hk hb R₀).mpr hE
  rw [H_W] at hW
  rw [H_W'] at hBE
  have hG : pi u v (k, ε) ∈ pi u v (k, ε) ::ₘ R₀ := Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons] at hBE
  rcases hBE with rfl | rfl | hBE
  · exact mem_M_of_le hW hG (hgB.trans ((pi_le_iff huv).mpr ⟨by omega, by simp⟩)) h2
  · exact mem_M_of_le hW hG (hgB.trans ((pi_le_iff huv).mpr ⟨by simp, le_rfl⟩)) h2
  · exact mem_M_of_le hW (Multiset.mem_cons_of_mem hBE) hgB h2

theorem sumFree' (huv : u ≠ v) {k ε : ℕ} (hk : k = 3 ∨ k = 4) (hb : (pi u v (k, ε)).sum ∈ y)
    (hu : u ∈ W) (hsf : SumFree W y)
    (C3a : ∀ R, IsReal (u ::ₘ W) ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ
        y.erase (pi u v (k, ε)).sum) R → pi u v (2, 0) ∈ R ∧
      pi u v (k - 1, ε) ∈ R.erase (pi u v (2, 0)) ∧
      ∀ B ∈ (R.erase (pi u v (2, 0))).erase (pi u v (k - 1, ε)), B.count u ≤ 1) :
    SumFree (u ::ₘ W) ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ y.erase (pi u v (k, ε)).sum) := by
  intro g hg hmem
  have hgM := M'_sub huv hk hb C3a hg
  rcases Multiset.mem_cons.mp hmem with h | h
  · exact hsf g hgM (h ▸ hu)
  · exact hsf g hgM h

/-- **Step 2**: different groups of type `G` have different sums. -/
theorem step2 (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) (huv : u ≠ v) {k ε : ℕ} (hε : ε ≤ 1)
    (hW : 0 ∉ W) (hu : u ∈ W) (hsf : SumFree W y) {R₀ : Multiset (Multiset α)}
    (hR : Real2 W y (pi u v (k, ε) ::ₘ R₀)) :
    ∀ g h, TypeG (pi u v (k, ε)) u v g → TypeG (pi u v (k, ε)) u v h → g.sum = h.sum → g = h := by
  have hGW : pi u v (k, ε) ≤ W := by
    have := hR.2.1; rw [Multiset.sum_cons] at this
    exact (Multiset.le_add_right _ _).trans this
  have hu0 : u ≠ 0 := fun h => hW (h ▸ hu)
  have hℓu := pos_of_ne ℓ hℓ hu0
  have hℓs : ∀ (n : ℕ) (x : α), ℓ (n • x) = n * ℓ x := fun n x => by
    rw [map_nsmul, smul_eq_mul]
  have noshift : ∀ a c : ℕ, c ≤ k → ε = 1 → a • u + v = c • u → False := by
    intro a c hc he hac
    have hvW : v ∈ W := by
      apply Multiset.mem_of_le hGW
      rw [← Multiset.count_pos, count_pi huv]; simp [Ne.symm huv, he]
    have hv0 : v ≠ 0 := fun h => hW (h ▸ hvW)
    have hℓv := pos_of_ne ℓ hℓ hv0
    have e := congrArg ℓ hac
    rw [map_add, hℓs, hℓs] at e
    have hca : a < c := by
      by_contra h
      have : c * ℓ u ≤ a * ℓ u := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨j, rfl⟩ : ∃ j, c = a + j := ⟨c - a, by omega⟩
    rw [add_nsmul] at hac
    have hv := add_left_cancel hac
    rcases Nat.lt_or_ge j 2 with hj | hj
    · have : j = 1 := by omega
      subst this; simp at hv; exact huv hv.symm
    · have hM : pi u v (j, 0) ∈ MSet W y :=
        mem_M_of_le hR (Multiset.mem_cons_self _ _) ((pi_le_iff huv).mpr ⟨by omega, by simp⟩)
          (by rw [card_pi]; simpa using hj)
      apply hsf _ hM
      rw [sum_pi]; simp only [zero_nsmul, add_zero]
      rw [← hv]; exact hvW
  intro g h hg hh hs
  obtain ⟨eg, g1, g2, g3⟩ := typeG_enc huv hε hg
  obtain ⟨eh, h1, h2, h3⟩ := typeG_enc huv hε hh
  rw [← eg, ← eh] at hs ⊢
  generalize enc u v g = p at g1 g2 g3 hs ⊢
  generalize enc u v h = q at h1 h2 h3 hs ⊢
  rw [sum_pi, sum_pi] at hs
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  dsimp only at g1 g2 g3 h1 h2 h3 hs
  rcases Nat.lt_or_ge b 1 with hb0 | hb1 <;> rcases Nat.lt_or_ge d 1 with hd0 | hd1
  · have hb : b = 0 := by omega
    have hd : d = 0 := by omega
    subst hb hd
    simp only [zero_nsmul, add_zero] at hs
    have e := congrArg ℓ hs
    rw [hℓs, hℓs] at e
    have : a = c := Nat.eq_of_mul_eq_mul_right hℓu e
    rw [this]
  · exfalso
    have hd : d = 1 := by omega
    have hb : b = 0 := by omega
    subst hb hd
    simp only [zero_nsmul, add_zero, one_nsmul] at hs
    exact noshift c a g2 (by omega) hs.symm
  · exfalso
    have hd : d = 0 := by omega
    have hb : b = 1 := by omega
    subst hb hd
    simp only [zero_nsmul, add_zero, one_nsmul] at hs
    exact noshift a c h2 (by omega) hs
  · have hb : b = 1 := by omega
    have hd : d = 1 := by omega
    subst hb hd
    have hs' := add_right_cancel hs
    have e := congrArg ℓ hs'
    rw [hℓs, hℓs] at e
    have : a = c := Nat.eq_of_mul_eq_mul_right hℓu e
    rw [this]

/-- The finite checks of step 4, for `k ∈ {3, 4}` and `ε ∈ {0, 1}`. -/
theorem allChecks {k ε : ℕ} (hk : k = 3 ∨ k = 4) (hε : ε ≤ 1) :
    checkA k ε [(k, ε)] [(2, 0), (k - 1, ε)] = true ∧
    checkA k ε [(2, 0), (k - 1, ε)] [(k, ε)] = true ∧
    checkB k ε [(k, ε)] = true ∧ checkB k ε [(2, 0), (k - 1, ε)] = true ∧
    checkI k ε [(k, ε)] = true ∧ checkI k ε [(2, 0), (k - 1, ε)] = true := by
  rcases hk with rfl | rfl <;> interval_cases ε <;> decide +kernel

include ℓ hℓ in
/-- **Theorem 5.2.** Let `G = u^k v^ε = pi u v (k, ε)` with `k ∈ {3, 4}`, `ε ≤ 1`, and put
`W' = W + {u}`, `y' = y - {σ(G)} + {2u, σ(G) - u}` (here `σ(G) - u = σ(u^{k-1} v^ε)`).
If `G` is separated ((C1), (C2), (C3) = (C3a) and (C3b)), then `[W, y] ≅ [W', y']`. -/
theorem separated {W y : Multiset α} (hW : 0 ∉ W) (hy : 0 ∉ y) (hsf : SumFree W y)
    (u v : α) (k ε : ℕ) (hk : k = 3 ∨ k = 4) (hε : ε ≤ 1) (huv : u ≠ v) (hu : u ∈ W)
    (hv : ε = 1 → v ∈ W) (hb : (pi u v (k, ε)).sum ∈ y)
    (C1 : ∀ R, IsReal W y R → pi u v (k, ε) ∈ R ∧
      ∀ B ∈ R.erase (pi u v (k, ε)), B.count u ≤ 1)
    (C2 : ∀ g h, TypeG (pi u v (k, ε)) u v g → h ∈ MSet W y →
      ¬ TypeG (pi u v (k, ε)) u v h → g.sum ≠ h.sum)
    (C3a : ∀ R, IsReal (u ::ₘ W) ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ
        y.erase (pi u v (k, ε)).sum) R →
      pi u v (2, 0) ∈ R ∧ pi u v (k - 1, ε) ∈ R.erase (pi u v (2, 0)) ∧
      ∀ B ∈ (R.erase (pi u v (2, 0))).erase (pi u v (k - 1, ε)), B.count u ≤ 1)
    (C3b : ∀ g h, TypeG (pi u v (k, ε)) u v g →
      g ∈ MSet (u ::ₘ W) ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ y.erase (pi u v (k, ε)).sum) →
      h ∈ MSet (u ::ₘ W) ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ y.erase (pi u v (k, ε)).sum) →
      ¬ TypeG (pi u v (k, ε)) u v h → g.sum ≠ h.sum) :
    Nonempty (GInt W y ≃o GInt (u ::ₘ W)
      ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ y.erase (pi u v (k, ε)).sum)) := by
  obtain ⟨cA, cA', cB, cB', cI, cI'⟩ := allChecks hk hε
  have hk4 : k ≤ 4 := by omega
  have hRW := side_W_shape hk C1
  have hRW' := side_W'_shape hk C3a
  have hHGW : ∀ h ∈ ([(k, ε)] : List (ℕ × ℕ)), h.1 ≤ k ∧ h.2 ≤ ε := by simp
  have hHGW' : ∀ h ∈ ([(2, 0), (k - 1, ε)] : List (ℕ × ℕ)), h.1 ≤ k ∧ h.2 ≤ ε := by
    simp; omega
  have eW : ((([(k, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v)).sum = pi u v (k, ε) := by
    have := H_W (u := u) (v := v) k ε 0
    rw [add_zero] at this; rw [this]; simp
  have eW' : ((([(2, 0), (k - 1, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v)).sum =
      u ::ₘ pi u v (k, ε) := by
    have := H_W' (u := u) (v := v) k ε 0
    rw [add_zero] at this
    rw [this, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero,
      pi_cons huv (by omega)]
  have hHsW : ((([(k, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v)).sum.count u ≤ 5 ∧
      ((([(k, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map (pi u v)).sum.count v ≤ 1 := by
    rw [eW, count_pi huv, count_pi huv]; simp [Ne.symm huv]; omega
  have hHsW' : ((([(2, 0), (k - 1, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map
        (pi u v)).sum.count u ≤ 5 ∧
      ((([(2, 0), (k - 1, ε)] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)).map
        (pi u v)).sum.count v ≤ 1 := by
    rw [eW', Multiset.count_cons_self, Multiset.count_cons_of_ne (Ne.symm huv), count_pi huv,
      count_pi huv]
    simp [Ne.symm huv]; omega
  have hT := fun R₀ => (real2_W_to_W' (W := W) huv hk hb R₀).mp
  have hT' := fun R₀ => (real2_W_to_W' (W := W) huv hk hb R₀).mpr
  have hu0 : u ≠ 0 := fun h => hW (h ▸ hu)
  have hW' : (0 : α) ∉ u ::ₘ W := by
    intro h
    rcases Multiset.mem_cons.mp h with h | h
    · exact hu0 h.symm
    · exact hW h
  have hy' : (0 : α) ∉ (u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ y.erase (pi u v (k, ε)).sum := by
    intro h
    simp only [Multiset.mem_cons] at h
    rcases h with h | h | h
    · exact add_ne_zero_l ℓ hℓ hu0 h.symm
    · refine sum_ne_zero_of ℓ hℓ ?_ ?_ h.symm
      · intro h0
        have := congrArg Multiset.card h0
        rw [card_pi] at this; simp at this; omega
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · rw [Multiset.eq_of_mem_replicate hx]; exact hu0
        · have hx' := Multiset.eq_of_mem_replicate hx
          have hε1 : ε = 1 := by
            have := Multiset.card_pos_iff_exists_mem.mpr ⟨x, hx⟩
            simp at this; omega
          rw [hx']; exact fun h0 => hW (h0 ▸ hv hε1)
    · exact hy (Multiset.mem_of_mem_erase h)
  have hsf' := sumFree' huv hk hb hu hsf C3a
  have hinj : ∀ z ∈ DSet W y, ∀ g h, TypeG (pi u v (k, ε)) u v g →
      TypeG (pi u v (k, ε)) u v h → g.sum = h.sum → g = h := by
    intro z hz
    obtain ⟨-, R, hR, -⟩ := hz
    obtain ⟨R₀, rfl, -⟩ := hRW R hR
    rw [H_W] at hR
    exact step2 ℓ hℓ huv hε hW hu hsf hR
  have hinj' : ∀ z ∈ DSet (u ::ₘ W)
      ((u + u) ::ₘ (pi u v (k - 1, ε)).sum ::ₘ y.erase (pi u v (k, ε)).sum),
      ∀ g h, TypeG (pi u v (k, ε)) u v g →
      TypeG (pi u v (k, ε)) u v h → g.sum = h.sum → g = h := by
    intro z hz
    obtain ⟨-, R, hR, -⟩ := hz
    obtain ⟨R₀, rfl, -⟩ := hRW' R hR
    have hR' := hT' R₀ hR
    rw [H_W] at hR'
    exact step2 ℓ hℓ huv hε hW hu hsf hR'
  refine iso_of_transfer ℓ hℓ hW hy hW' hy' (fmap u v k ε) (fmap u v k ε)
    (fun z hz => side_f1 huv hk4 hε hRW hHGW hHsW hT cA hz)
    (fun z hz => side_f1 huv hk4 hε hRW' hHGW' hHsW' hT' cA' hz)
    (fun z hz z' hz' hp => side_f2 huv hk4 hε hRW hHGW hHsW cB hz hz' hp)
    (fun z hz z' hz' hp => side_f2 huv hk4 hε hRW' hHGW' hHsW' cB' hz hz' hp)
    (fun z hz w hw h => side_f3 hsf (fun g h hg _ hh hnh => C2 g h hg hh hnh)
      (hinj z hz) hz hw h)
    (fun z hz w hw h => side_f3 hsf' C3b (hinj' z hz) hz hw h)
    (fun z hz => by rw [side_gf huv hk4 hε hRW hHGW hHsW cA cI hz])
    (fun z hz => by rw [side_gf huv hk4 hε hRW' hHGW' hHsW' cA' cI' hz])

end sides

end sep

end OMA.S_oeis_a369713.Gen

#print axioms OMA.S_oeis_a369713.Gen.separated
