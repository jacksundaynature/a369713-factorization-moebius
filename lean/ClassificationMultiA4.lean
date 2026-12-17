import ClassificationMultiA3

/-!
# Repeated blocks, part 4: case A

Case A: the atom is `{a, M}` with `a` a block that occurs at least twice and `M` (written `b`) a
block of the largest size, `M ≠ a`. Every atom of `[x, 1̂]` goes to the atom of the images under
`σ = π` (with `σ M = q`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiA4

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

section caseA

variable (h1 : G.π (G.a + G.b) = G.p + G.q) (hmax : ∀ w ∈ x.blocks, w.card ≤ G.b.card)
  (haX : G.a ∈ G.X)

include hmax in
theorem bigM {v w : Multiset α} (hv : v ≠ 0) (hw : w ∈ x.blocks) : G.b + v ≠ w := by
  intro h
  have := hmax w hw
  rw [← h, Multiset.card_add] at this
  have := cpos hv
  omega

include h1 haX in
theorem A_ad {d : Multiset α} (hd : d ∈ G.X) (hda : d ≠ G.a) (hdM : d ≠ G.b)
    (hs : G.a + d ≠ G.b) : AR x y Φ G.a d (G.π G.a) (G.π d) := by
  obtain ⟨Z, hZ⟩ := G.pairX haX hd (Ne.symm hda)
  refine G.pure h1 hZ (GS.ne_self_add (G.nz hd)) hs ?_
  rintro (⟨-, e⟩ | ⟨e, -⟩)
  · exact hdM e
  · exact G.hab e

include h1 haX in
theorem A3 {d : Multiset α} (hd : d ∈ G.X) (hda : d ≠ G.a) (hdM : d ≠ G.b)
    (hs : G.a + d ≠ G.b) : G.π G.a = G.p ∨ G.π G.a = G.q :=
  G.g3 h1 (Or.inl rfl) haX hd hda hdM (G.A_ad h1 haX hd hda hdM hs)

include h1 hmax haX in
theorem A_Mq (hpa : G.π G.a = G.p) (hMX : G.b ∈ G.X) {d : Multiset α} (hd : d ∈ G.X)
    (hda : d ≠ G.a) (hdM : d ≠ G.b) : G.π G.b = G.q := by
  obtain ⟨Z, hZ⟩ := G.pairX hMX hd (Ne.symm hdM)
  have A := G.pure h1 hZ (G.bigM hmax (G.nz hd) G.a_mem) (GS.ne_self_add (G.nz hd)) (by
    rintro (⟨e, -⟩ | ⟨-, e⟩)
    · exact G.hab e.symm
    · exact hda e)
  rcases G.g3 h1 (Or.inr rfl) hMX hd hda hdM A with e | e
  · exact absurd (G.injX hMX haX (e.trans hpa.symm)) (Ne.symm G.hab)
  · exact e

include h1 hmax haX in
theorem A_loop (hpa : G.π G.a = G.p) (hMX : G.b ∉ G.X) {d1 d2 : Multiset α} (m1 : d1 ∈ G.X)
    (m2 : d2 ∈ G.X) (n12 : d1 ≠ d2) (a1 : d1 ≠ G.a) (a2 : d2 ≠ G.a) (s1 : G.a + d1 ≠ G.b)
    (s2 : G.a + d2 ≠ G.b) : G.p ≠ G.q := by
  intro hpq
  have key : ∀ d ∈ G.X, d ≠ G.a → G.a + d ≠ G.b →
      ∃ e ∈ G.X, G.a + e = G.b ∧ G.π e = G.p + G.π d := by
    intro d hd hda hs
    have hdM : d ≠ G.b := fun e => hMX (e ▸ hd)
    obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
    obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
    have Aad := G.A_ad h1 haX hd hda hdM hs
    rw [hpa] at Aad
    obtain ⟨-, -, pbd⟩ := tf_pb hxz hz
    obtain ⟨g, h, Abd⟩ := ar_ex x y Φ (X := G.a ::ₘ Z)
      (show x.blocks = G.b ::ₘ d ::ₘ G.a ::ₘ Z by
        rw [hxz, Multiset.cons_swap G.a G.b, Multiset.cons_swap G.a d])
    have P := push_pb x y Φ pbd Abd
    have hd0 : G.π d ≠ 0 := y.blocks_ne_zero _ (by rw [hy']; simp)
    have extra : ∀ e ∈ Z, G.π e = G.p + G.π d → AR x y Φ G.b d (G.π e) G.p →
        ∃ e ∈ G.X, G.a + e = G.b ∧ G.π e = G.p + G.π d := by
      intro e heZ hee A
      have heX := G.memZ hZ e heZ
      refine ⟨e, heX, ?_, hee⟩
      by_contra hae
      have hea : e ≠ G.a := by
        intro h; rw [h, hpa] at hee; exact GS.ne_add_self hd0 hee.symm
      have heM : e ≠ G.b := fun h => hMX (h ▸ heX)
      have Aae := G.A_ad h1 haX heX hea heM hae
      rw [hpa] at Aae
      rcases AR.inj' A Aae.swr with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact G.hab e1.symm
      · exact heM e1.symm
    rcases belowT y.blocks_ne_zero hy' hz' P with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
    · exfalso
      rcases AR.inj' (Abd.of_peq e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact G.hab e1.symm
      · exact hda e2
    · exfalso
      rcases AR.inj' (Abd.of_peq e) Aad with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact G.hab e1.symm
      · exact hdM e1.symm
    · exfalso
      rw [← hpq] at e
      rcases AR.inj' (Abd.of_peq e) Aad with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact G.hab e1.symm
      · exact hdM e1.symm
    · exact absurd m (G.t_notin h1 (G.memZ hZ))
    · obtain ⟨u, hu, hue⟩ := Multiset.mem_map.mp m
      rw [← hpq] at e
      exact extra u hu hue (Abd.of_peq (e.trans' (by rw [← hue]; exact PEq.refl' _ _)))
    · obtain ⟨u, hu, hue⟩ := Multiset.mem_map.mp m
      rw [← hpq] at e hue
      exact extra u hu hue (Abd.of_peq (e.trans' (by rw [← hue]; exact PEq.refl' _ _)))
  obtain ⟨e1, me1, he1, pe1⟩ := key d1 m1 a1 s1
  obtain ⟨e2, me2, he2, pe2⟩ := key d2 m2 a2 s2
  have : e1 = e2 := add_left_cancel (he1.trans he2.symm)
  rw [this, pe2] at pe1
  exact n12 (G.injX m1 m2 (add_left_cancel pe1).symm)

include h1 hmax haX in
theorem A_qX (hpa : G.π G.a = G.p) (hMX : G.b ∉ G.X) (hpq : G.p ≠ G.q)
    (hr3 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ G.a ∧ d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∀ c ∈ G.X, G.π c ≠ G.q := by
  intro c hc hcq
  have hca : c ≠ G.a := fun e => hpq (by rw [← hpa, ← e, hcq])
  have hcM : c ≠ G.b := fun e => hMX (e ▸ hc)
  obtain ⟨d, hd, hda, hdc, hs1, hs2⟩ := hr3 c hc hca
  have hdM : d ≠ G.b := fun e => hMX (e ▸ hd)
  obtain ⟨Z1, hZ1⟩ := G.pairX hc hd (Ne.symm hdc)
  have Acd := G.pure h1 hZ1 hs1 hs2 (by
    rintro (⟨e, -⟩ | ⟨e, -⟩)
    · exact hca e
    · exact hcM e)
  rw [hcq] at Acd
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  obtain ⟨-, -, P⟩ := tf_pb hy' hz'
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  have e0 : PEq c' d' c d := AR.inj' A' Acd
  rcases belowT x.blocks_ne_zero hxz hz pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hca e1
    · exact hcM e1
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hca e1
    · exact hda e2
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hcM e1
    · exact hdc e1.symm
  · exact G.htX (G.memZ hZ _ m)
  · rcases e0.symm'.trans' e with ⟨-, e2⟩ | ⟨e1, -⟩
    · exact hdM e2
    · exact hcM e1
  · exact G.bigM hmax (G.nz hd) (G.memX (G.memZ hZ _ m)) rfl

include h1 hmax in
theorem A_MM (hMX : G.b ∈ G.X) (hpq : G.p ≠ G.q) (hMq : G.π G.b = G.q) :
    AR x y Φ G.b G.b G.q G.q := by
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hMX
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  obtain ⟨-, -, P⟩ := tf_pb hy' hz'
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  rw [hMq] at A'
  have bad : AR x y Φ G.a G.b G.q G.q → False := fun A => by
    rcases AR.fun' A G.ar_ab with ⟨e, -⟩ | ⟨-, e⟩
    · exact hpq e.symm
    · exact hpq e.symm
  rcases belowT x.blocks_ne_zero hxz hz pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exact (bad (A'.of_peql e)).elim
  · exact (bad (A'.of_peql e)).elim
  · exact A'.of_peql e
  · exact absurd (G.memZ hZ _ m) G.htX
  · exact absurd (G.memZ hZ _ m) G.htX
  · exact absurd rfl (G.bigM hmax G.b0 (G.memX (G.memZ hZ _ m)))

include h1 hmax haX in
theorem A_ad0 (hpa : G.π G.a = G.p) (hq : ∀ c ∈ G.X, c ≠ G.b → G.π c ≠ G.q) {d0 : Multiset α}
    (hd0 : d0 ∈ G.X) (hd0a : d0 ≠ G.a) (hs : G.a + d0 = G.b) :
    AR x y Φ G.a d0 G.p (G.π d0) := by
  have hd0M : d0 ≠ G.b := fun e => GS.ne_self_add' G.a0 (hs.trans e.symm)
  obtain ⟨Z1, hZ1⟩ := Multiset.exists_cons_of_mem hd0
  obtain ⟨z1, hz1, hz1', hxz1, hy1⟩ := G.page_T1 h1 hZ1
  obtain ⟨-, P1, -⟩ := tf_pb hy1 hz1'
  obtain ⟨c1, d1, A1, pb1⟩ := pull_pb x y Φ P1
  obtain ⟨Z2, hZ2⟩ := G.pairX haX hd0 (Ne.symm hd0a)
  obtain ⟨z2, hz2, hz2', hxz2, hy2⟩ := G.page_P1 h1 hZ2
  have P2 := (pbP hy2 hz2').2
  rw [hpa] at P2
  obtain ⟨c2, d2, A2, pb2⟩ := pull_pb x y Φ P2
  have e12 : PEq c1 d1 c2 d2 := AR.inj' A1 A2
  have hxz2' : x.blocks = G.a ::ₘ G.a ::ₘ d0 ::ₘ (G.b ::ₘ Z2) := by
    rw [hxz2]; simp only [← Multiset.singleton_add]; abel
  have hz2'' : z2.1.blocks = (G.a + G.a + d0) ::ₘ (G.b ::ₘ Z2) := by
    rw [hz2, add_assoc, hs]
  -- the second element: the atom is one of `aa`, `a d0`, `(2a) d0`, `M a`
  have L2 : ∀ U V : Multiset α, PEq c1 d1 U V →
      PEq U V G.a G.a ∨ PEq U V G.a d0 ∨ PEq U V (G.a + G.a) d0 ∨ PEq U V G.b G.a := by
    intro U V hUV
    have e1 : PEq U V c2 d2 := hUV.symm'.trans' e12
    rcases belowT x.blocks_ne_zero hxz2' hz2'' pb2 with e | e | e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl (e1.trans' e)
    · exact Or.inr (Or.inl (e1.trans' e))
    · exact Or.inr (Or.inl (e1.trans' e))
    · exact Or.inr (Or.inr (Or.inl (e1.trans' e)))
    · rw [hs] at e; exact Or.inr (Or.inr (Or.inr (e1.trans' e)))
    · rw [hs] at e; exact Or.inr (Or.inr (Or.inr (e1.trans' e)))
  have Mne : ∀ V : Multiset α, (V = d0 ∨ V = G.b) → PEq G.b V G.a G.a ∨ PEq G.b V G.a d0 ∨
      PEq G.b V (G.a + G.a) d0 ∨ PEq G.b V G.b G.a → False := by
    intro V hV h
    have hMa : G.b ≠ G.a := Ne.symm G.hab
    rcases h with (⟨e, -⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩) | (⟨e, e2⟩ | ⟨e, -⟩) | (⟨-, e⟩ | ⟨e, -⟩)
    · exact hMa e
    · exact hMa e
    · exact hMa e
    · exact hd0M e.symm
    · rcases hV with rfl | rfl
      · exact hd0a (add_left_cancel (hs.trans e))
      · exact hd0M e2.symm
    · exact hd0M e.symm
    · rcases hV with rfl | rfl
      · exact hd0a e
      · exact hMa e
    · exact hMa e
  rcases belowT x.blocks_ne_zero hxz1 hz1 pb1 with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exfalso
    rcases AR.fun' (A1.of_peql e) G.ar_ab with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact hq d0 hd0 hd0M e2
    · exact hd0a (G.injX hd0 haX (e2.trans hpa.symm))
  · exact A1.of_peql e
  · exact (Mne d0 (Or.inl rfl) (L2 _ _ e)).elim
  · exact absurd (G.memZ hZ1 _ m) G.htX
  · rw [hs] at e; exact (Mne G.b (Or.inr rfl) (L2 _ _ e)).elim
  · exact absurd rfl (G.bigM hmax (G.nz hd0) (G.memX (G.memZ hZ1 _ m)))

include h1 hmax haX in
theorem A_Md0 (hpa : G.π G.a = G.p) (hMX : G.b ∉ G.X) (hpq : G.p ≠ G.q)
    (hq : ∀ c ∈ G.X, c ≠ G.b → G.π c ≠ G.q) {d0 : Multiset α} (hd0 : d0 ∈ G.X)
    (hd0a : d0 ≠ G.a) (hs : G.a + d0 = G.b) : AR x y Φ G.b d0 G.q (G.π d0) := by
  have Aad0 := G.A_ad0 h1 hmax haX hpa hq hd0 hd0a hs
  obtain ⟨Z1, hZ1⟩ := Multiset.exists_cons_of_mem hd0
  obtain ⟨z1, hz1, hz1', hxz1, hy1⟩ := G.page_T1 h1 hZ1
  obtain ⟨-, -, P⟩ := tf_pb hy1 hz1'
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  rcases belowT x.blocks_ne_zero hxz1 hz1 pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exfalso
    rcases AR.fun' (A'.of_peql e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hpq e1.symm
    · exact hd0a (G.injX hd0 haX (e2.trans hpa.symm))
  · exfalso
    rcases AR.fun' (A'.of_peql e) Aad0 with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact hpq e1.symm
    · exact hpq (e1.trans e2).symm
  · exact A'.of_peql e
  · exact absurd (G.memZ hZ1 _ m) G.htX
  · rw [hs] at m; exact absurd (G.memZ hZ1 _ m) hMX
  · exact absurd rfl (G.bigM hmax (G.nz hd0) (G.memX (G.memZ hZ1 _ m)))

include h1 hmax haX in
theorem A4 (hpa : G.π G.a = G.p) (hMX : G.b ∉ G.X) (hpq : G.p ≠ G.q)
    (hqX : ∀ c ∈ G.X, G.π c ≠ G.q) :
    ∀ d ∈ G.X, d ≠ G.a → AR x y Φ G.b d G.q (G.π d) := by
  have hq : ∀ c ∈ G.X, c ≠ G.b → G.π c ≠ G.q := fun c hc _ => hqX c hc
  have key : ∀ n, ∀ d, G.b.card - d.card = n → d ∈ G.X → d ≠ G.a →
      AR x y Φ G.b d G.q (G.π d) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hn hd hda
      by_cases hs : G.a + d = G.b
      · exact G.A_Md0 h1 hmax haX hpa hMX hpq hq hd hda hs
      have hdM : d ≠ G.b := fun e => hMX (e ▸ hd)
      obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
      obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
      obtain ⟨-, -, P⟩ := tf_pb hy' hz'
      obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
      have Aad := G.A_ad h1 haX hd hda hdM hs
      rw [hpa] at Aad
      rcases belowT x.blocks_ne_zero hxz hz pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
      · exfalso
        rcases AR.fun' (A'.of_peql e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
        · exact hpq e1.symm
        · exact hda (G.injX hd haX (e2.trans hpa.symm))
      · exfalso
        rcases AR.fun' (A'.of_peql e) Aad with ⟨e1, -⟩ | ⟨e1, e2⟩
        · exact hpq e1.symm
        · exact hpq (e1.trans e2).symm
      · exact A'.of_peql e
      · exact absurd (G.memZ hZ _ m) G.htX
      · have hadX := G.memZ hZ _ m
        have c1 := hmax _ (G.memX hadX)
        rw [Multiset.card_add] at c1
        have c2 := cpos G.a0
        have A2 := ih (G.b.card - (G.a + d).card) (by rw [Multiset.card_add]; omega) (G.a + d)
          rfl hadX (GS.ne_self_add (G.nz hd))
        rcases AR.fun' (A'.of_peql e).swl A2 with ⟨-, e2⟩ | ⟨e1, -⟩
        · exact absurd (G.injX hd hadX e2).symm (GS.ne_self_add' G.a0)
        · exact absurd e1.symm (hqX _ hadX)
      · exact absurd rfl (G.bigM hmax (G.nz hd) (G.memX (G.memZ hZ _ m)))
  exact fun d hd hda => key _ d rfl hd hda

include h1 hmax haX in
theorem A5M (hpa : G.π G.a = G.p) {u v : Multiset α} {Z : Multiset (Multiset α)}
    (hX : G.X = u ::ₘ v ::ₘ Z) (hs : u + v = G.b) (hua : u ≠ G.a) (hva : v ≠ G.a) :
    AR x y Φ u v (G.π u) (G.π v) := by
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_P1 h1 hX
  have P := (pbP hy' hz').2
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  have uX : u ∈ G.X := by rw [hX]; exact Multiset.mem_cons_self _ _
  have vX : v ∈ G.X := by rw [hX]; simp
  have huM : u ≠ G.b := fun e => GS.ne_self_add (G.nz vX) (hs.trans e.symm)
  have hvM : v ≠ G.b := fun e => GS.ne_self_add' (G.nz uX) (hs.trans e.symm)
  have hxz' : x.blocks = G.a ::ₘ u ::ₘ v ::ₘ (G.b ::ₘ Z) := by
    rw [hxz]; simp only [← Multiset.singleton_add]; abel
  have hz2 : z.1.blocks = (G.a + u + v) ::ₘ (G.b ::ₘ Z) := by
    rw [hz, ← hs, add_assoc]
  have sau : G.a + u ≠ G.b := fun e => hva (add_left_cancel (hs.trans (e.symm.trans (add_comm G.a u))))
  have sav : G.a + v ≠ G.b := fun e => hua (add_right_cancel (hs.trans e.symm))
  have Au := G.A_ad h1 haX uX hua huM sau
  have Av := G.A_ad h1 haX vX hva hvM sav
  rw [hpa] at Au Av
  rcases belowT x.blocks_ne_zero hxz' hz2 pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exfalso
    rcases AR.fun' (A'.of_peql e) Au with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hua (G.injX uX haX (e1.trans hpa.symm))
    · exact hva (G.injX vX haX (e2.trans hpa.symm))
  · exfalso
    rcases AR.fun' (A'.of_peql e) Av with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hua (G.injX uX haX (e1.trans hpa.symm))
    · exact hva (G.injX vX haX (e2.trans hpa.symm))
  · exact A'.of_peql e
  · exfalso
    rcases Multiset.mem_cons.mp m with e1 | m'
    · exact sau e1
    · obtain ⟨Z'', hZ''⟩ := Multiset.exists_cons_of_mem m'
      have hX3 : G.X = v ::ₘ (G.a + u) ::ₘ (u ::ₘ Z'') := by
        rw [hX, hZ'']; simp only [← Multiset.singleton_add]; abel
      have hsum : v + (G.a + u) = G.a + G.b := by rw [← hs]; abel
      have A3 := G.pure h1 hX3 (by rw [hsum]; exact GS.ne_self_add G.b0)
        (by rw [hsum]; exact GS.ne_self_add' G.a0) (by
          rintro (⟨e1, -⟩ | ⟨e1, -⟩)
          · exact hva e1
          · exact hvM e1)
      have hauX : G.a + u ∈ G.X := by rw [hX3]; simp
      rcases AR.fun' A3 (A'.of_peql e).swl with ⟨e1, e2⟩ | ⟨-, e2⟩
      · exact GS.ne_self_add' G.a0 (G.injX hauX uX (e2.trans e1))
      · exact GS.ne_self_add' G.a0 (G.injX hauX uX e2)
  · exfalso
    rcases Multiset.mem_cons.mp m with e1 | m'
    · exact sav e1
    · obtain ⟨Z'', hZ''⟩ := Multiset.exists_cons_of_mem m'
      have hX3 : G.X = u ::ₘ (G.a + v) ::ₘ (v ::ₘ Z'') := by
        rw [hX, hZ'']; simp only [← Multiset.singleton_add]; abel
      have hsum : u + (G.a + v) = G.a + G.b := by rw [← hs]; abel
      have A3 := G.pure h1 hX3 (by rw [hsum]; exact GS.ne_self_add G.b0)
        (by rw [hsum]; exact GS.ne_self_add' G.a0) (by
          rintro (⟨e1, -⟩ | ⟨e1, -⟩)
          · exact hua e1
          · exact huM e1)
      have havX : G.a + v ∈ G.X := by rw [hX3]; simp
      rcases AR.fun' A3 (A'.of_peql e).swl with ⟨-, e2⟩ | ⟨e1, e2⟩
      · exact GS.ne_self_add' G.a0 (G.injX havX vX e2)
      · exact GS.ne_self_add' G.a0 (G.injX havX vX (e2.trans e1))
  · exfalso
    rw [hs] at e
    rcases AR.fun' (A'.of_peql e).swl G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hua (G.injX uX haX (e1.trans hpa.symm))
    · exact hva (G.injX vX haX (e2.trans hpa.symm))

include h1 hmax haX in
theorem A5a (hpa : G.π G.a = G.p) (hq : ∀ c ∈ G.X, c ≠ G.b → G.π c ≠ G.q)
    (hMd : ∀ d ∈ G.X, d ≠ G.a → d ≠ G.b → AR x y Φ G.b d G.q (G.π d))
    {u v : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = u ::ₘ v ::ₘ Z) (hs : u + v = G.a) :
    AR x y Φ u v (G.π u) (G.π v) := by
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_P1 h1 hX
  have P := (pbP hy' hz').2
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  have uX : u ∈ G.X := by rw [hX]; exact Multiset.mem_cons_self _ _
  have vX : v ∈ G.X := by rw [hX]; simp
  have hua : u ≠ G.a := fun e => GS.ne_self_add (G.nz vX) (hs.trans e.symm)
  have hva : v ≠ G.a := fun e => GS.ne_self_add' (G.nz uX) (hs.trans e.symm)
  have cb : (u + v).card ≤ G.b.card := hs ▸ hmax G.a G.a_mem
  rw [Multiset.card_add] at cb
  have huM : u ≠ G.b := fun e => by
    have := cpos (G.nz vX); rw [e] at cb; omega
  have hvM : v ≠ G.b := fun e => by
    have := cpos (G.nz uX); rw [e] at cb; omega
  have hxz' : x.blocks = G.b ::ₘ u ::ₘ v ::ₘ (G.a ::ₘ Z) := by
    rw [hxz]; simp only [← Multiset.singleton_add]; abel
  have hz2 : z.1.blocks = (G.b + u + v) ::ₘ (G.a ::ₘ Z) := by
    rw [hz, ← hs, show u + v + G.b = G.b + u + v by abel]
  have outW : ∀ w, w ∈ G.a ::ₘ Z → w ∈ x.blocks := fun w hw => by
    rcases Multiset.mem_cons.mp hw with e1 | e1
    · rw [e1]; exact G.a_mem
    · exact G.memX (G.memZ2 hX _ e1)
  rcases belowT x.blocks_ne_zero hxz' hz2 pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exfalso
    rcases AR.fun' (A'.of_peql e) (hMd u uX hua huM) with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hq u uX huM e1
    · exact hq v vX hvM e2
  · exfalso
    rcases AR.fun' (A'.of_peql e) (hMd v vX hva hvM) with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hq u uX huM e1
    · exact hq v vX hvM e2
  · exact A'.of_peql e
  · exact absurd rfl (G.bigM hmax (G.nz uX) (outW _ m))
  · exact absurd rfl (G.bigM hmax (G.nz vX) (outW _ m))
  · exfalso
    rw [hs] at e
    rcases AR.fun' (A'.of_peql e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hua (G.injX uX haX (e1.trans hpa.symm))
    · exact hva (G.injX vX haX (e2.trans hpa.symm))

include h1 hmax haX in
theorem A6 (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q)
    (hMd : ∀ d ∈ G.X, d ≠ G.a → d ≠ G.b → AR x y Φ G.b d G.q (G.π d))
    (hMM : G.b ∈ G.X → AR x y Φ G.b G.b G.q G.q) : AR x y Φ G.a G.a G.p G.p := by
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem haX
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  obtain ⟨-, P, -⟩ := tf_pb hy' hz'
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  rw [hpa] at A'
  have bad : AR x y Φ G.a G.b G.p G.p → False := fun A => by
    rcases AR.fun' A G.ar_ab with ⟨-, e⟩ | ⟨e, -⟩
    · exact hpq e
    · exact hpq e
  rcases belowT x.blocks_ne_zero hxz hz pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exact (bad (A'.of_peql e)).elim
  · exact A'.of_peql e
  · exact (bad (A'.of_peql e).swl).elim
  · exact absurd (G.memZ hZ _ m) G.htX
  · exfalso
    have m2 := G.memZ hZ _ m
    have A2 : AR x y Φ (G.a + G.a) G.b G.p G.p := A'.of_peql e
    by_cases h2 : G.a + G.a = G.b
    · rw [h2] at A2 m2
      rcases AR.fun' A2 (hMM m2) with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact hpq e1
      · exact hpq e1
    · rcases AR.fun' A2 (hMd _ m2 (GS.ne_self_add G.a0) h2).swl with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact hpq e1
      · exact hpq e2
  · rw [add_comm] at m; exact absurd (G.memZ hZ _ m) G.htX

include h1 hmax haX in
theorem A_pairX (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q)
    (hq : ∀ c ∈ G.X, c ≠ G.b → G.π c ≠ G.q)
    (hMd : ∀ d ∈ G.X, d ≠ G.a → d ≠ G.b → AR x y Φ G.b d G.q (G.π d))
    (hMM : G.b ∈ G.X → AR x y Φ G.b G.b G.q G.q) {c d : Multiset α} {Z : Multiset (Multiset α)}
    (hX : G.X = c ::ₘ d ::ₘ Z) (hcM : c ≠ G.b) (hdM : d ≠ G.b) :
    AR x y Φ c d (G.π c) (G.π d) := by
  have cX : c ∈ G.X := by rw [hX]; exact Multiset.mem_cons_self _ _
  have dX : d ∈ G.X := by rw [hX]; simp
  by_cases hcda : c = G.a ∧ d = G.a
  · rw [hcda.1, hcda.2, hpa]; exact G.A6 h1 hmax haX hpa hpq hMd hMM
  by_cases e1 : c + d = G.b
  · by_cases hca : c = G.a
    · have hda : d ≠ G.a := fun e => hcda ⟨hca, e⟩
      rw [hca] at e1 ⊢
      rw [hpa]
      exact G.A_ad0 h1 hmax haX hpa hq dX hda e1
    by_cases hda : d = G.a
    · rw [hda] at e1 ⊢
      rw [hpa]
      exact (G.A_ad0 h1 hmax haX hpa hq cX hca (by rw [add_comm]; exact e1)).swl.swr
    exact G.A5M h1 hmax haX hpa hX e1 hca hda
  by_cases e2 : c + d = G.a
  · exact G.A5a h1 hmax haX hpa hq hMd hX e2
  exact G.pure h1 hX e2 e1 (by
    rintro (⟨-, e⟩ | ⟨e, -⟩)
    · exact hdM e
    · exact hcM e)

include h1 hmax haX in
theorem caseA_fin (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q)
    (hq : ∀ c ∈ G.X, c ≠ G.b → G.π c ≠ G.q)
    (hMd : ∀ d ∈ G.X, d ≠ G.a → d ≠ G.b → AR x y Φ G.b d G.q (G.π d))
    (hMM : G.b ∈ G.X → AR x y Φ G.b G.b G.q G.q) (hMq : G.b ∈ G.X → G.π G.b = G.q) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  let σ : Multiset α → Multiset β := fun c => if c = G.b then G.q else G.π c
  have σb : σ G.b = G.q := if_pos rfl
  have σc : ∀ c, c ≠ G.b → σ c = G.π c := fun c h => if_neg h
  have σX : ∀ c ∈ G.X, σ c = G.π c := fun c hc => by
    by_cases h : c = G.b
    · rw [h, σb, hMq (h ▸ hc)]
    · exact σc c h
  have hY : G.X.map G.π = G.Y := by
    have := G.hπ
    rw [Multiset.map_cons, h1, Multiset.cons_inj_right] at this
    exact this
  have memb : ∀ v ∈ x.blocks, v ≠ G.b → v ∈ G.X := fun v hv hvb => by
    by_cases hva : v = G.a
    · rw [hva]; exact haX
    · exact G.mem_x_ne hv hva hvb
  have hb1 : ∀ d R, x.blocks = G.b ::ₘ d ::ₘ R → AR x y Φ G.b d (σ G.b) (σ d) := by
    intro d R h
    rw [σb]
    by_cases hda : d = G.a
    · rw [hda, σc G.a G.hab, hpa]; exact G.ar_ab.swl.swr
    by_cases hdM : d = G.b
    · rw [hdM, σb]
      apply hMM
      rw [hdM] at h
      have := congrArg (Multiset.count G.b) (h.symm.trans G.hx)
      rw [Multiset.count_cons_self, Multiset.count_cons_self,
        Multiset.count_cons_of_ne (Ne.symm G.hab), Multiset.count_cons_self] at this
      exact Multiset.count_pos.mp (by omega)
    rw [σc d hdM]
    exact hMd d (memb d (by rw [h]; simp) hdM) hda hdM
  have allp : ∀ c d R, x.blocks = c ::ₘ d ::ₘ R → AR x y Φ c d (σ c) (σ d) := by
    intro c d R h
    by_cases hcb : c = G.b
    · rw [hcb] at h ⊢; exact hb1 d R h
    by_cases hdb : d = G.b
    · rw [hdb] at h ⊢
      exact (hb1 c R (by rw [h, Multiset.cons_swap])).swl.swr
    rw [σc c hcb, σc d hdb]
    have hcX := memb c (by rw [h]; exact Multiset.mem_cons_self _ _) hcb
    have hdX := memb d (by rw [h]; simp) hdb
    by_cases hcda : c = G.a ∧ d = G.a
    · rw [hcda.1, hcda.2, hpa]
      exact G.A6 h1 hmax haX hpa hpq hMd hMM
    obtain ⟨Z, hZ⟩ : ∃ Z, G.X = c ::ₘ d ::ₘ Z := by
      by_cases hcd : c = d
      · rw [hcd] at h ⊢
        have hda : d ≠ G.a := fun e => hcda ⟨hcd.trans e, e⟩
        exact G.loopX hda hdb h
      · exact G.pairX hcX hdX hcd
    exact G.A_pairX h1 hmax haX hpa hpq hq hMd hMM hZ hcb hdb
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [G.hx, Multiset.map_cons, Multiset.map_cons, σb, σc G.a G.hab, hpa, G.hy, ← hY]
    congr 2
    exact Multiset.map_congr rfl σX
  · intro u hu v hv huv
    by_cases hub : u = G.b <;> by_cases hvb : v = G.b
    · rw [hub, hvb]
    · rw [hub, σb, σc v hvb] at huv; exact absurd huv.symm (hq v (memb v hv hvb) hvb)
    · rw [hvb, σb, σc u hub] at huv; exact absurd huv (hq u (memb u hu hub) hub)
    · rw [σc u hub, σc v hvb] at huv; exact G.injX (memb u hu hub) (memb v hv hvb) huv
  · intro e c d he
    obtain ⟨R, hR, -⟩ := id he
    obtain ⟨E, i, j⟩ := allp c d R hR
    have : E = e := Subtype.ext (i.eq he)
    rw [← this]; exact j

include h1 hmax haX in
theorem caseA' (hpa : G.π G.a = G.p) {d1 d2 : Multiset α} (m1 : d1 ∈ G.X) (m2 : d2 ∈ G.X)
    (n12 : d1 ≠ d2) (a1 : d1 ≠ G.a) (a2 : d2 ≠ G.a) (b1 : d1 ≠ G.b) (s1 : G.a + d1 ≠ G.b)
    (s2 : G.a + d2 ≠ G.b)
    (hr3 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ G.a ∧ d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  by_cases hMX : G.b ∈ G.X
  · have hMq := G.A_Mq h1 hmax haX hpa hMX m1 a1 b1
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
  · have hpq := G.A_loop h1 hmax haX hpa hMX m1 m2 n12 a1 a2 s1 s2
    have hqX := G.A_qX h1 hmax haX hpa hMX hpq hr3
    exact G.caseA_fin h1 hmax haX hpa hpq (fun c hc _ => hqX c hc)
      (fun d hd hda _ => G.A4 h1 hmax haX hpa hMX hpq hqX d hd hda) (fun h => absurd h hMX)
      (fun h => absurd h hMX)

include h1 hmax haX in
/-- **Case A.** -/
theorem caseA {d1 d2 : Multiset α} (m1 : d1 ∈ G.X) (m2 : d2 ∈ G.X)
    (n12 : d1 ≠ d2) (a1 : d1 ≠ G.a) (a2 : d2 ≠ G.a) (b1 : d1 ≠ G.b) (s1 : G.a + d1 ≠ G.b)
    (s2 : G.a + d2 ≠ G.b)
    (hr3 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ G.a ∧ d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  rcases G.A3 h1 haX m1 a1 b1 s1 with hpa | hqa
  · exact G.caseA' h1 hmax haX hpa m1 m2 n12 a1 a2 b1 s1 s2 hr3
  · exact G.swap.caseA' (show G.π (G.a + G.b) = G.q + G.p by rw [h1, add_comm]) hmax haX hqa
      m1 m2 n12 a1 a2 b1 s1 s2 hr3

end caseA

end GS

end multiA4

end OMA.S_oeis_a369713
