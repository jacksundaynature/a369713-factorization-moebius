# Referee report on ANS-351 (R1: mark-preserving rank-four isomorphisms lift)

Referee: Anthropic Claude (independent instance), 2026-12-23/24 JST.
Object: [`ANS-351-codex-R1.md`](ANS-351-codex-R1.md), against
`papers/general-intervals/paper.md` v25, `lifting.md`, `branch.md`, `tw.md`, [P5] = `papers/intervals/paper.md`,
and the companion answers ANS-349 / ANS-350 (frozen copies; not refereed here).
Own programs (written from the definitions; no Codex script was read or reused) are in [`v26/rank4-lifting/`](../scripts/general-intervals/v26/rank4-lifting/).

## 0. Verdict

**R1 is correct.** The argument of ANS-351 proves it, with the minor gaps listed below, all of which
are repairable in a few lines; I give the repairs. I found no wrong step. The independent
computations agree with every numerical and structural claim I could test (Section 10).

The final dependency claim (Section 9 of ANS-351) is correct **conditionally**: Theorem 9.84 follows from
hand arguments plus [P5] provided (i) ANS-349 and ANS-350 are correct (they supply R2, R3, R4 and the
exceptional-class tables), and (ii) the rank-*three* half of the base case — "every mark-preserving
isomorphism of rank-three intervals lifts" — is supplied by hand. Item (ii) is used silently in
Section 1 of ANS-351 (to get α⁻), in `lifting.md` Corollary 2 (base `1 ≤ r ≤ 4` cites Proposition 9.43,
which is computer-assisted also in ranks ≤ 3) and in the rank-three part of `branch.md` §2. It is
not proved in ANS-349/350/351 nor in the paper (Theorem 9.27 does not mention lifts). It has a short
hand proof from Theorems 9.13 and 9.27, given in G1 below.

| Section of ANS-351 | Verdict |
|---|---|
| 1 Statement, reduction to (2) | CORRECT, modulo G1 (rank-three lifting needed for α⁻) |
| 2.1 one output | CORRECT |
| 2.2 one atom | CORRECT |
| 3 (exhaustion of T1–T7 as the needed small families) | CORRECT (exhaustion is effectively done in §4; see note N1) |
| 3.1 extra realizations | CORRECT (checked numerically to values ≤ 10) |
| 3.2 boundary table and its hand exhaustion | CORRECT; table recomputed exactly (20 rows, 42 embeddings); G2 (citation) |
| 3.3 unique realization | CORRECT; G3 (row T1-4 needs one sentence) |
| 3.4 marked T3 | CORRECT (does not even need mark preservation beyond the existence of α⁻) |
| 4 formal completion via Γ | CORRECT |
| 5 rank-four obstruction lemma | statement CORRECT (verified exhaustively in a range); proof is a terse sketch: G4 |
| 6 completion is a realization | CORRECT |
| 7 conclusion | CORRECT |
| 8 computational cross-checks | reproduced (boundary counts 42 / 20) |
| 9 dependency status | CORRECT conditionally on ANS-349/350 and G1; see Section 9 below |

## 1. Section 1 (setting)

The reduction is Theorem 9.41(3): α⁻ exists by uniqueness and gluing of lifts once the restriction of β to
every coatom lifts. Coatoms of a rank-four interval have rank three, so this needs the rank-three
statement "mark-preserving ⇒ lifts". ANS-351 lists "the hand rank-three classification and its marked Δ
model" as a retained input; but no written hand proof of rank-three lifting exists in the sources (Prop. 9.43
is computer-assisted in all ranks ≤ 4; Theorem 9.27 classifies intervals and fibres only). See **G1**.

The use of "lower covers in U" (∂F as a set) and of P5 Lemma 3.1/3.2/3.3(iv) is as in `lifting.md`; fine.

## 2. Sections 2.1 and 2.2

2.1: correct. If |y|=1 then |W|=5 and the top is ⟨W⟩; if |y'|≥2 the top of P' is non-simple, Theorem 4.1
(n=5, R3 of ANS-350) gives W=a⁴b, top ⟨uu,uuuv⟩ and value-injectivity of both sides, so both have one
realization, both boundaries are the whole rank-three layers by (U) of `lifting.md`, and α⁻ preserves rank.

2.2: correct. One atom below R forces every member to be a power of one square or every member to be one
pair g; the uniqueness argument for g=ab is complete (a^u b^v with u,v≥1 forces u=v=1; a^k forces b=(k−1)a,
excluded by distinctness or sum-freeness of a^{k−1}). One atom is an interval invariant (atoms ↔ pairs in M,
Lemma 2.5), so both diagrams equal their intervals. Checked numerically (Section 10, `check31.py`).

## 3. Section 3 (T1–T7)

**N1 (exhaustion of the seven families).** Section 3 asserts that T1–T7 are "the only other normal rank-four
families needed". The real exhaustion is in Section 4: a normal family not settled in §2 either has a
disconnected Γ (Lemma A applies) or is one of T1–T7. I rechecked that enumeration (my Section 4 below); it is
complete. Fine, but Section 3 should point forward to Section 4 for this.

**3.1.** All seven checks are right; also checked numerically for values ≤ 10 (Section 10).
(For T2 I first suspected an omitted alternative b=2a; it would need the one-element class {b}, which
cannot occur by (F1). The text is complete; it could say explicitly that classes have at least two entries.)

**3.2.** The table is correct: my `boundary.py` enumerates all order isomorphisms of the proper ideal of each
Tᵢ onto down-closed subsets of U (atoms may take new colours; above rank one no new colour can occur, since
every colour of z lies in an atom below z), and finds exactly the 20 boundary classes of the table with
exactly the displayed candidate columns and asterisks, and 4, 2, 2, 4, 12, 8, 10 (total 42) embeddings in the
canonical numbering of new colours — the same counts as in ANS-351 §8. The hand exhaustion arguments are
right; I checked in particular "every upper cover of a simple aab has ≥3 lower covers" (⟨aaab⟩:3, ⟨aabb⟩:4,
⟨aabc⟩:5, {aab,m}:3) and the T6/T7 twin-exchange argument.
*G2 (citation):* "By [P5, Lemma 6.2] its image and all its simple divisors have simple images, **induced by a
colour bijection**". The colour-bijection part is in the *proof* of Lemma 6.2 (via [P4, Theorem 1.1(a)]), not
its statement; and Lemma 6.2 is stated for normal forms, but [P5] itself remarks (proof of Cor. after 6.11)
that the proof does not use normality. Cite accordingly. The same applies in §3.4 and §4 (quartets).

**3.3.** Correct. Since D₃=∂Tᵢ by (U), D'₃=B, every target realization is a candidate and the boundaries must
cover B. *G3:* in row T1-4 the only candidate is the **simple** family [aaaab]; after §2.1 we have |y'|≥2, so a
target realization has ≥2 members (F1) and this row is impossible as well (or: it is the |y'|=1 case already
treated). The text's "in each remaining row there is one full candidate" silently includes this row; add the
sentence. The content argument a⁶ ≠ a⁵b for the extra candidate [aaa,aaa] in rows T1-1, T4-3 is right.

**3.4.** Correct. The point is that α⁻ is defined on ⟨aaa⟩∈D (below [aaaa,bc]); in the Δ diagram the cube is
the only rank-two family with one atom, so any order isomorphism sends ⟨aaa⟩ to the cube on the image of aa,
i.e. to ⟨aaa⟩ after the renaming; then [aa,aa]↦⟨aaa⟩ contradicts injectivity. Mark preservation is used only
through the existence of α⁻. (The other realization [aaaa,bc] has N=[aa,aaa,bc]; Γ is disconnected: the pair
bc can only be E1-adjacent to aa, and then aa would have two neighbours, excluded by Lemma M.)

## 4. Section 4 (formal completion)

Correct. I checked each step.

- Lemma A, Lemma A′ and Lemmas M, T, D, V, S only use elements of rank ≤ 3 strictly below R, so they hold for
  r=4 unchanged (the stated hypothesis r≥5 in `lifting.md` is not used in their proofs). Lemmas L, P2, P3
  and the neighbour count of `lifting.md` §4.4–4.5 (where it invokes them) use (C2)–(C4) on rank-four families
  *strictly below* R and therefore do **not** transfer; ANS-351 correctly avoids them: it uses only (C1),
  which is stated for proper parts, and replaces (C3) for {aab,aa,ab} by a direct argument.
- Four pairs: M, T, D make each vertex have ≤1 neighbour (E3 impossible); a matching on 4 vertices is
  disconnected. ✓
- Triple + two pairs: pair vertices have ≤1 neighbour (M, T, D; E3 only with T=aaa, then both pairs aa:
  one-atom case). abc: no E1 (Lemma S), no E2 (its atoms have non-square images since ⟨abc⟩↦⟨uvw⟩, the only
  rank-two element of U with three atoms), no E3. aab: the proof of Lemma W uses normal-form rule (2), Lemma M
  and Lemma V (rank 3) only; E2 partners of aab are the pair members aa or ab, adjacent to aab. The
  replacement of (C3): if {aa,aa} and {ab,ab} are both bad, γ(aa)=u², γ(ab)=v² with u≠v, and the distinct
  elements ⟨aab⟩ and {aa,ab} both map to rank-two elements with atom set {u²,v²}, of which {u²,v²} is the only
  one. ✓ (nice; this is exactly what is needed at R itself, where (C3) of `lifting.md` was a computation).
- Quartet + pair: (C1) (hand, ANS-350 §4.2, stated for the proper part, so applicable at R) kills E1;
  E2 needs a square pair inside Q with square image (colour bijection, G2); E3 needs aaa⊂Q. Normality forces
  the pair to be aa when Q∈{aaaa,aaab}. Result: one-atom, T1, T2, T3. ✓
- Two triples: abc has no edges; normality (rule (1) for aaa, rule (2) for aab) leaves exactly the five listed
  families (I enumerated the shapes ccd adjacent to aab: aab, aac, abb). ✓
- Pattern list 4+2, 3+3, 3+2+2, 2+2+2+2 is complete; R≠N(R) with N(R)=Tᵢ forces R simple ([aaaab]) since each
  normalization step adds one member. ✓

## 5. Section 5 (rank-four obstruction lemma)

The **statement** is correct: my `obstruct.py` lists, for every reduced sum-free rank-four presentation with
integer values ≤ N, every non-simple rank-four formal family F with ∂F⊆D, F∉D, and classifies it; there is no
unclassified F, and in every instance of Cases III, IV, IV-with-e the realizations (13), (14), (15) exist
(Section 10). It is also consistent with Lemma N specialised to r=4 (N1–N3, N5, N6 → I; N4 → II; N7, N8 → III;
N9 → IV; N10 → IV with e).

**G4 (proof is a sketch).** Several branches are only indicated:
- C⊄V: the case "excess of c at least 2" is not mentioned. It is harmless: then every lower cover must remove
  ≥2 copies of c, so there are no triples and all pairs are cc — Case I. Add this.
- C⊄V, E={e}: "comparisons after deleting two different pair types force e=c" and "comparison with a split
  cube gives precisely cx and x+e=2c" — the comparisons should be written.
- C⊄V, E=∅: "two types together with a cube are excluded by the cube-split comparison". I checked
  F=[ccc,cx,cy] (x≠y, V=c⁴xy) by hand: the completions of [ccc,cx] give s∈{{3c+y,c+x},{3c,c+x+y}}, those of
  [ccc,cy] give s∈{{3c+x,c+y},{3c,c+x+y}}, those of [cc,cx,cy] give s∈{{3c+x,c+y},{3c+y,c+x},{2c,2c+x+y}}.
  A common value is either s={3c,c+x+y} with c=x+y (then xy∈M has sum c∈V), or s={3c+y,c+x}={3c,c+x+y}
  with x=2c (then cc∈M has sum x∈V), or the symmetric one with y=2c; all contradict sum-freeness.
  The case [ccc,cc,cx] is analogous. The sketch is right but should be expanded.
- C⊊V: the final "constant and nonconstant triples cannot mix in (16)" should show the two-line comparison.
None of these is a mathematical gap that I could not close; they are presentation gaps.

## 6. Section 6 (membership)

Correct; I rechecked every case.
- F simple ⇒ Theorem 4.1 (applied to ↓R⊂U, realised by generic values; or directly [P5, Theorem 4.1]) ⇒
  R=[uu,uuuv]=T1, settled.
- Case II: gluing N(R)→N(F)=F (P5 Thm 1.1) gives two (2,1) triples and no pair; normalization creates pairs, so
  R=N(R)=T5.
- Case III/IV without e: ↓F is a product of two chains; N(R)=h₁^{n₁}h₂^{n₂}; inverse rule (2) impossible,
  inverse rule (1) only u³ for a length-two factor (u³v³ allowed). For lengths (1,3) the unique cover of
  [g₁,g₂] (δ=4, so a pair must be added) that also covers [g₂,g₂] is [g₁,g₂,g₂]≤R. For (2,2) the case analysis
  (A=g₁² or p³; unused content 4 or 3; adjoining a value) is complete; the residual case g₁=ux,
  H=[ux,u²x], W=u⁵x², y={u+x,u+x,3u} is killed correctly by (F2) and the sums.
- Case IV with e: any lift of the Δ diagram sends the cube to the cube and the mark to the mark (both are
  defined by the diagram), so the outer atom cx goes to pv or pw; the factor of ccc is a cube, the other factor
  has the non-square atom pv, so R=[ppp,pv,pv], W=p⁵v² lacks w although vw is an atom of D. ✓
  ("Because β⁻¹ preserves marks" is only needed for the existence of α⁻¹.)
- The colours of F are values of W' because every colour of F occurs in some lower cover (implicit; say it).

## 7. Section 7

Correct: realizations are non-simple (|y|≥2), so distinct realizations have distinct boundaries (P5 Lemma 3.2);
injective maps between finite collections in both directions give equality, and Theorem 9.41(3) extends α⁻.

## 8. G1: rank-three lifting by hand (repair)

Claim: every mark-preserving isomorphism β of reduced sum-free rank-three intervals lifts.
By Theorem 9.27(1) proper fibres are singletons, so α⁻=q'⁻¹βq exists and one has to show that β maps the
collection of realization boundaries onto the other. The number ρ of realizations is an invariant (9.27(3)).
If ρ=1 on both sides, (U) suffices. If ρ=2, the pair is the two-B₃ interval of 9.27(2) or one of the types
A–E of Theorem 9.13.
- Two copies of B₃: the boundaries are the two sets of three coatoms, and two coatoms share an atom iff they lie
  in the same copy; β preserves this.
- Types A, B, C: every automorphism is induced by a local gluing (table of 9.13: 8/8, 2/2, 2/2), hence lifts;
  isomorphisms between different presentations of one type are local gluings composed with automorphisms
  (Conjecture 7.1 holds there by 9.13).
- Type E (W=a²b²c, 2a=b+c, realizations {aa,bbc}, {bc,aab}): the five coatoms are the edges of K₄ minus one
  edge on the atoms {aa,bb,bc,ab} (missing bb–ab), and the two boundaries are the two triangles
  {aa,bb,bc} and {aa,bc,ab}; the four automorphisms of this graph permute the two triangles. So all four
  automorphisms lift.
- Type D = Δ: ∂A={⟨ccc⟩,[cc,xe]}, ∂B={⟨cxe⟩,[cc,cx],[cc,ce],[cc,xe]}; an automorphism fixing the mark xe fixes
  both sets.
This closes G1 (computationally confirmed: Section 10).

## 9. Dependency claim (ANS-351 §9)

I searched `paper.md`, `branch.md`, `lifting.md`, `tw.md` (and `squarefree.md`, `moves.md`) for every use of
Theorem 9.30, Propositions 9.31/9.32/9.43, Theorem 9.51(b), Proposition 9.60, the 8,144-type list and the
rank-four census. Uses inside the proof chain of Theorem 9.84:

| place | what is used | replacement |
|---|---|---|
| `lifting.md` Cor. 2 (line 297), base 1≤r≤4 | Prop. 9.43 | rank ≤3: G1 (hand); rank 4: **R1 (this answer)** |
| `lifting.md` Thm B / Thm C | Theorem 4.1 (n=4,5,6), (C1)–(C4) | R3, R4 (ANS-350) |
| paper Thm 9.51(b) proof | Thm 9.30 + Prop. 9.32 (local gluing), Prop. 9.43 | R2 (ANS-350): outside C₁–C₅ marks are preserved |
| definition of "protected" (b) | "not one of the five classes of Prop. 9.43" | R1+R2 give "outside C₁–C₅ ⇒ all automorphisms lift"; ANS-349 models give a non-lifting automorphism in each Cᵢ |
| Prop. 9.60 proof | Thm 9.30 | ANS-349 §§2–6 |
| `branch.md` §2 (lines 23, 43–47) | Prop. 9.43; Thm 9.30 + Prop. 9.32 to move to a fixed representative | outside the six classes: R2+R1 directly (no κ needed); six classes: ANS-349 §7 (incl. 7.4 arbitrary presentations) |
| Thm 9.64 | C₅ finite statement | ANS-349 §8 |
| Thm 9.61, 9.45, 9.54, Prop. 9.40's rank-five remark, moves.md, Thm 9.46, Cor. 9.47 | census | not in the chain of 9.84 |

`tw.md` and `squarefree.md` use no rank-four computation (only [P5] results and Theorem 9.51 as a statement
about the interval). I found no further silent use of Prop. 9.43 or of the census.
Hence: **Theorem 9.84 follows from hand arguments plus [P5] (with its own internal computations), provided
ANS-349 and ANS-350 are correct and G1 is added.** The paper must also update the dependency table after
Theorem 9.84, Remark 9.89(b), the "Status" lines of `lifting.md`/`branch.md`, and replace the definition of
"protected (b)" by the intrinsic statement above.

## 10. Independent computations

All programs in [`v26/rank4-lifting/`](../scripts/general-intervals/v26/rank4-lifting/), written from the definitions of paper §1 and [P5] (packing model):
`core.py` (presentations, D, P, lower covers in U, isomorphism enumeration, lift by fibre-wise backtracking —
not relying on Theorem 9.41(1) —, marks defined from the diagram as in Prop. 9.43).

1. `sanity.py`: Δ, C₁–C₅ give |P|=11,22,32,28,20,17, |D|=12,24,36,32,22,19, automorphisms 6,6,4,2,2,6, lifting
   ones 2,2,2,1,1,2, and "lifts ⇔ preserves the mark" on every automorphism — as in Prop. 9.43 / `branch.md`.
2. `r1test.py N` (R1 directly): all reduced sum-free rank-four presentations with integer values in [1,N],
   gcd 1, 5–8 blocks; grouped into interval isomorphism classes; for each class a non-value-injective reference
   X₀ and **all** isomorphisms X₀→X for every member X (no truncation occurred). This covers all isomorphisms
   X→Y (if β:X→Y preserves marks and κ:X₀→X lifts, then βκ preserves marks, lifts by the test, so β lifts).


   | N | presentations (not value-injective) | interval classes (with a non-VI member) | isomorphisms tested | preserve marks = lift | R1 failures |
   |---|---|---|---|---|---|
   | 8 | 56,533 (4,375) | 145 | 72,101 | 71,471 | 0 |
   | 9 | 136,695 (10,246) | 153 | 258,672 | 257,550 | 0 |
   | 10 | 294,067 (20,900) | 158 (119) | 671,770 | 669,890 | 0 |
   | 11 | 615,739 (41,135) | 160 (121) | 1,543,125 | 1,539,913 | 0 |
   | 12 | 1,186,900 (74,623) | 162 (122) | 3,219,260 | 3,214,704 | 0 |

   In every run the set of isomorphisms that preserve the marks equals the set of those that lift (so also no
   failure of the converse), every member has a lifting isomorphism from its reference, and no enumeration was
   truncated. The class counts 145, 153, 162 coincide with the census counts reported in the paper for values
   ≤ 8, ≤ 9 (153 of 163), ≤ 12 (162). The one class not reached, ({1,4,6,11,13,16},{17,34}) with three
   realizations, was tested separately: 48 automorphisms, all lift, no Δ elements.
3. Rank three (`RANK=3 r1test.py 12`): 69,598 presentations (1,337 not value-injective), 15 classes, 30,316
   isomorphisms; lifts ⇔ preserves marks in every case (supports G1).
4. `boundary.py`: the boundary table of §3.2 recomputed exactly (20 rows, 42 embeddings, candidate columns and
   asterisks identical).
5. `obstruct.py N` (Section 5 lemma): for N=7, 1,344 obstructing families (Case I 932, II 33, III 333, IV 32,
   IV-with-e 14); for N=10, 4,416 (I 3,238, II 61, III 1,029, IV 60, IV-with-e 28). No unclassified family; the
   realizations (13), (14), (15) exist in every instance of Cases III, IV.
6. `check31.py 10` (Sections 2.2, 3.1): realizations of shapes T1,…,T7 occur 60, 60, 237, 60, 61, 252, 30 times;
   each is the only realization except exactly 14 presentations of shape T3 with the second realization
   [aaaa,bc] as in (5); the 36 one-atom realizations are unique and value-injective. No violation.

Ranges are bounded and integer-valued; they corroborate, they do not replace the proof.

## 11. Addendum (after the review of ANS-350 by another Claude instance, [`review350.md`](ANS-350-claude-review.md))

**(1) ANS-350 §3.7 (Theorem 4.1, n=6) is wrong as written (source U(T) not value-injective).** ANS-351 itself
uses Theorem 4.1 only for n=5 (|T|=|W|=5): in §2.1 (|y|=1, rank four) and in §6 (simple completion F=⟨T⟩,
|T|=5). In both places only the *shape* conclusion (T=a⁴b, Z=⟨uu,uuuv⟩) is used; §2.1 proves the uniqueness of
the target realization by its own argument, and the source U(a⁴b) is value-injective anyway (one b; a coincidence
would force b=ja with 1≤j≤4, excluded by distinctness or by sum-freeness of a^j). The quartet arguments use
[P5, Lemma 6.2], i.e. [P5]'s own Theorem 4.1, not P6's. So **ANS-351 does not depend on §3.7.** The n=6 case
enters the chain of Theorem 9.84 only through `lifting.md` (Theorem B, |y|=1 with |W|≥6, and Theorem 4.1 for
n≥7 by induction), i.e. through R3; that is covered by that instance's repair (Section C of review350.md), which I
have not refereed.

**(2) Is the rank-three lifting input really hand?** Yes, with the following sources (my G1, Section 8):
- ρ=1: (U) only. ρ is an interval invariant (Theorem 9.27(3), hand).
- three-pair class (9.27(2), hand): two coatoms share an atom iff they lie in the same B₃ copy, so every
  isomorphism maps boundaries to boundaries; isomorphic presentations are related by a local gluing (9.27(4),
  Theorem 9.9).
- types A, B/C, D, E (Theorem 9.13): the automorphism groups and their local-gluing subgroups are **proved by
  hand** in [A3] = `reviews/ANS-273-codex-beyond-pairs.md` (table line 12 "PROVED"; proofs lines 310–334:
  incidence-degree arguments for A, B, C; S₃ for D; K₄ minus an edge for E), and [A3] (line 291/334) shows by
  hand that every isomorphism between two such intervals is a local gluing composed with an automorphism.
  Local gluings lift (proof of Theorem 2.3). A, B, C: all automorphisms are local gluings. E: the two boundaries
  are the two triangles of K₄−e, permuted by all four automorphisms (my Section 8). D=Δ: an automorphism fixing
  the mark fixes ∂A and ∂B.
No input from Proposition 9.43, the rank-four census or ANS-349's models is needed for this. The rank-three
computation of Section 10 (15 classes, 30,316 isomorphisms) agrees. This should be written into the paper (or
ANS-351 §1) as a lemma, since the current text points to Proposition 9.43.
