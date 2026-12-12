# ANS-163 (Claude, a separate instance): referee of ANS-161 (Codex), triple intervals only

Written 2026-12-12 15:25 JST (from `date`). No Lean. Runs were done one process at a time.


**Refereed version:** ANS-161 (`reviews/ANS-161-codex-b3-round2.md`), sha256
e4b65fe0fa0b2a3922646a02a41134892bbee51f56d6aaa3bf6f1af621664029 (715 lines). This is the version published here.

**Scope:** §1–§5 only (triple intervals). Not refereed: §6 (Q_{k,2} certificates) and all statements on Lemmas 2 and
3. No triple-interval step depends on them.

## Verdicts
| item | location | verdict |
|---|---|---|
| (i) boundary recursions (§3 T, R; §4 rows 1–7; (21) for p = 1) | §3.1–3.2, §4.1–4.4, §5.1 | **ACCEPT, with one MINOR error** in the §4.1 exception table (conclusion unaffected) |
| (ii) "complement contractible ⇒ wedge", and L(u^+) ≃ ΣL(u) | §2.2–2.4, (5)–(8) | **ACCEPT** |
| (iii) well-foundedness and base cases | §5.1, §4 (p ≥ 2), (20), (21), two 1s | **ACCEPT** |
| (iv) sphere counts against my prover | (23), (25) | **ACCEPT**: 2240/2240 equal for a ≤ 40 |
| (v) integral basis indexed by labelled paths | §5.2–5.4 | **ACCEPT**: it is proved to be a basis, not only counted |

Consequence: **Lemma 1 holds as a homotopy statement, proved by hand. Every L(p,q,r) ≃ ⋁_{β} S^{a−2}, with an explicit
Z-basis.**
- The inputs are ANS-150 §A (Theorem A), ANS-154 §3 (the generic step (1)) and the repeated-(1,1) contraction. All of
  them were refereed earlier: ANS-152, ANS-156, and ANS-150 Step 5, for which ANS-158 §2 is the same argument.
- This removes code from the trust base of Lemma 1. Its homology statement (ANS-154 §4) is now also a corollary of a
  by-hand proof.

## (ii) Tools, §2
**(5)–(6), flag closure after deleting coatoms M.**
- For flagless x ∈ P ∖ W_M, x ∉ W gives x^+ ∈ L(t), and x not underlying a removed u^+ gives x^+ ∉ M. So h(x) ∈ P.
- h is extensive and monotone, by the same cases as ANS-150 A.3.
- Its image has the minimum {(2,0)}, so K is contractible.
- The claimed upper-set property is also correct:
  - if w^+ ≥ u with u^+ ∈ M, then u^+ ≤ w^+, and u^+ is a coatom, so w^+ = u^+;
  - if a flagless y ≥ u had y^+ ∈ P, then u^+ < y^+ < t, which is impossible.

**(7).** This is the standard collapse of a contractible subcomplex. The m are coatoms, hence an antichain of maximal
elements.

**(8).**
- Every flagless x < u^+ satisfies x ≤ u and x^+ ≤ u^+: the pair of u^+ is formed from singletons of x. So adding a
  flag is a closure on L(u^+) ∖ {u}.
- u is maximal in L(u^+), with link L(u). Hence L(u^+) ≃ ΣL(u). Correct.

## (i) The recursions, re-derived by hand
**(4) and (14).**
- The W-candidates are the t−d, d ∈ {0,1}^3. This is complete: a sorted gain ≥ 2 forces x^+ < t.
- The flagged coatoms are exactly sort(t − 2e_i)^+: a flagged coatom has total deficit 2 with a slot gaining 2, so the
  other slots gain 0.
- I recomputed both, with all candidates tested against (2):
  - W(p,q,q) = {A,B,C,D,E} of (11) for q ≥ p+2;
  - W(p,q,q+1) of (12);
  - W(p,p+1,p+2) = {A,E,B,C}, and its use as W(B) in §4.3;
  - W(v) for the two v of §4.1.

**§3 T(p,q).**
- E < D < A, and the up-sets of E and D in W are {D,A} and {A}, since B and C are removed.
- The link of A is L(p−1,q,q) ∖ {D,E}. D and E are the "B, C" of (p−1,q,q), and B, C are not below A.
- So the link is T(p−1,q) with q ≥ (p−1)+2.
- Base p = 0: W = {B,C}.

**§3 R(p,q).**
- The up-sets of D and E are {A}. C = (p,q,q) is not above D (q+1 > q), and B is not above E.
- The link of A is R(p−1,q). B, C and u^+ are not below A.

**§4.1, rows 3, 4 and 7.**
- M consists of all flagged coatoms (checked against (14)).
- "Every remaining element lies below a flagless coatom" is correct. If the deficit is ≥ 3, lower a slot with
  positive deficit other than the gain-2 slot, or the gain-2 slot itself when it carries all the deficit. The gain ≥ 2
  survives, and t − e_j is admissible because all entries are ≥ 2.
- The intersection has maximum v:
  - flagless common lower bounds are ≤ v, the coordinatewise minimum;
  - a flagged common lower bound x^+ with x ∉ W(v) ∪ {v} is ≤ v;
  - each x ∈ W(v) ∪ {v} fails to lie below c or below d.
- **MINOR error (§4.1 table, row v = (p−1,p,p+1)).** (p−1,p,p) is listed under "flags fail to lie below d", but
  (p−1,p,p)^+ ≤ d = (p,p,p+1): put p−1 into the slot p+1 (gain 2), and p, p into p, p.
  - Checked by the model order for p = 2..6.
  - It fails to lie below c = (p−1,p+1,p+1): there p−1 can only go to the slot p−1, and both p go to p+1 with gain 1.
  - So the entry belongs in the c column. The conclusion "none is a common lower bound" is unaffected.
  - Fix: move (p−1,p,p) to the c column.
  - The other entries, and the whole row v = (p−1,p,p), are correct. I enumerated W(v) by hand, and it equals the
    union of the listed entries in both rows.

**§4.2 (row 6, q = p+1, r = q+1).**
- W(t) = {A,E,B,C}.
- W_M = {A,E,u}. The up-sets of E and u are both {A}: C is removed, B is not above E, and only u^+ is above u among
  flagged elements.
- The link of A is L(A) ∖ {u,E} = R(p−1,p+1). u^+, B and C are not below A.
- Row 5 is R(p,q) by definition.

**§4.3 (row 2, q = p+2).**
- The beat deletions (17) are valid in the stated order:
  - D under B (C is not above D);
  - E under C, where the up-set is {C,B} with minimum C;
  - u under B;
  - C under B.
- The link of B is L(B) ∖ W(B). W(B) = {D,E,u,C}, since B = (p,p+1,p+2) is the row-6 shape. u^+ is not below B.

**§4.4 (row 1, q ≥ p+3).**
- The deletions (18) are valid:
  - u under B;
  - C under B;
  - E under D, where the up-set is {D,A,B} with minimum D.
- P2 ∖ {B}: D beats under A, and the link of A is T(p−1,q).
- The link of B in P2 is L(p,q−1,q) ∖ {u,C,E}. u and C are the "B, C" of (p,q−1,q), so this is R(p,q−1) ∖ {E}.
- E ∈ W(p,q−1,q) has up-set {D} inside R(p,q−1). Hence the link is contractible.

**§5.1 (21) (p = 1).**
- φ = "add a (1,1) block" is well defined: blue singletons are interchangeable, and so are red singletons.
- It is extensive and monotone. When y has a part 1 and x does not, y's (1,1) comes from singletons of x.
- φ(x) = t only for x = (0,q,r), which is removed.
- The image has minimum the mixed-pair atom. Correct.

**Numerical support (check161.py, my own code, a ≤ 16).** 100 checks, 0 failures:
- the coatom lists (14);
- M ⊆ coatoms;
- L(t) ∖ M acyclic over F_2 and F_1000003, for all rows;
- T and R acyclic;
- (21);
- the intersection maximum in rows 3, 4 and 7.

## (iii) Well-foundedness and bases
The cases are:
- two 1s: contractible;
- p = 0: (20) and Theorem A;
- p = 1: (21);
- r ≥ q+2: (1);
- p ≥ 2 and r ≤ q+1: the seven rows, which exhaust these cases.

Every child has a smaller a. The terminal L(0,1) = ∅ has H̃_{−1} = Z. The degree shifts are right: flagless children
of size a−1 with one Σ, and flagged children of size a−2 with Σ².

Admissibility edge cases hold for p = 2:
- (1,·,·) entries occur at most once;
- inadmissible entries are dropped consistently. For example, (1,1,3) is dropped in W(1,2,3).

T and R are only used with p−1 ≥ 0. The triples with q−1 = 1 cannot occur, because q ≥ p+2.

## (iv) Counts
I implemented β from the §4 table, (1), (20), (21) and Theorem A (check161.py (A)). It agrees with my independent
prover's ranks (the program of ANS-156, run to a ≤ 40) for all 2240 admissible triples with a ≤ 40. Example from §5.2:
β(2,3,4) = 3 + 2 + 3 = 8. The table in §5.2 for a ≤ 9 also matches.

## (v) The basis
This is a proof, not a count.
- Each step is an integral isomorphism ρ_M : H̃_d(L(t)) → ⊕_{m∈M} H̃_{d−1}(L(m)): H̃(L) ≅ H(L,K) because K is
  contractible, followed by excision onto the cones.
- For flagged m, compose with the residue isomorphism of (8). The steps (1) and (21) are the case |M| = 1.
- The b = 2 terminal uses residues at the coatoms of ANS-150 Claims 1–4. In the case j = i ≥ 2, the new choice
  M = {(i−2,i)^+} has complement with maximum (i−1,i), by the same deficit argument. That is correct and consistent
  with Claim 4.
- The composite is an isomorphism onto ⊕_{γ∈B(t)} Z, one copy of H̃_{−1}(L(0,1)) per path, so the preimages form a
  Z-basis.
- §5.4: the integral filling w exists because H̃_{d−1}(K) = 0, and it is unique because H̃_d(K) = 0 and dim K ≤ d.
  The chain-level construction is correct.

## Repairs needed
1. Only one: move (p−1,p,p) to the c column of the §4.1 table, in the row v = (p−1,p,p+1).
2. Cosmetic, optional: §2.2 should say that removed flagless coatoms are simply absent from W_M. As written this is
   implicit in "∖ M".

Files: check161.py, c161_out.txt (not part of this repository).

---

*Editorial note (added on publication; not part of the report; lines 1, 3, 4, 6, 7, 141 and 162 were neutralized: a process name, working folders, resource settings and a task reference).* Source version sha256 f694501f5589af322ac46bfb035c522f6f2c76e6a6c8f7257299ad0f7097db79 (162 lines). This referee report is by Claude, a separate instance from the author of ANS-161 (OpenAI Codex), and is **not refereed** itself; it is not a peer review. Its scope is ANS-161 §§1–5 only. The prover in (iv) is the referee program of ANS-156, published as `compute/b3_lemma1/referee/myprover.py`; its output file and `check161.py` are not part of this repository. "ANS-158 §2" (in the verdicts section) is not part of this repository. The erratum it asks for is recorded in `proofs/results_2026-12-12f.md` §5 and in the editorial note of the ANS-161 copy. No human has checked this report.
