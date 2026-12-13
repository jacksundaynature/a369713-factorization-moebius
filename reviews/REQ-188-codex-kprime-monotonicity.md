# REQ-188: Conjecture K′, negative half — propagation of global non-cleanness

Answer file: `ANS-188-codex-kprime-monotonicity.md`. Work folder: `research/codex/REQ-188` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Runs under ~15 minutes each, under 6 GB.
Do not fetch MathOverflow or Stack Exchange pages.

Read first (all in `research/reviews/`): `ANS-183-…` (simple colour ⇒ wedge; detachment), `ANS-185-…` (K′, coatom
attachment §4, failure of the uniform splitting §4.4, failure of the kernel route §4.5, the (a,4) family §5, the
exact remaining gap §6), `ANS-186-…` (double detachment sequence (24), transfer), `ANS-187-…` (referee; corrections).
Programs you may reuse: `research/codex/REQ-/` (authors of 185/186, mixed in one folder) and `research/codex/REQ-187/`.
Krstic's data: `research/claude/REQ-145/fetched/anc/homology/betti.json`. Two-colour facts already in
`research/public/a369713-factorization-moebius/README.md` (grep before re-deriving; in particular the row generating
functions and signs of ν(a,b)).

## Target
λ is *clean* if Δ(V̄_λ) has integral homology only in the top dimension n−3. K′: among shapes with ≥ 2 parts, all
parts ≥ 2, the clean ones are exactly (a,2), (a,3) and the three-part shapes ≤ (3,3,3). The "if" half is settled.
Prove the "only if" half, or as much of it as possible. By ANS-185 §6 it suffices to prove, for shapes with all
parts ≥ 2 and ≥ 2 parts:
 (M1) non-clean μ ⇒ non-clean μ + e_i (raise one multiplicity);
 (M2) non-clean μ ⇒ non-clean (μ, 2) (append a double colour);
together with the finite list of minimal non-clean shapes (determine it exactly: presumably (4,4), (4,2,2),
(2,2,2,2); check whether (5,4)-type rational obstructions are needed separately).

## Ideas to pursue (choose what works; do not just repeat the failed routes of ANS-185 §4.4–4.5)
1. Homology need not propagate in a FIXED codimension. Track instead a robust invariant: e.g. "H̃_j ≠ 0 for some
   j ≤ top−1 over some field F_p", or the Poincaré polynomial modulo (1+t)-multiples, or non-vanishing of a specific
   class under a retraction. Use the long exact sequences available: coatom attachment (ANS-185 (1)), double
   detachment (ANS-186 (24)), and the single-colour detachment cofibration for V_(μ,1) (clean) compared with
   V_(μ+e_i) via the quotient map V_(μ,1) → V_(μ+e_i) that identifies the simple colour with colour i.
2. Poset maps with a homological splitting: an order-preserving retraction V̄_λ → Q where Q is (a suspension/join of)
   V̄_μ, or a closure operator whose image is such; Quillen fibre lemma with fibres that are joins involving V̄_μ;
   an upper or lower interval / link argument upgraded from "bad link" (already proved: non-Cohen–Macaulay) to
   "bad global" by showing the bad class of the link survives in the ambient complex (e.g. it pairs nontrivially
   with an explicit cocycle, or the inclusion of the star is injective in homology in that degree).
3. Euler characteristic / Möbius sign obstruction, generalising the (a,4) proof: clean ⇒ (−1)^{n−1} μ(λ) ≥ 0 and
   equals the top Betti number; more sharply clean ⇒ top Betti number = |μ(λ)|, and a lower bound on the top Betti
   number by explicit independent cycles (as at a = 17, 18) exceeding |μ(λ)| proves non-cleanness. Find a
   systematic family of top cycles (e.g. from the critical chains of V_(μ,1) pushed to V_(μ+e_i), or boolean/comb
   cycles) whose count provably exceeds |μ(λ)| for all large shapes in a family: (a,b) for all b ≥ 4 and a ≥ b
   (two-parameter!), (a,2,2), (a,3,2), (2^k), … State exactly which families this settles.
4. Torsion route for the families where rational homology is clean-looking (if any): 2-torsion at (4,4), (4,2,2),
   (2,2,2,2) via the C_2 transfer of ANS-186.

## Deliverables
- Best case: PROVED (M1) and (M2) (possibly with COMPUTER-ASSISTED finite base cases), hence K′.
- Otherwise: PROVED non-cleanness for explicit infinite families beyond (a,4) — priority: all (a,b) with a ≥ b ≥ 4;
  then all shapes with three parts not ≤ (3,3,3); then all shapes with ≥ 4 parts — each with an exact statement of
  what is computer-assisted; and the precise remaining gap.
- Test every proposed lemma on exact small data BEFORE trying to prove it (all shapes with all parts ≥ 2, n ≤ 10,
  from the existing tables; extend to n = 11, 12 where feasible), and report counterexamples to natural-looking
  lemmas explicitly.

## Answer
English Markdown; summary table first. Label PROVED / COMPUTER-ASSISTED (what is checked, range) / NUMERICAL /
CONJECTURE / HEURISTIC. No novelty claim beyond "not found in the sources listed". State that you are an AI system
and that no human has checked the answer.
