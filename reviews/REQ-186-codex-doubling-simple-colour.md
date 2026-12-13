# REQ-186: from a simple colour to a double colour — structure of V_(μ,2) versus V_(μ,1,1)

Answer file: `ANS-186-codex-doubling-simple-colour.md`. Work folder: `research/codex/REQ-186` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Runs under ~15 minutes each, under 6 GB.
Do not fetch MathOverflow or Stack Exchange pages. Read first: `research/reviews/ANS-183-codex-simple-colour-topology.md`
(theorem: if some λ_i = 1 then Δ(V̄_λ) ≃ wedge of (n−1)!/Π_{j≠i}λ_j! spheres S^{n−3}; detachment map d; interval
decomposition (10)) and its referee report `ANS-184-…` (ESTABLISHED). Krstic's data: `research/claude/REQ-145/fetched/`
(TeX and `anc/homology/betti.json`, 254 shapes, read-only). Grep `research/public/a369713-factorization-moebius/README.md`
before claiming anything about two-colour shapes (much is already there: (a,2), (a,3), (4,4), (5,4), Betti tables).

## Question
V_(μ,2) is the quotient poset of V_(μ,1,1) by the involution τ swapping the two simple colours x, y. By ANS-183,
Δ(V̄_(μ,1,1)) is a wedge of top spheres with an explicit basis of critical chains (words in the multiset μ ∪ {y}:
merge blocks one at a time into the block of x). The shapes (4,2,2) and (2,2,2,2) have 2-torsion and (a,2) is clean.
Goal: understand Δ(V̄_(μ,2)) through this Z/2-quotient.

## Task
1. Precisely relate the three objects: Δ(V̄_(μ,1,1)), the quotient SPACE Δ(V̄_(μ,1,1))/τ, and the order complex of
   the quotient POSET Δ(V̄_(μ,2)). Give the comparison maps, where they fail to be isomorphisms (chains whose
   stabilizers differ), and compute all three (integral homology) for small μ: μ = (a) with a ≤ 6, (2,2), (3,2),
   (1,1,…), (2,1), (2,2,2)… as far as feasible.
2. The τ-action on top homology of Δ(V̄_(μ,1,1)) in the critical-chain basis: compute the representation (trace,
   (+1)/(−1) multiplicities). Compare (i) the dimension of τ-invariants / coinvariants, (ii) the rational top Betti
   number and μ-function of V_(μ,2), (iii) Krstic's data. Is there a transfer-type statement, an exact sequence, or
   a cofibre sequence that computes H̃_*(Δ(V̄_(μ,2));ℚ) or bounds it? Prove what holds; refute what does not with
   explicit small counterexamples.
3. A detachment-style argument for a double colour: with two indistinguishable marked elements x, x, the block(s)
   containing them; try the analogue of ANS-183 §2.2–2.4 (detach one x; detach both; the deleted subposet is no
   longer contractible — identify its homotopy type). Target: a PROVED recursive formula (cofibre sequence /
   long exact sequence) for Δ(V̄_(μ,2)) in terms of smaller posets, valid for all μ; test it against (a,2) (known
   closed form, see README) and against (4,2,2), (2,2,2,2), (2,2,2).
4. Deliver the strongest PROVED structural statement, plus exact computations supporting or refuting each
   conjectural one. If nothing general is provable, say precisely where the simple-colour argument breaks.

## Answer
English Markdown. Label PROVED (complete proof) / COMPUTER-ASSISTED (what is checked, range) / NUMERICAL (range) /
CONJECTURE / HEURISTIC. No novelty claim beyond "not found in the sources listed". State that you are an AI system
and that no human has checked the answer.
