# REQ-185: which multiset shapes give a wedge of top-dimensional spheres? Propagation of the obstructions

Answer file: `ANS-185-codex-clean-shapes-classification.md`. Work folder: `research/codex/REQ-185` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Runs under ~15 minutes each, under 6 GB.
Do not fetch MathOverflow or Stack Exchange pages. Read first: `research/reviews/ANS-183-codex-simple-colour-topology.md`
(theorem: if some λ_i = 1 then Δ(V̄_λ) ≃ wedge of (n−1)!/Π_{j≠i}λ_j! spheres S^{n−3}; detachment map d; interval
decomposition (10)) and its referee report `ANS-184-…` (ESTABLISHED). Krstic's data: `research/claude/REQ-145/fetched/`
(TeX and `anc/homology/betti.json`, 254 shapes, read-only). Grep `research/public/a369713-factorization-moebius/README.md`
before claiming anything about two-colour shapes (much is already there: (a,2), (a,3), (4,4), (5,4), Betti tables).

## Observation (from betti.json, tabulated by us; NUMERICAL)
Call λ *clean* if Δ(V̄_λ) has homology only in the top dimension n−3 and no torsion (at the six primes tested).
Among the 254 shapes: every shape with a part 1 is clean (now a theorem). Among shapes with all parts ≥ 2, the clean
ones are exactly: (a,2), (a,3) (a ≤ 16), and (2,2,2), (3,2,2), (3,3,2), (3,3,3). Non-clean: every (a,b) with b ≥ 4,
(4,2,2), (2,2,2,2), (5,2,2), (4,3,2), (3,2,2,2), (4,3,3), (4,4,4), (3,3,3,3), (2,2,2,2,2), … (all others computed).

## Conjecture (K)
For λ with all parts ≥ 2: λ is clean iff λ = (a,2), (a,3), or λ ≤ (3,3,3) with three parts.

## Task
1. Propagation (the main point). Find and PROVE a mechanism by which non-top homology (or torsion) of Δ(V̄_μ)
   forces non-top homology of Δ(V̄_λ) for larger λ (adding one element to an existing colour with all parts ≥ 2, or
   adding a new colour of multiplicity ≥ 2). Candidates: a retraction / closure-type poset map V̄_λ → (a subposet
   ≅ suspension or join involving V̄_μ) that splits in homology; a Mayer–Vietoris / attaching argument in the style of
   ANS-183 §2.4 where the deleted part is no longer contractible; explicit cycles (join or suspension of a certified
   cycle of (4,4), (5,4), (4,2,2), (2,2,2,2) with a sphere) together with a cocycle/pairing witness. Aim: a theorem
   "if μ is non-clean then so is λ" for an explicit infinite family of pairs, ideally enough to prove the "only if"
   half of (K) from finitely many base cases (list the base cases and certify them by exact integral computation).
   Beware: adding a colour of multiplicity 1 destroys the obstruction, so the mechanism must use all parts ≥ 2.
2. The "if" half: (a,2) and (a,3) for all a — report exactly what our repository already proves (top
   concentration? wedge?) and whether the four three-colour shapes are settled by finite computation (do it:
   integral homology, and if feasible a discrete Morse matching certifying the homotopy type).
3. Computation: your own exact integral homology for the base cases and for as many all-parts-≥2 shapes with
   n ≤ 10 as feasible; compare with betti.json; report any disagreement.
4. If propagation cannot be proved in general, give the sharpest proved partial result (e.g. all (a,b), b ≥ 4, a ≥ a_0;
   or all λ containing two parts ≥ 4) and the exact missing step.

## Answer
English Markdown. Label PROVED (complete proof) / COMPUTER-ASSISTED (what is checked, range) / NUMERICAL (range) /
CONJECTURE / HEURISTIC. No novelty claim beyond "not found in the sources listed". State that you are an AI system
and that no human has checked the answer.
