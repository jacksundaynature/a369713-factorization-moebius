# REQ-183: topology of the multiset partition poset when one colour has multiplicity 1

Answer file: `ANS-183-codex-simple-colour-topology.md`. Work folder: `research/codex/REQ-183` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Runs under ~15 minutes each, under 6 GB.
Do not fetch MathOverflow or Stack Exchange pages. arXiv, Zenodo, journal pages are fine.

## Setting
For a multiset shape λ = (λ_1, …, λ_r) (λ_i copies of colour i, n = Σλ_i), let V_λ be the poset of partitions of the
multiset into nonempty sub-multisets, ordered by refinement (equivalently: unordered factorizations of
N = Π p_i^{λ_i}, ordered by merging factors; equivalently the quotient Π_n / S_λ). V̄_λ is the proper part
(top = one block, bottom = all singletons removed), and Δ(V̄_λ) its order complex, of dimension n − 3.

Known (read these, they are the starting point):
- Babson–Hersh, arXiv:math/0311265 (discrete Morse functions from lexicographic orders): Question 1.1 asks whether
  Δ(V̄_λ) is always a wedge of spheres; they treat hook shapes (m, 1^k).
- Krstic 2026, Zenodo DOI 10.5281/zenodo.24662811 (a copy of the TeX and the data file is at
  `research/claude/REQ-145/fetched/`, read-only): negative answer for (4,4) and (5,4); a table of mod-p Betti numbers
  for 254 shapes. In that table EVERY computed shape with some λ_i = 1 (about 105 shapes, up to (6,6,1), (4,4,4,1),
  (7,4,1)) has homology only in the top dimension n − 3 at all six primes tested, while shapes such as (4,4), (4,2,2),
  (2,2,2,2) do not. This is stated there as an observation, not a theorem.
- Mirzavaziri–Yaqubi, arXiv:2611.18194: if some λ_i = 1 then μ(0̂,1̂) = (−1)^{n−1} (n−1)! / Π_{j≠i} λ_j!.
- Our own repository `research/public/a369713-factorization-moebius` (README, `proofs/`, `reviews/`): two-colour
  results, in particular a computer-assisted recursive atom ordering for all (a,3) (`scripts/rao-all-a/`,
  `reviews/ANS-181…`), V̄_(a,1) ≃ S^{a−2}, and "generic cores" (`proofs/upper_bounds.md` §13). Grep it before
  claiming anything; do not redo what is there.

## Conjecture to attack
**(C)** If some λ_i = 1, then Δ(V̄_λ) is homotopy equivalent to a wedge of (n−1)!/Π_{j≠i} λ_j! spheres of dimension
n − 3. Stronger forms to test: (C+) V_λ is CL-shellable / admits a recursive atom ordering; (C++) EL-shellable with
an explicit labelling; (C−) only Cohen–Macaulay over ℤ (all open intervals have top-dimensional homology only).

## Task
1. Literature (short, first): is (C) or a stronger form already proved for all shapes with a part 1, or only for
   hooks? Check Babson–Hersh §5, Hersh–Kleinberg (Contemp. Math. 479), papers citing Babson–Hersh, the
   Mirzavaziri–Yaqubi paper, Krstic's text. Report exactly what is proved and where; say what you could not retrieve.
2. Structure. Let x be the element of the unique colour. Every partition has a unique block containing x. Look for
   a proof using x as a base point, in the way the classical EL-labelling of Π_n uses the maximal element, e.g.:
   (a) a poset fibration / Quillen fibre argument over the block containing x, or over V_{λ∖x};
   (b) an explicit recursive atom ordering or CL-labelling (atoms that merge something into the block of x first?);
   note upper intervals [π, 1̂] are again of the form V_μ where the block containing x is a simple colour, but LOWER
   intervals are products that include factors V_ν with no simple colour — so plain shellability of all intervals
   would contradict (4,4) once λ ≥ (4,4,1). Decide precisely which intervals can be bad, and therefore which of
   (C+), (C−), (C) can still be true; test (4,4,1): is the full poset V̄_(4,4,1) non-Cohen–Macaulay because of a
   lower interval ≅ V_(4,4) × chain, while Δ(V̄) itself is still a wedge of top spheres?
   (c) a discrete Morse matching (Babson–Hersh style lexicographic order on maximal chains with x-based labels)
   whose critical cells are all top-dimensional and counted by (n−1)!/Πλ_j!; a bijective description of the critical
   chains would be ideal (the count is the number of arrangements of the multiset λ∖x, up to the obvious
   normalisation — find the right combinatorial model);
   (d) induction on n by removing/adding one element of another colour, with a homotopy-colimit or
   attaching-lemma argument.
3. Computation to guide and test: write a small program that, for given λ, builds V̄_λ and (i) checks candidate
   atom orderings / labellings / matchings exhaustively, (ii) computes integral homology of all intervals for small
   λ, to locate exactly which intervals fail to be top-concentrated. Cover at least all λ with a part 1 and n ≤ 8,
   and (4,4,1), (2,2,2,2,1) if feasible.
4. Deliver, in order of preference: a complete proof of (C) for all shapes with a part 1; or a complete proof for an
   infinite family beyond hooks that is not in the literature found in step 1 (e.g. (a,b,1) for all a,b, or (a,2,1),
   or all λ with two parts equal to 1); or the sharpest proved partial statement together with the exact missing
   step; or a counterexample.

## Answer
English Markdown. Label every statement PROVED (complete proof written out) / COMPUTER-ASSISTED (say what the
program checks and the range) / NUMERICAL (range) / CONJECTURE / HEURISTIC. Put the literature findings first.
No novelty claim beyond "not found in the sources listed"; list the sources searched. State that you are an AI
system and that no human has checked the answer.
