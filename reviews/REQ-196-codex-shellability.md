# REQ-196: Shellability of the Cohen–Macaulay multiset partition posets

Answer file: `ANS-196-codex-shellability.md`. Work folder: `research/codex/REQ-196` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

Read first (in `research/reviews/`): `ANS-190-codex-cohen-macaulay-classification.md` and its referee report
`ANS-193-…` (V_λ is CM over Z iff homotopy-CM iff the core of λ — delete parts equal to 1 — is contained in one of
(14), (7,3), (3,3,3); Lemma 1: containment gives lower intervals; Lemma 2: simple colours preserve CM). Programs you
may reuse: `research/codex/REQ-190`, `research/codex/REQ-193`.

## Target
Decide whether the CM shapes are exactly the shellable ones, and with which kind of shelling:
 S1. Is V_λ (its order complex / the bounded poset) shellable for every λ on the CM list? CL-shellable (recursive
     atom ordering)? EL-shellable? dual versions?
 S2. In particular one colour: integer partitions of n under refinement, n ≤ 14. The literature (Ziegler 1986, as
     quoted by Hibi 1987) has shellability for n ≤ 10. Settle n = 11, 12, 13, 14.
 S3. Simple colours: PROVE that if V_μ admits a recursive atom ordering (or recursive coatom ordering — decide which
     direction the detachment structure of Lemma 2 respects) then so does V_(μ,1). Hence reduce S1 to the three maxima
     (14), (7,3), (3,3,3) — also need: CL-shellability passes to intervals (standard), so Lemma 1 gives heredity.
 S4. For the three maxima: find a recursive atom ordering (or coatom ordering) by computer — exact search with
     backtracking / SAT over the finitely many intervals, memoised by interval isomorphism type — or prove none
     exists. If the search is infeasible for (14), do the largest feasible n and say so. Give an explicit uniform
     rule if you find one (e.g. order atoms/coatoms by a lexicographic rule on the merged blocks) and verify it on
     every interval; a uniform EL-labelling would be best. Give independently checkable certificates.
 S5. If some CM shape is NOT CL-shellable in either direction, try plain shellability of the order complex of the
     obstruction interval, or prove non-shellability of that kind; report honestly what is undecided.

## Answer
English Markdown; summary table first. Label PROVED / COMPUTER-ASSISTED (what is checked, range) / CONJECTURE /
KNOWN (reference). Literature check (not MathOverflow): Ziegler; Hibi; Björner–Wachs (CL-shellability, recursive
atom orderings); Babson–Hersh; Hersh's work on quotient complexes. No novelty claim beyond "not found in the
sources searched". State that you are an AI system and that no human has checked the answer.
