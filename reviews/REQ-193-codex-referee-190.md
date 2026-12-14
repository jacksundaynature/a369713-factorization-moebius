# REQ-193: Referee report on ANS-190 (Cohen–Macaulay classification of V_λ)

Answer file: `ANS-193-codex-referee-190.md`. Work folder: `research/codex/REQ-193` (write only there; do NOT read or
reuse the programs in `research/codex/REQ-190` — write independent ones, with a different construction of the
order relation and a different homology engine).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs may run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

You are an adversarial referee. Read `research/reviews/ANS-190-codex-cohen-macaulay-classification.md` (and, for
the pointed-interval construction it relies on, `ANS-183-…` and its referee `ANS-184-…`).

Main claim: V_λ is Cohen–Macaulay over Z (equivalently over F_2, equivalently homotopy-CM) iff, after deleting parts
equal to 1, λ is contained coordinatewise in one of (14), (7,3), (3,3,3); the minimal non-CM shapes are
(15), (8,2), (4,4), (4,2,2), (2,2,2,2).

Check, and try hard to break:
1. Lemma 1 (μ ⪯ λ ⇒ V_μ is a lower interval of V_λ, via adding singleton blocks). Order reflection in particular.
2. Lemma 2 (adding a part equal to 1 preserves CM / homotopy-CM in both directions): the detachment map d on an
   arbitrary interval [u,v] with B_u ≠ B_v — is d(z) really in [u,v] (is d(z) ≥ u and ≤ v as VECTOR partitions,
   where the order is existence of a grouping)? Is d monotone and idempotent on the interval? Is "simplices outside
   D contain exactly one atom of A" right? The fixed-block case B_u = B_v: is the interval really an interval of a
   smaller V_ν? Is the induction (each (a,v) again of the pointed type or of the fixed type, of smaller rank, in a
   poset known CM) airtight, including the homotopy version? Test (10) by computer on all intervals of
   V_(2,2,1), V_(3,2,1), V_(4,1), V_(3,3,1), V_(2,2,1,1) at least (Betti numbers of both sides).
3. The five obstruction intervals, recomputed from scratch: (4,4), (4,2,2), (2,2,2,2), and especially the two new
   ones — (8,2): u = a|a|a|a|a²|a²|b|b, v = a⁴b|a⁴b, claimed H̃_3 = Z/2, H̃_4 = Z^6; (15): u = 1|1|1|2|2|2|3|3,
   v = 7|8, claimed H̃_3 = Z, H̃_4 = Z^23. Check the interval sizes, the Euler characteristic against the Möbius
   value, and the homology with an independent engine.
4. Positive maxima: recompute EVERY strict interval of V_(14), V_(7,3), V_(3,3,3) (integral homology concentrated in
   top degree; and the simple-connectivity certificate for dimension ≥ 2, or else downgrade "homotopy-CM" to
   "CM over Z"). Report counts (ANS-190 says 5,173 + 8,805 + 27,218 strict intervals).
5. Minimality: are (15), (8,2) really minimal, i.e. are V_(14), V_(7,2), V_(7,3) CM, and is nothing smaller missed
   (e.g. (9), …, (13); (6,3), (5,3), (6,2))? Is the case analysis in "Completion of the classification proof"
   exhaustive?
6. §5 (rational / odd characteristic): spot-check (4,4) all intervals rationally CM; the (9,2) rank-three witness
   (two disjoint hexagons) by hand and by computer; (5,4), (4,3,2) whole proper part.
7. Literature, IMPORTANT: Ziegler (JCTA 42 (1986) 215–222) is usually quoted as "the poset of partitions of an
   integer under refinement is not Cohen–Macaulay for n ≥ 19". ANS-190 claims non-CM already at n = 15 and CM for
   n ≤ 14. Find out exactly what Ziegler states (is n ≥ 19 claimed sharp? does he assert CM for smaller n?), and
   whether any later source (Babson–Hersh, Hersh–Kleinberg, Kozlov, surveys by Wachs or Björner) states the exact
   threshold. If the literature says "CM for n ≤ 18", then either the literature or ANS-190 is wrong — determine
   which by exhibiting the (15) interval explicitly (list its elements by rank, f-vector, boundary ranks).

Verdict per claim: ESTABLISHED / ESTABLISHED WITH CORRECTION (state it) / GAP (state it) / WRONG (counterexample).
English Markdown, summary table first. State that you are an AI system and that no human has checked the report.
