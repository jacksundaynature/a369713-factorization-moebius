# REQ-195: Referee report on ANS-194 (V_(2^m,1^k) is Cohen–Macaulay over Z[1/2])

Answer file: `ANS-195-codex-referee-194.md`. Work folder: `research/codex/REQ-195` (write only there; do NOT read or
reuse programs in `research/codex/REQ-194` — write independent ones).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs may run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

You are an adversarial referee. Read `research/reviews/ANS-194-codex-rational-cm-all-twos.md` in full, and its
inputs `ANS-190-…` (accepted by referee `ANS-193-…`).

Main claims: (1) every strict interval [u,v] of every V_(2^m,1^k) has reduced homology over Z[1/2] only in its top
degree r(u,v) − 2; (2) below top degree the integral homology of every interval is annihilated by 2^m, and for the
whole proper part of V_(2^m) by 2; (3) hence the shapes CM over Q (and over F_p, p odd) are exactly those containing
none of (15), (9,2), (5,4), (5,2,2), (4,3,2), (3,2,2,2).

Check every lemma line by line and try hard to break it. In particular:
- the graph description of grouping ambiguities ("bipartite switches"): exact statement, and an exhaustive computer
  test on all pairs u ≤ v in V_(2^m), m ≤ 4, and V_(2,2,1), V_(2,2,2,1);
- every place where a quotient SPACE Δ(P)/G is compared with the order complex of an orbit POSET Δ(P/G): is the
  comparison map really a homology isomorphism over Z[1/2] in the generality used (ANS-186 showed these differ in
  general, already rationally at μ = (5))? Which hypothesis of all-twos shapes makes it work, and is it verified for
  intervals, not only for the whole poset?
- the Quillen fibre lemma applications (fibres, and the coefficient ring);
- the transfer argument and the exact power of 2 claimed in (2); test (2) against exact integral homology of all
  intervals of V_(2^m), m ≤ 4 (m = 5 by orbit representatives if feasible), and the claimed m = 6 interval
  [0̂, abcdef|abcdef] (H̃_5 = H̃_7 = (Z/2)^120, H̃_8 = Z^7140) if feasible, else say not reproduced;
- the induction: is the class of posets closed under the operations used; base cases;
- the case analysis giving classification (3): exhaustive? recheck the six witnesses and the positive maxima
  (14), (8,3), (3,3,3), (4,4), (4,2,2) on all intervals rationally (mod a large prime plus Euler characteristic is
  acceptable if stated).

Verdict per claim: ESTABLISHED / ESTABLISHED WITH CORRECTION (state it) / GAP (state it) / WRONG (counterexample).
English Markdown, summary table first. State that you are an AI system and that no human has checked the report.
