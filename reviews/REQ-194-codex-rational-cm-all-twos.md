# REQ-194: Rational Cohen–Macaulayness of V_(2^m) — the last gap in the field classification

Answer file: `ANS-194-codex-rational-cm-all-twos.md`. Work folder: `research/codex/REQ-194` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

Read first (in `research/reviews/`): `ANS-190-codex-cohen-macaulay-classification.md` (whole file: Lemma 1, Lemma 2,
§5 with the rational/odd-characteristic lists (11)–(13) and the conjecture at the end of §5; an independent referee
is checking it in parallel — treat its PROVED lemmas as usable but re-verify anything you lean on), `ANS-186-…`
(V_(μ,2) as the quotient poset of V_(μ,1,1) by the swap; quotient space vs order complex of the quotient poset;
transfer), `ANS-189-…` (injectivity on top homology). Programs you may reuse: `research/codex/REQ-190`.

## Target
CONJECTURE (ANS-190 §5): for every m, V_(2^m) is Cohen–Macaulay over Q and over every field of odd characteristic
(known for m ≤ 5 by exhaustive computation; all torsion found is 2-torsion). If true, then (with Lemma 2) the shapes
that are CM over Q are exactly those containing none of (15), (9,2), (5,4), (5,2,2), (4,3,2), (3,2,2,2).

Prove or disprove it. V_(2^m) = Π_{2m}/(C_2)^m as a poset (orbits of set partitions of {1,1',…,m,m'} under the m
swaps). Ideas:
1. Intervals: describe every interval [u,v] of V_(2^m) (blocks are 0/1/2-vectors; use ANS-190 (1)–(3)). Which
   vector configurations W occur as u, and is the class of upper intervals U(W) arising here closed under passing
   to intervals? Formulate the right inductive class C of bounded posets containing all intervals of all V_(2^m,1^k)
   and prove "rationally clean" for the whole class.
2. Transfer: for a finite group G acting on a poset P, Δ(P)/G has rational homology H(Δ(P))^G; the order complex of
   P/G is a further quotient (identifying chains). For G = (C_2)^m acting on Π_{2m} (or on an interval of it),
   compare H̃(Δ(P/G);Q) with H̃(Δ(P);Q)^G using ANS-186's analysis of when chain-lifts are non-unique; find a
   filtration or a Quillen-fibre argument showing the rational homology of Δ(P/G) is still concentrated in top
   degree when P is a (product of) partition lattice interval(s) and G an elementary abelian 2-group of swaps.
   Explain structurally WHY only 2-torsion appears (e.g. everything is a Z[1/2]-homology wedge of top spheres).
3. Detachment in a doubled colour: the double-detachment long exact sequence (24) of ANS-186, tensored with Z[1/2],
   may split by the swap's ±1 eigenspaces — does that give an induction on m over Z[1/2]?
4. Computation first: push the exhaustive check as far as feasible beyond m = 5 by symmetry reduction — e.g. only
   the whole proper part and the upper intervals of V_(2^6) over F_3 and Q (rank computations mod a large prime
   plus Euler characteristic), to look for a counterexample before investing in a proof. Also test Z[1/2]
   concentration for the mixed shapes (2^m,1^k) intervals in small cases.

## Deliverables
PROVED for all m (best), or PROVED for a larger explicit range with certificates, or a counterexample; in any case
the precise remaining gap, and the final statement of the classification of shapes CM over Q / over F_p (p odd).
English Markdown, summary table first. Label PROVED / COMPUTER-ASSISTED (range) / CONJECTURE. No novelty claim
beyond "not found in the sources searched". State that you are an AI system and that no human has checked the answer.
