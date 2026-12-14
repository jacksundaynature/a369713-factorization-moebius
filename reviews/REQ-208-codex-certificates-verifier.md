# REQ-208: Independent certificates and a small standalone verifier for the CM / shellability classification

Work folder: `research/codex/REQ-208` (write only there). Answer file:
`research/reviews/ANS-208-codex-certificates-verifier.md`.
No Lean runs (another job is using Lean). Do not use `pgrep`; if `nice` is refused run without it; keep each run
under ~30 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.
Do NOT read or reuse any program in `research/codex/REQ-190`, `REQ-193`, `REQ-194`, `REQ-195`, `REQ-196`, `REQ-198`
(you may read the Markdown reports in `research/reviews/`: ANS-190, 193, 194, 195, 196, 198 for the STATEMENTS of
the finite inputs). Available: Python 3 (with sympy; no networkx, no Sage/GAP), a C/C++ compiler.

## Goal
A paper will state its finite inputs as Propositions. Build, from scratch, a certificate set and a verifier that a
sceptical human can audit:
 - `verify/verify.py`: ONE small, dependency-free, plainly written Python file (target ≤ 400 lines, heavily
   commented, no cleverness) that (i) defines multiset/vector partitions and the refinement order directly from
   the definition (y ≥ x iff the blocks of x can be grouped so that the group sums are the blocks of y), with a
   brute-force order test used to cross-check any faster one on small cases; (ii) reads the certificate files and
   CHECKS them; (iii) prints one PASS/FAIL line per Proposition and exits non-zero on any failure.
   The verifier must not trust the generator: every certificate must be checkable by simple means.
 - `certificates/…`: produced by your generator programs (any language, in `generate/`), in simple text/JSON.
 - `README.md` in the work folder: what each certificate proves, the exact mathematical criterion the verifier
   applies, run time, and the size of each file. Keep total size under ~30 MB (compress or regenerate-on-demand
   if needed; say how).

## Finite inputs to certify (statements as in the reports; re-derive the numbers yourself)
P1. Five obstruction intervals (ANS-190 §4): in (4,4), (4,2,2), (2,2,2,2), (8,2), (15) — the stated interval [u,v]
    of rank 6 has non-zero reduced integral homology in degree 3 (give the group). Certificate idea: the list of
    elements of the open interval with the order relation, plus an explicit homology witness — for a free class: a
    cycle and a cocycle pairing to 1 (or a rank computation of boundary matrices mod two different primes plus the
    Euler characteristic); for 2-torsion: a cycle z, a chain c with ∂c = 2z, and a proof z is not a boundary mod 2
    (an F_2-cocycle pairing nontrivially with z). The verifier checks these directly.
P2. Positive maxima over Z: every open interval of V_(14), V_(7,3), V_(3,3,3) has reduced integral homology only in
    top degree. Certificate idea: for each interval (or each isomorphism class with a stated canonical form the
    verifier can recompute), an acyclic matching (discrete Morse) on the order complex / on the interval's chain
    complex with critical cells only in top dimension, which the verifier checks (matching is a matching of
    Hasse-diagram of the face poset, acyclic, critical cells listed) — OR, simpler and stronger, a certified
    shelling / recursive atom ordering where it exists (it does for (14), (7,3); for (3,3,3) an explicit shelling
    order of maximal chains, verified facet by facet), which gives homotopy-CM at once. Choose the simplest
    certificate type that the verifier can check in reasonable time (say ≤ 1 hour total); explain the choice.
P3. Rational side (ANS-190 §5, ANS-194): the six obstructions (15), (9,2), (5,4), (5,2,2), (4,3,2), (3,2,2,2) —
    non-zero rational homology below top degree in a stated interval (cycle + cocycle pairing, or ranks mod two
    primes); the positive maxima (8,3), (4,4), (4,2,2) (beyond those covered by P2 and by the all-twos theorem):
    every interval has rational homology only in top degree (ranks of boundary maps mod a large prime give upper
    bounds on Betti numbers: β_i ≤ dim C_i − rank_p ∂_i − rank_p ∂_{i+1} … make the logic explicit and correct:
    mod-p ranks are ≤ rational ranks, so vanishing mod p of H_i(·;F_p) implies vanishing over Q).
P4. CL side (ANS-196): explicit recursive atom orderings for V_(14), V_(7,3), V_(3,3,2) (verifier checks the
    Björner–Wachs conditions recursively with memoisation); exhaustive non-existence of an RAO for V_(3,3,3) and of
    a recursive coatom ordering for V_(14) is a search, not a certificate — provide the search program separately
    under `generate/` and say clearly it is NOT covered by `verify.py` unless you find a compact refutation
    certificate.
P5. Sanity table: for all core shapes of mass ≤ 9, the number of elements, of comparable pairs, and μ(0̂,1̂),
    recomputed by the verifier's brute-force order and compared with the generator.

## Answer (≤ 80 lines, English Markdown)
Table: Proposition → certificate file(s) → size → verifier criterion → verifier run time → PASS/FAIL; any number
that DISAGREES with the reports (important — say so loudly); what is not certified and why. State that you are an
AI system and that no human has checked the answer.
