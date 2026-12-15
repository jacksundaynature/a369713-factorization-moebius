# Paper 1 — Cohen–Macaulay and shellable posets of multiset partitions: a complete classification

**Read [`paper.md`](paper.md).** (GitHub-flavoured Markdown with MathJax; displays use ```` ```math ```` fences.)

## Status — read this first

- **Everything here was produced by AI systems.** OpenAI Codex wrote the mathematics, the programs, the manuscript
  and the referee reports; Anthropic Claude coordinated, re-ran the verifiers and the Lean compilation, and made the
  small editorial changes listed below. **No human has verified any proof or computation.**
- The "referee" was another run of the same model family as the author. Two rounds: first report "minor revision"
  (8 required changes), second report "accept". These are in `../../reviews/` (`ANS-209`, `ANS-210`, `ANS-211`).
  This is not independent peer review.
- **Novelty is not established.** The classifications were not found in the literature we could access. The full
  text of Ziegler (JCTA 42, 1986) could not be obtained, so we cannot exclude that the one-colour threshold
  (Cohen–Macaulay exactly for n ≤ 14) is stated there. See §1.1 of the paper.
- Whether GitHub renders every formula correctly has been checked at source level only, not by eye.

## What is claimed

For the refinement poset V_λ of partitions of a multiset with multiplicities λ (equivalently, unordered
factorizations of an integer), after deleting the parts of λ equal to 1:

- **Theorem A.** Cohen–Macaulay over Z ⟺ over F_2 ⟺ homotopy Cohen–Macaulay ⟺ the remaining shape is contained in
  (14), (7,3) or (3,3,3). Minimal obstructions: (15), (8,2), (4,4), (4,2,2), (2,2,2,2).
- **Theorem B.** Cohen–Macaulay over Q or a field of odd characteristic ⟺ λ contains none of (15), (9,2), (5,4),
  (5,2,2), (4,3,2), (3,2,2,2). All shapes (2^m, 1^k) are Cohen–Macaulay over Z[1/2].
- **Theorem C.** Shellable ⟺ Theorem A's condition; CL-shellable ⟺ contained in (14), (7,3) or (3,3,2). So
  (3,3,3,1^k) is shellable but not CL-shellable in either direction.

## Three kinds of evidence — do not confuse them

| Kind | What | Where |
|---|---|---|
| Machine-checked (Lean 4) | Only order-theoretic facts: covers are merges, gradedness, the containment isomorphism (Lemma 4.1) and its Möbius compatibility, the rank-two interval bound. **No topological theorem.** | `../../lean/FactorizationOrder3.lean`, paper §9 |
| Computer-assisted | All finite base cases: obstruction intervals, positive maxima, recursive atom orderings, one full shelling of V_(3,3,3) | `certificates/`, `verify/`, paper §8 and Appendix B |
| Paper proofs | The general reductions (containment, simple colours, the all-twos theorem, preservation of shellability) and the case analyses | paper §§3–6 |

## Reproducing the finite checks

```sh
python3 verify/run_all.py        # about 4 minutes, about 2.6 GB of memory, Python 3 standard library only
```

It prints one PASS/FAIL line per check and `OVERALL PASS`. The core verifier `verify/verify.py` (one plain file) is
meant to be read by a human. Not covered by any verifier certificate: the non-existence of a recursive atom ordering
for V_(3,3,3) and of a recursive coatom ordering for V_(14) rest on replayed rejection certificates and exhaustive
searches, as explained in the paper. Last run by the coordinator on 2026-12-14 on this exact folder: OVERALL PASS
(output in `verification_summary.txt` is the author's run).

## Files

- `paper.md` — the paper. `shape_table.md` — all 138 shapes of mass ≤ 10 with their status.
- `SUPPLEMENT.md` — archival and provenance details that are not premises of the theorems.
- `certificates/`, `certificate_manifest.json` — certificate data with sizes and SHA-256 hashes.
- `verify/` — verifiers; `*_replay.log`, `*.json` in this folder — outputs of the author's verification run.
- `supplement/inconsistencies.md` — the 32 mismatches between the source reports found before drafting, and
  `supplement/REVISION_PLAN.md`.

## Changes made by the coordinator after the second referee report

1. The author line was restored to name the systems involved (and the matching assertion in
   `verify/audit_manuscript.py` was updated accordingly).
2. The status box and §9 now point to `lean/FactorizationOrder3.lean` and state that the coordinator recompiled it
   on 2026-12-14 (the author's text said the Lean evidence was "historical").
3. One sentence was added in §1.1: the disagreement with Babson–Hersh's Proposition 5.1 at (4,1) is already noted
   in Krstic's manuscript, so it is not an observation of this paper.

Nothing else was changed after the second report; in particular no theorem, proof or certificate.

**Lean (added 2026-12-15, after the paper).** `../../lean/CMObstructions2.lean` machine-checks some combinatorial statements used in the paper: the two-hexagon interval for (9,2) (Proposition 5.7, combinatorial part only), the counterexamples of Proposition 3.1, the interval sizes of Proposition 4.5, the equivalence of the two forms of the shape conditions in Theorems A and B, the table of Section 7 and the shape form of Corollary 7.1. No topological statement (Cohen–Macaulay, shellable, homology) is formalized, so the classification theorems are not machine-checked. The paper's text does not mention these checks yet. While formalizing, no number or statement of the paper within this scope was found to be wrong.

`../../lean/FactorizationHall.lean` (same day) adds: for the (9,2) interval the order complex of the open interval has 12 vertices, 12 edges and no larger face, hence reduced Euler characteristic −1, the value in the table of Proposition 5.7. Homology is still not formalized.

`../../lean/CMObstructions3.lean` (same day) adds the Möbius form of Proposition 4.4 (the number of spheres in (13) as |μ(0̂,1̂)|, with its sign) and Lemma 4.2 (formula (11), idempotence and monotonicity of the detachment map). The wedge-of-spheres statement itself is not formalized.
