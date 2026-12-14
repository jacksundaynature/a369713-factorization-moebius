Completed [paper.md](paper.md), with 12 sections, two appendices, a 167-word abstract, and all 138 shapes of mass at most ten. Required certificates and verification programs are supplied.

The paper establishes, with finite inputs explicitly labelled **computer-assisted**:

- **Theorem A:** integral CM, characteristic-two CM, and homotopy-CM are equivalent; the core lies below $(14)$, $(7,3)$, or $(3,3,3)$.
- **Theorem B:** rational and odd-characteristic CM have the six stated forbidden shapes. The all-twos theorem supplies the infinite positive family, with below-top integral homology annihilated by $2^m$.
- **Theorem C:** shellability is equivalent to integral CM; CL-shellability replaces the maximum $(3,3,3)$ by $(3,3,2)$.
- Consequently, the one-colour CM/shellability/forward-CL threshold is fourteen, while the dual-CL threshold is thirteen. The $(3,3,3)$ family is shellable but CL-shellable in neither direction.

[Inconsistencies.md](inconsistencies.md) was created before drafting and records 32 reconciliation items. Repairs and qualifications include:

- Replaced the false product and block-multiplicity descriptions of intervals with the correct union-of-images construction and explicit counterexamples.
- Supplied the arbitrary-interval detachment proof, including fixed marked blocks, empty complexes, low ranks, and the homotopy argument.
- Expanded the all-twos proof: bipartite switches, same-degree fibre homology, both quotient comparisons, stabilizer-aware transfer, and compatible cancellation maps.
- Incorporated the double-detachment small-case correction; omitted the optional double-block formula outside its valid range and optional computations not independently reproduced.
- Supplied compatible recursive-order extensions and a separate shellability-preservation proof.
- Distinguished raw faces, reduced complexes, Morse cells, strict intervals, and the subset requiring simple-connectivity checks.
- Closed the single-prime verification gap by supplying and replaying integral homology records supporting **every odd characteristic**.
- Supplied replayable negative recursive-order certificates; search summaries alone are not treated as nonexistence proofs.
- Retained the valid 274-element dual obstruction while identifying the referee’s smaller witness as a strengthening.
- Corrected “two groupings” to “two pair-type groupings”; excluded the unnecessary rank-three catalogue whose reduction needed repair.
- Addressed the hook Möbius discrepancy and the older mass-18 typographical inconsistency; retained the required cautious novelty statement.
- Recorded both original conjecture errors: omission of the globally contractible one-colour family, and omission of the $(8,2)$ and $(15)$ CM obstructions.
- Corrected the draft’s whole-$(8,2)$ sphere count to **nine seven-spheres**. This was a manuscript correction, not an attributed source error.

**No classification theorem was weakened.**

Fresh verification completed successfully:

- Core P1–P5: all PASS, direct execution exited **0**.
- Integral supplement: all **27,131** additional positive intervals matched archived records.
- Recursive supplement: **eleven positive and three negative** certificates passed a new grouping-based checker.
- Independent definition checks and the whole-$(8,2)$ integral homology/simple-connectivity calculation passed.
- Manuscript audit found no missing required artifacts; [certificate_manifest.json](certificate_manifest.json) records sizes and hashes for the supplied files.

The most delicate remaining review targets are arbitrary-interval detachment, the two quotient comparisons, integral coverage beyond modular checks, and complete shelling/nonexistence-certificate soundness. Ziegler’s full text remains unavailable, so priority for the one-colour threshold is unresolved. No Lean run was performed; the topological classifications are not formalized.

Optional process inspection and timing-wrapper system queries were sandbox-denied and abandoned. The subsequent direct mathematical verification succeeded.

**I am an AI system. No human has verified these proofs or computations; same-family AI referee runs are not independent human peer review.**