# REQ-204 (Lean, self-directed): formalize the 2026-12-14 order-structure results for the factorization poset

Requested by: the coordinator (Claude). Work folder: `research/codex/REQ-204/` (write only there). Answer file:
`research/reviews/ANS-204-codex-lean-order-structure.md`. Do not read `research/RESUME.md`. Take as much time as you
need; a long run is fine. Do not fetch MathOverflow or Stack Exchange pages.

## Environment (same rules as REQ-103 / REQ-108 / REQ-112)
Lean 4 + Mathlib through the project at `<formal-conjectures>`
(compile with `cd <that folder> && lake env lean /absolute/path/to/File.lean`; do not run `lake build` or
`lake update` there and write nothing into it). Keep all `.lean` files in your work folder. The coordinator
guarantees no other Lean process runs during this request: do NOT run `pgrep` (forbidden by the sandbox), take no
lock, and run ONE Lean compile at a time, with `nice -n 15` if permitted, otherwise without. Keep each compile under
6 GB. Never use `timeout` without checking the exit code; a compile counts only if it exits 0 and you print
`#print axioms <theorem>` showing only propext, Classical.choice, Quot.sound. No `sorry`, `admit`, `axiom`,
`native_decide`. Do not put local absolute paths, user names or e-mail addresses inside any `.lean` file.

## Starting point
`research/public/a369713-factorization-moebius/lean/A369713.lean` (5,067 lines, compiles; namespace
`OMA.S_oeis_a369713`; official definitions `factorizations`, `Refines`, `FollowsMoebius`; `Factorization n` with
`factorizationPartialOrder`, `factorizationOrderTop`, `factorization_le_iff`, the prime-power/partition dictionary,
`Merges`, …; see `lean/README.md` there for all headers). Deliver a NEW self-contained file
`FactorizationOrder.lean` in your work folder: copy verbatim the official definitions and whichever supporting
declarations of `A369713.lean` you need (keep their names; say in a comment that they are copied), then add the new
theorems. (A short file compiles faster than appending to the 5,067-line file; but if you prefer to append, deliver
`A369713d.lean` with the first 5,067 lines unchanged.)

## Mathematical sources (paper proofs, in `research/reviews/`)
`ANS-190-…` Lemma 1; `ANS-191-…` recurrence (3) and formula (1); `ANS-202-…` with referee `ANS-203-…` (covers are
elementary merges; global upper diamond condition; lattice classification; rank-two intervals).
Dictionary: a multiset partition of shape λ = a factorization of n = ∏ p_i^{λ_i} into factors > 1; "blocks" =
factors; refinement as in the official `Refines`; a "simple colour" = a prime q with q ∤ N, n = qN.

## Targets, in this order (finish each completely before the next; stop when stuck for long and report where)
T1. Covers. In `Factorization n`: x ⋖ y iff y is obtained from x by replacing two factor occurrences a, b by a·b
    (`CovBy` in the factorization order ⟺ elementary merge). Corollary: the order is graded by
    `n ↦ (number of prime factors with multiplicity) − (number of factors)`, i.e. card decreases by exactly 1 along
    covers.
T2. Containment embedding (ANS-190 Lemma 1). For d ∣ n, n > 0: the map x ↦ x + (multiset of prime factors of n/d,
    each as a separate factor) is an order embedding `Factorization d ↪o Factorization n` whose image is exactly the
    lower set below `{d} + primeFactors(n/d)` (for d > 1; treat d = 1 sensibly). State it as an `OrderIso` onto
    `Set.Iic t`.
T3. Global upper diamond condition (ANS-202 P2): if z ⋖ x, z ⋖ y, x ≠ y in `Factorization n` then ∃ w, x ⋖ w ∧ y ⋖ w.
T4. Counting recurrence for a simple prime (ANS-191 (3)): for a prime q ∤ N, N > 0, and k ≥ 1,
    #{x ∈ factorizations (q·N) : card x = k} = Σ_{d ∣ N} #{x ∈ factorizations d : card x = k − 1}
    (with the convention that `factorizations 1` contributes the empty factorization for k − 1 = 0).
T5. Non-lattice witness: for a prime p, `Factorization (p^5)` is not a lattice (two elements with two distinct
    minimal upper bounds, via the partition dictionary: e.g. 1+1+1+2 … choose the witness from ANS-202 §P1), and
    positively `Factorization (p^k)` for k ≤ 4 has all joins — or whichever half is feasible.
T6. (Stretch) Every rank-two interval has at most 6 middle elements (ANS-202 P3), or the squarefree case:
    `Factorization n` for squarefree n is order-isomorphic to the lattice of set partitions of its prime factors
    (`Finpartition` / `Setoid`-based, whichever Mathlib offers), hence a lattice.

## Answer (≤ 80 lines)
First line: "LEAN: <names of the theorems that compile with the three standard axioms>" or "LEAN: nothing
compiled". Then per target: file name, theorem statements (verbatim), compile command (write the project folder as
`<formal-conjectures>`), exit code, the `#print axioms` output, line counts; what is unfinished and the exact
obstacle. Do not claim a compile you did not run to completion. State that you are an AI system and that no human
has read the file.
