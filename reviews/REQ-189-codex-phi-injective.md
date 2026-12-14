# REQ-189: Injectivity of the comparison map φ_* on rational top homology

Answer file: `ANS-189-codex-phi-injective.md`. Work folder: `research/codex/REQ-189` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Runs under ~15 minutes each, under 6 GB.
Do not fetch MathOverflow or Stack Exchange pages.

Read first (all in `research/reviews/`): `ANS-186-codex-doubling-simple-colour.md` (the whole file; the objects X, Y, Z,
the kernel complex K, the exact sequences (13)–(17), the double detachment sequence (24), §5.3 where the conjecture is
stated), `ANS-187-codex-referee-185-186.md` (referee; corrections), `ANS-183-…` (simple colour ⇒ wedge of top spheres,
detachment map, critical chains). Programs you may reuse: `research/codex/REQ-/` (authors of 185/186, mixed in one
folder), `research/codex/REQ-187/`, `research/codex/REQ-188/`. Krstic's data:
`research/claude/REQ-145/fetched/anc/homology/betti.json`.

## Setting (as in ANS-186; use its notation and do not re-derive what is PROVED there)
μ a multiset shape, X = Δ(V̄_(μ,1,1)) (a wedge of N top spheres, dimension d), C_2 swapping the two simple colours,
Y = X/C_2 the quotient space, Z = Δ(V̄_(μ,2)) the order complex of the quotient poset, φ: Y → Z the natural map.
H̃_d(Y;Q) = Q^{N_+} (invariants). Sequence (16):
0 → H_d(K;Q) → Q^{N_+} → H̃_d(Z;Q) → H_{d−1}(K;Q) → 0.

## Target
CONJECTURE (ANS-186 §5.3): φ_* : H̃_d(Y;Q) → H̃_d(Z;Q) is injective for every μ; equivalently H_d(K;Q) = 0.
It is certified in the eleven cases μ = (a), 1 ≤ a ≤ 6, (2,1), (2,2), (3,2), (4,2), (2,2,2).

Prove it, or disprove it, or prove it for explicit infinite families. Priority order of families:
1. μ = (a), all a (so Z = Δ(V̄_(a,2)), which is known to be a wedge of top spheres; here injectivity would give
   top Betti(Z) ≥ N_+ and identify H_{d−1}(K;Q) exactly — check consistency with the known |ν(a,2)|);
2. μ with a simple colour (then all three of X, Y, Z are wedges of top spheres by ANS-183: can φ_* be computed on
   the explicit critical-chain bases?);
3. μ = (a,2), (a,3); 4. general μ.

## Ideas (choose what works)
- Top-degree simplification: K_* is a subcomplex of C̃_*(Y), and top cycles of Y are C_2-invariant top cycles of X.
  H_d(K) = ker(Z_d(Y) → C_d(Z)), i.e. invariant top cycles of X whose image chain in Z vanishes identically (no
  boundaries in top degree). So the statement is purely combinatorial: no nonzero C_2-invariant top cycle of X is
  killed by the chain-level push-forward to Z. Describe exactly which maximal chains of V̄_(μ,1,1) are identified
  (lift orbits ℓ(c) > 1) and with which signs; a cancellation needs two distinct C_2-orbits of maximal chains with
  the same image chain in Z. Characterise such pairs (they should differ by "which copy of the doubled colour sits
  where" at some rank) and try to show a cycle supported on cancelling configurations must vanish — e.g. via a
  filtration by the first rank at which the two simple-colour elements are distinguished / merged, a
  sign-reversing involution, or a discrete-Morse matching on K_* showing K has no top-dimensional critical cells.
- Dual formulation: surjectivity of φ^* on top cohomology; exhibit for each basis invariant class of Y a top cochain
  on Z (e.g. indicator of a critical chain of ANS-183 type, pushed down) detecting it. A triangular pairing matrix
  between explicit cycles of Y and explicit maximal chains of Z would prove injectivity.
- Induction along the double detachment sequence (24) and the coatom/atom structure: is the kernel complex K
  compatible with detaching a colour of μ, giving a five-lemma induction from the certified base cases?
- Before proving anything, extend the exact test range beyond the eleven cases as far as the limits allow (e.g.
  μ = (7), (5,2), (3,3), (3,2,2), (2,1,1), (3,1), (2,2,1), (4,1), (3,3,2) where feasible) and look for a
  counterexample. Report the rank of φ_* and dim H_{d−1}(K;Q) in each case, and any pattern (closed form?) for
  dim H_{d−1}(K;Q) = top Betti(Z) − N_+ in the clean cases.

## Deliverables
- Best: PROVED injectivity for all μ. Otherwise: PROVED for named infinite families, with an exact statement of
  what is computer-assisted; or an explicit counterexample with certificate; plus the precise remaining gap.
- A corollary section: what injectivity (where proved) gives for the Betti numbers of Z = Δ(V̄_(μ,2)) and for the
  classification conjecture K′ (honestly: say if it gives nothing).

## Answer
English Markdown; summary table first. Label PROVED / COMPUTER-ASSISTED (what is checked, range) / NUMERICAL /
CONJECTURE / HEURISTIC. No novelty claim beyond "not found in the sources listed". State that you are an AI system
and that no human has checked the answer.
