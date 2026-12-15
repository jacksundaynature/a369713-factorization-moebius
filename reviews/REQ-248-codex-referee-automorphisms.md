# REQ-248: adversarial referee report on the automorphism theorems (cross-family check)

You are an adversarial referee. The documents under review were written by a different AI system (Claude) and refereed only by Claude instances. Your job is an independent check: assume there is an error and try to find it.

## Objects

For a shape λ = (λ_1,…,λ_d) (a multiset with λ_i copies of colour i), V_λ is the set of partitions of that multiset into nonempty sub-multisets (blocks), ordered by refinement. The bottom element has all blocks singletons, the top element has one block. Equivalently, V_λ is the poset of factorizations of the integer ∏ p_i^{λ_i}. G_λ is the group permuting colours of equal multiplicity.

## Claims to check

Read, in `research/public/a369713-factorization-moebius/reviews/` (paths relative to the workspace root):

- `ANS-244-claude-automorphisms-proofs.md`: Lemma U, Lemma T, reduction theorems R and R′.
- `ANS-245-claude-automorphisms-one-colour.md`: for every n ≥ 6, the refinement order on partitions of the integer n has trivial automorphism group (Theorem B: the interval below the coatom (a, n−a), a ≥ 2, is not isomorphic to V_(n−1)).
- `ANS-246-claude-automorphisms-many-colours.md`: invariant D; Lemma 1 (D ≤ 3 in every V_ν); Lemma 2 (lower bounds for D in the interval below a coatom {α,β}); Theorem D; the finite residual list (778 / 74 / 25 pairs); Theorem E (Aut(V_λ) = G_λ for every shape of mass ≥ 6) and Theorem F (V_λ ≅ V_λ′ implies λ = λ′, except (2) and (1,1)).
- The Claude referee reports `ANS-243-…` and `ANS-247-…` are available, but form your own judgment first; do not rely on them.

The texts are in Japanese with mathematical notation. Scripts of the authors are in `research/public/a369713-factorization-moebius/scripts/automorphisms/`; do not reuse them for your recomputation.

## What to do

1. Read each proof step by step. For every lemma and theorem give a verdict: CORRECT / GAP (say exactly which step and what is missing) / WRONG (give a concrete counterexample).
   Pay special attention to: (a) whether the ranks compared on the two sides of each claimed non-isomorphism correspond; (b) Lemma 1 of ANS-246 — check the definition of D precisely and count by hand for ν = (4,4), (6), (2,2,2); (c) Lemma 2 of ANS-246 and the claim "a three-block element lies below c = {α,β} iff one of its blocks equals α or β"; (d) why the residual case list is finite and complete; (e) whether the hypotheses of the reduction theorems R, R′ are all met in the induction, including the base case at mass 6 and the one-colour case; (f) in ANS-245, the inequality 12(X − Y) ≥ a(n−a) − 12a − n + 2 and the range n ≥ 27, and the coverage of 6 ≤ n ≤ 26.
2. Independent recomputation with your own code (standard-library Python only, written from the definitions): the automorphism group order of V_λ for all shapes of mass ≤ 7 (compare with |G_λ|; the exceptions should be exactly (1,1), (2,1), (3,1), (4), (5)); the invariant D for every coatom of every shape of mass ≤ 8 and its maximum over coatoms in V_ν for mass ≤ 9; a direct search, for all shapes of mass 7 and 8, for a non-singleton coatom whose lower interval is isomorphic to some V_ν (there should be none). Keep each computation under 20 minutes and under 4 GB of memory; stop a computation that would exceed this and report it. Do not run computations outside this list.
3. Check the labels: is anything stated as a theorem that is only verified computationally in a range, and is the computer-assisted part stated clearly.

## Rules

- Write only inside your working folder. Do not modify any file under `research/public/` or `research/reviews/`.
- Do not use `pgrep` or `ps`. If `nice` is refused, run without it.
- Do not fetch MathOverflow or Stack Exchange pages. No personal data in any outside request.
- Do not claim novelty; this is a correctness check.

## Answer format

English Markdown: overall verdict (ACCEPT / ACCEPT AFTER LISTED EDITS / MAJOR GAP / WRONG); a table of verdicts per claim; the results of your recomputation with the commands used; a numbered list of concrete errors or gaps with the exact sentence concerned; and a short statement of what you did not check.
