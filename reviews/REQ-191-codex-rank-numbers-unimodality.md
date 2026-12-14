# REQ-191: Rank numbers of the factorization poset — unimodality, log-concavity, Sperner property

Answer file: `ANS-191-codex-rank-numbers-unimodality.md`. Work folder: `research/codex/REQ-191` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs run at the same time: keep each run
under ~15 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

Context (optional reading): `research/public/a369713-factorization-moebius/README.md` (the Möbius function of the
same poset; two-colour generating functions). This request is about a DIFFERENT invariant and is self-contained.

## Setting
For a multiset shape λ (exponent vector of an integer N = ∏ p_i^{λ_i}), let V_λ be the poset of multiset partitions
(= unordered factorizations of N into factors > 1), ordered by refinement, n = |λ|. Let
W_k(λ) = number of multiset partitions of λ into exactly k blocks (= factorizations of N into k factors > 1),
1 ≤ k ≤ n. For λ = (1^n) these are Stirling numbers S(n,k) (log-concave; Π_n is not Sperner for huge n, Canfield);
for λ = (n) they are partition numbers p(n,k) (unimodality in k is classical/open in parts — check the literature).

## Questions
Q1. Is k ↦ W_k(λ) unimodal for every λ? Log-concave? Compute exactly for all λ with n ≤ 40 where feasible (use the
    generating function ∏ over nonzero vectors v ≤ λ of 1/(1 − t x^v)) and far beyond for few-colour shapes
    ((a), (a,b), (a,b,c), (2^k), (1^k) ∪ one big part). Report every failure of log-concavity and of unimodality.
    It is known that p(n,k) is NOT log-concave in k for small k in general — find the exact truth and the correct
    conjecture (e.g. unimodal always; log-concave iff …; location of the mode k*(λ)).
Q2. PROVE what can be proved: e.g. unimodality/log-concavity for (a,1), (a,1^j), (1^n) ∪ small perturbations, two
    colours (a,b) with b fixed and a → ∞ (asymptotics of the mode and of W_k via the generating function), real-
    rootedness or its failure of Σ_k W_k t^k, a recurrence in the simple-colour direction
    (W_k(λ,1) in terms of W of λ and of sub-shapes — is there a Stirling-type recurrence that preserves
    log-concavity?).
Q3. Sperner property / symmetric chain or rank-matching structure: for small λ (n ≤ 9 or so) compute the maximum
    antichain of V_λ exactly and compare with max_k W_k(λ). Is V_λ Sperner in all computed cases? Are there
    injective order-matchings from rank k to rank k+1 below the mode? Any infinite family where Sperner can be
    proved ((a,1)? (a) is the dominance-free "refinement order on integer partitions", where Sperner is a known
    question — check the literature: Ziegler; Canfield; Canfield–Engel "an upper bound for the size of the largest
    antichain in the poset of partitions of an integer")?
Q4. Whitney numbers of the first kind and the characteristic polynomial χ_λ(t) = Σ_π μ(0̂,π) t^{n − |π|...}: for
    which λ does it factor over Z? Sign pattern of coefficients (alternation fails where?), relation to the
    Möbius values in the README.

## Literature check (required, before claiming anything is open or new)
Search arXiv / journals / OEIS (NOT MathOverflow or Stack Exchange) for: unimodality of the number of factorizations
of n with k factors; multiset partitions by number of blocks (OEIS triangles for "multiset partitions of … into k
blocks", A318284-type, A008284 for p(n,k)); log-concavity of p(n,k) in k; Sperner property of the poset of
unordered factorizations / of partitions of an integer under refinement. Say exactly what you searched and found,
and separate KNOWN from NOT FOUND.

## Answer
English Markdown; summary table first. Label PROVED / COMPUTER-ASSISTED (what is checked, range) / NUMERICAL /
CONJECTURE / KNOWN (with reference). No novelty claim beyond "not found in the sources searched". State that you
are an AI system and that no human has checked the answer.
