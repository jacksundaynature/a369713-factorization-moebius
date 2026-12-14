# REQ-202: Order-theoretic classifications for V_λ — lattice, semimodular, and related properties

Answer file: `ANS-202-codex-lattice-properties.md`. Work folder: `research/codex/REQ-202` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs may run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

Read first (in `research/reviews/`): `ANS-190-…` (interval structure; Lemma 1: μ ⪯ λ coordinatewise ⇒ V_μ is a lower
interval of V_λ; Lemma 2: simple colours), `ANS-196-…` (shellability classification), `ANS-191-…` §Q4 and
`ANS-201-…` (characteristic polynomials). Programs you may reuse: `research/codex/REQ-190`, `REQ-193`, `REQ-196`.

## Setting
V_λ = multiset partitions of the multiset with multiplicities λ (unordered factorizations of an integer with
exponent vector λ) under refinement; graded by number of blocks. λ = (1^n) gives the partition lattice Π_n
(geometric lattice); λ = (n) gives integer partitions of n under refinement (not a lattice for n ≥ 5?).

## Target: exact classifications (as shapes; parts equal to 1 allowed, treat their role explicitly)
For each property P below, determine exactly the set of λ with P, by (i) proving heredity statements (does P pass to
coordinatewise smaller shapes via Lemma 1 — it does for interval-hereditary properties; what does adding a part
equal to 1 do? NOTE it may well destroy lattice-ness: test (2,1), (2,1,1), (2,2,1), (3,1)), (ii) computing minimal
obstructions exhaustively for all shapes of mass ≤ 10 (more for few colours), (iii) proving the positive side for
the resulting infinite families (e.g. (2,1^k)? (1^n) only?).
 P1. V_λ is a lattice. (Give the minimal non-lattice shapes with explicit pairs having two minimal upper bounds or
     two maximal lower bounds.)
 P2. V_λ is upper semimodular / lower semimodular (as a graded poset: the diamond conditions), even when not a
     lattice; atomic; coatomic; complemented.
 P3. Every interval of rank 2 has at most / exactly how many elements — the "thin"/"subthin" structure: list all
     isomorphism types of rank-2 and rank-3 intervals that occur over all λ (finite? give the complete list and
     prove completeness via the vector-configuration description of intervals), with their Möbius values. This is
     the local data behind CM, shellability and sign alternation; in particular explain the disconnected rank-3
     interval at (9,2) and Ziegler's at n = 19 inside this list, and determine for which λ all rank-3 intervals are
     connected (classification).
 P4. The characteristic polynomial χ_λ(t) = Σ_π μ(0̂,π) t^{|π|−1} factors completely over Z (all roots integers):
     classify (ANS-191/201 give formulas for (n), (1^n), (a,1), (2,1^j)); is there a modular-element / supersolvable
     type explanation where it does?
 P5. Rank-symmetry / self-duality: for which λ is W_k(λ) symmetric, V_λ self-dual? (Probably only tiny cases.)

## Answer
English Markdown; summary table first; each classification as a boxed theorem with its exact list. Label PROVED /
COMPUTER-ASSISTED (range) / CONJECTURE / KNOWN (reference). Literature check (not MathOverflow): Ziegler 1986;
Birkhoff / Stanley on partitions of an integer under refinement; "poset of multiset partitions" (Bender; Hersh).
No novelty claim beyond "not found in the sources searched". State that you are an AI system and that no human has
checked the answer.
