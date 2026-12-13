# REQ-184: adversarial referee of ANS-183 (simple colour ⇒ wedge of top spheres)

Answer file: `ANS-184-codex-referee-simple-colour.md`. Work folder: `research/codex/REQ-184` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Runs under ~15 minutes each, under 6 GB.
Do not fetch MathOverflow or Stack Exchange pages. Do NOT read or reuse the programs in `research/codex/REQ-183`.

Referee `research/reviews/ANS-183-codex-simple-colour-topology.md` §§2–4 as a hostile reader. You are a different
run from its author; assume it contains an error and try to find it.

## Claims to check
T1 (§2.1): for a finite multiset W of nonzero vectors in ℕ^r with exactly one vector w of last coordinate 1 and all
others of last coordinate 0, k = |W| ≥ 3, the proper part of the coarsening poset U(W) is homotopy equivalent to a
wedge of (k−1)!/Π c_i! spheres S^{k−3} (c_i = multiplicities of the distinct unmarked vectors).
T2 (§3): the explicit acyclic matching and the description/count of critical chains.
T3 (§4.2): the decomposition Δ(u,v) ≃ ⋁ ΣΔ(a,v) for intervals whose marked block grows.
T4 (§4.3): V̄_(4,4,1) is not Cohen–Macaulay over ℤ although it is ≃ ⋁^70 S^6.

## What to do
1. Definitions first: state precisely the order on U(W) (y ≤ z iff z arises from y by merging blocks, as multisets of
   vectors), check that V_λ is U(singletons), that [a,1̂] in U(W) equals U(a), and that the order is antisymmetric
   and the grading is by number of blocks. Check every step of §2.2–2.4 line by line: well-definedness of d on
   multisets (not on labelled groupings — y is a multiset of vectors; is d(y) independent of choices? is
   monotonicity proved for the multiset order when several groupings witness y ≤ z, and when B_y − w coincides with
   another block?), d(D) ⊆ D, the homotopy id ≥ d ≤ const_q (needs d(y) ≤ q for all y in D — prove or refute),
   the cone decomposition (does every chain outside D contain exactly ONE a_b? can a chain contain two atoms — no,
   but check the claim that the base of each cone lies in D, i.e. (a_b,1̂) ∩ A = ∅), the use of "collapse a
   contractible subcomplex", the k = 3 base case, and the count identity (7) when unmarked vectors repeat.
2. Independent computation, written from scratch: build U(W) from the definition, compute integral reduced homology
   of the proper part by plain boundary matrices + Smith normal form (no use of the theorem), for (i) every shape λ
   with a part 1 and n ≤ 7, (ii) at least 20 coarsening posets with additive coincidences among unmarked vectors
   (e.g. unmarked vectors (1,0),(1,0),(2,0),(0,1),(1,1)), k ≤ 7, (iii) a sample of non-top intervals to test T3.
   Compare with T1's count. Also brute-force the matching of T2 on small cases: involution, acyclicity, critical set.
3. Literature, second opinion (short): is T1 for V_λ (λ with a part 1) already in print? Look specifically at:
   Kozlov, "Combinatorial Algebraic Topology" (quotients Δ(Π_n)/G, closure operators); Kozlov "Collapsibility of
   Δ(Π_n)/S_n and some related CW complexes"; Hultman "Quotient complexes and lexicographic shellability";
   Donau arXiv:1204.2693 and his other papers on Δ(Π̄_n)/G; Hersh "Lexicographic shellability for balanced
   complexes"; Babson–Hersh §5; Björner–Wachs "On lexicographically shellable posets" (Π_n / Young subgroups?);
   Stanley "Some aspects of groups acting on finite posets"; Ziegler "On the poset of partitions of an integer".
   Distinguish carefully the quotient SPACE Δ(Π̄_n)/G from the order complex of the quotient POSET Π_n/G, and say
   whether they coincide or are related for G = S_λ ≤ S_1 × S_{n−1}.
4. Verdict per claim: ESTABLISHED / ESTABLISHED WITH CORRECTIONS (list them) / NOT ESTABLISHED (give the gap or
   counterexample). If a gap is repairable, repair it and write the corrected proof in full.

## Answer
English Markdown; verdict table first. Label PROVED / COMPUTER-ASSISTED (what is checked, range) / NUMERICAL.
No novelty claim beyond "not found in the sources listed". State that you are an AI system and that no human has
checked the answer.
