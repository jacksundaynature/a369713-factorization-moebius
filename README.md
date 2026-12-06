# Möbius numbers of factorization posets (OEIS A369713): partial results, data, negative results

For n > 1, order the factorizations of n (multisets of integers > 1 with product n) by refinement, with the
one-factor factorization {n} on top, and let μ_n(x) := μ(x, {n}) be the Möbius function. OEIS A369713 lists
a(n) = Σ_x |μ_n(x)|. The open question (as posed in the Left to Solve statement `oeis-a369713`) is whether
a(n) ≤ n^c for some constant c.

For n = p^k the factorizations are the integer partitions of k ordered by merging parts, so the question contains
the bound S(k) := Σ_{x ⊢ k} |μ(x, (k))| ≤ C^k. Most of this repository is about that case.

**Status: the problem is open. Nothing here is machine-checked. All proofs are paper proofs written by AI
instances (Claude, made by Anthropic; and, where marked, OpenAI Codex) and have not been refereed by a human.**

## Prior work

- M. Mirzavaziri and D. Yaqubi, arXiv:2611.18194 (v1, 13 Nov 2026). They determine μ when n has a simple prime
  factor q, with a(n) = 2H(n/q) there (H = number of ordered factorizations), and their Theorem 6 gives the Möbius
  function of pointed multiset-partition posets. Nothing is proved there for prime powers. Their Conjecture 8: μ
  at the prime factorization is 0 or has sign (−1)^{Ω(n)+1}.
- the-omega-institute/trureturing, issue #31640 (opened 2026-11-19): a preregistered refutation of the sign clause
  of Conjecture 8 at n = 2^7·3^7 (value +344). It is earlier than our counterexample.
- P. Hersh and R. Kleinberg, "A multiplicative deformation of the Möbius function for the poset of partitions of
  a multiset", Contemporary Mathematics 479 (2009). They note that the ordinary Möbius function of these posets is
  badly behaved and study a multiplicative deformation μ′; their Theorem 3.1 gives the value that also appears in
  our generic-core theorem.
- E. Babson and P. Hersh, "Discrete Morse functions from lexicographic orders", Trans. Amer. Math. Soc. 357
  (2005), arXiv:math/0311265; the lexicographic Morse route below uses their framework. Their Proposition 5.1
  (hook shapes λ = (m, 1^k): μ = 0 iff m > 3k) appears to contain the vanishing μ(1^k, (k)) = 0.
- G. M. Ziegler, "On the poset of partitions of an integer", J. Combin. Theory Ser. A 42 (1986), 215–222: the
  poset of partitions of n under refinement is not Cohen–Macaulay for n ≥ 19, and its Möbius function does not
  alternate in sign in general. (We have not read the paper itself, only its abstract as reported and citations of
  it; a secondary source gives n ≥ 111 for the non-alternation.) So the failure of sign alternation is Ziegler's;
  our counterexamples below are smaller explicit instances.
- The Left to Solve statement `oeis-a369713` with the merged reductions R1 (#142845) and R2 (#152491) in
  lefttosolve2/open-math-agents. Our review report on R2: lefttosolve2/open-math-agents#192761.

## Results

Status: **paper proof** = written proof by an AI instance, read line by line by a second AI instance, not
machine-checked, not refereed by a human; **paper proof (single reading)** = written by one AI instance and not
independently re-read; **numerical** = exact computation only; **conjecture** = supported by
exact data in the stated range. Notation (𝒩, ≤*, μ_𝒩, the A-trick) is fixed in `proofs/upper_bounds.md` §0–§1.

| statement | where | status |
|---|---|---|
| Support lemma: μ(x, w) = 0 if w has no part 1 and ≥ ℓ₂(x) + 2 parts | `proofs/upper_bounds.md` §1 (Lemma 1) | paper proof |
| Lemma 2: for w without parts ≤ 2, μ_𝒩(ν, w) ≠ 0 only if ℓ(w) ≤ ℓ(ν) | `proofs/upper_bounds.md` §1 | paper proof |
| +1-layer recursion (ℓ(w) = ℓ(ν) + 1) | `proofs/upper_bounds.md` §4 | paper proof |
| Equal-length chain formula: μ_𝒩(ν, w) = signed count of admissible unit-bump chains | `proofs/chain_formula.md` §1–§2; `proofs/upper_bounds.md` §2–§3 | paper proof |
| Involution and bound on the equal-length (L=) and +1 (L+) layers: \|μ_𝒩(ν, w)\| ≤ x^ℓ C(x)^{\|w\|−\|ν\|}, C(1.55) ≈ 5.22 | `proofs/upper_bounds.md` §5–§6 | paper proof |
| Assembly lemma (the top value through unit-bump walks) | `proofs/upper_bounds.md` §9 | paper proof |
| 2-bin lemma | `proofs/upper_bounds.md` §10 | paper proof |
| Theorem 11.1: two-part cores, \|μ((p,q) ∪ 1^m, (k))\| ≤ P(k)·5.22^m | `proofs/upper_bounds.md` §11 | paper proof |
| Theorem 12.1: fixed number ℓ of parts, \|μ(ν ∪ 1^m, (k))\| ≤ D_ℓ P_ℓ(k)·5.22^m | `proofs/upper_bounds.md` §12 | paper proof |
| Walk bound, i.e. conjecture (W2) for weights C > 5.2193: Σ_y \|W_k(ν, y)\| 6^{−(\|y\|−\|ν\|)} ≤ 14^{d(ν)} and Σ_y \|W_k(ν, y)\| C^{−(\|y\|−\|ν\|)} ≤ 14151^{d(ν)} for C ≥ 5.22 (d = number of distinct part sizes; uniform in the number of parts, terminal endpoints included) | `proofs/walk_bound.md`; first proof `reviews/ANS-073-codex-walk-bound.md` §2 | paper proof (Codex; refereed and repaired by Claude) |
| Assembly bound: \|μ(ν ∪ 1^{k−\|ν\|}, (k))\| ≤ 14^{d(ν)} 6^{k−\|ν\|} B_k; hence S(k) ≤ C^k for some C iff B_k ≤ D^k for some D (B_k: largest merge correction or terminal value) | `proofs/walk_bound.md` §4 | paper proof (Codex; refereed by Claude) |
| Theorem 12.1 without the polynomial: \|μ(ν ∪ 1^m, (k))\| ≤ D′_ℓ · 6^m with D′_ℓ independent of k (two-part cores: ≤ 28224 · 6^m) | `proofs/walk_bound.md` §4 | paper proof (Claude, single reading) |
| One exceptional part: μ(r, s^m) = (−1)^m for positive r ≠ s and m ≥ 0; pure-repeat values are 1, −1, 0, … | `proofs/results_2026-12-06b.md` §3; `reviews/ANS-075-codex-terminal-values.md` §2; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two exceptional parts: exact recurrence and rational generating functions for μ(p, q, s^m), p, q ≠ s; all sizes positive, m ≥ 0, including p = q and p + q = s | `proofs/results_2026-12-06b.md` §3; `reviews/ANS-075-codex-terminal-values.md` §2, Theorem 2.1; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Fibonacci evaluations: μ(r², s^{2j}) = 1 − 2F_{j+1}, μ(r², s^{2j+1}) = F_{j+3} − 1 for positive r ≠ s and j ≥ 0; exact gap-one formulas also hold | `proofs/results_2026-12-06b.md` §4; `reviews/ANS-075-codex-terminal-values.md` §2, Corollary 2.2; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform two-exception bound: \|μ(p, q, s^m)\| ≤ u_1(m) ≤ 5φ^{m/2}, p, q ≠ s; for each fixed congruent gap the root growth is √φ | `proofs/results_2026-12-06b.md` §4; `reviews/ANS-075-codex-terminal-values.md` §2, Corollary 2.3; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Four explicit terminal families for all a, b ≥ 0: (2², 3^b), (3², 2^a), (1, 3, 2^a), and (1, 2, 3^b) | `proofs/results_2026-12-06b.md` §4; `reviews/ANS-075-codex-terminal-values.md` §2, (2.15); referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two-part merge correction: M_k((p,q)) = 0 for p,q ≥ 2 and k ≥ p+q+2; no large-part hypothesis is needed | `proofs/results_2026-12-06b.md` §4; `reviews/ANS-075-codex-terminal-values.md` §2, (2.16); referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Terminal ordering majorant refuted: \|μ(3², 2^{22})\| = 287 > 276; one-one version gives 176 > 171; no fixed multiple of the ordering count suffices | `proofs/results_2026-12-06b.md` §5; `reviews/ANS-075-codex-terminal-values.md` §3; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Dilation preserves upper intervals and top Möbius values: [x,(k)] ≅ [rx,(rk)] for every positive integer r | `proofs/results_2026-12-06b.md` §6; `reviews/ANS-075-codex-terminal-values.md` §4, Theorem 4.1; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Terminal reduction: T_0(k) ≤ T_k ≤ B_k ≤ S(k) ≤ p(k)T_0(2k), k ≥ 3; exponential bounds for all four are equivalent, with T_0(n) ≤ D^n ⇒ S(k) ≤ (2D²)^k | `proofs/results_2026-12-06b.md` §6; `reviews/ANS-075-codex-terminal-values.md` §4; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional two-size reduction: a mass bound C_2^{\|x\|} for every no-ones two-size partition implies (U2) with A = C_2⁴ and B = C_2² | `proofs/results_2026-12-06b.md` §6; `reviews/ANS-075-codex-terminal-values.md` §4, (4.5); referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exact finite merge system: (I + K_k)M_k = H_k T_k^{vec}, with K_k nilpotent and M_k = Σ_{j≥0}(−K_k)^j H_k T_k^{vec} | `proofs/results_2026-12-06b.md` §7; `reviews/ANS-075-codex-terminal-values.md` §5, Proposition 5.1; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Equal-mass kernel is strict coarsening incidence; I + K_k^(0) is zeta and its inverse contains T_0 values; mass/slack-only absolute row norms are ≥ p(a)−1 at 2^a | `proofs/results_2026-12-06b.md` §7; `reviews/ANS-075-codex-terminal-values.md` §5, Proposition 5.2; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Packing (2^a,3^b) into a no-ones partition z of the same mass: L(z) ≤ b ≤ H(z) and b ≡ L(z) mod 2, with L,H defined in the summary | `proofs/results_2026-12-06b.md` §8; `reviews/ANS-075-codex-terminal-values.md` §6, (6.1); referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Avoiding a two-twos merge: exact residue-class survivor set and zero Möbius sum for a ≥ 2, a+b ≥ 3 | `proofs/results_2026-12-06b.md` §8; `reviews/ANS-075-codex-terminal-values.md` §6, Proposition 6.1; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Avoiding a two-threes merge: survivors are exactly the no-ones partitions of mass 2a+3b with b odd parts; zero Möbius sum for b ≥ 2, a+b ≥ 3 | `proofs/results_2026-12-06b.md` §8; `reviews/ANS-075-codex-terminal-values.md` §6, Proposition 6.2; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Universal elementary chain bound: a(n) ≤ K!(K−1)!, K = Ω(n), n > 1 | `proofs/results_2026-12-06b.md` §9; `reviews/ANS-077-codex-general-n.md` Theorem 1; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Elementary bounded-exponent theorem: e_i ≤ E ⇒ a(n) ≤ E^{2K}n²/K ≤ n^{2+2 log₂ E}/K and a(n) ≤ C_E n²/K, with an explicit effective C_E; follows from the chain count | `proofs/results_2026-12-06b.md` §9; `reviews/ANS-077-codex-general-n.md` Theorem 2; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Cube-free bound: a(n) ≤ n²/Ω(n), hence a((p_1⋯p_r)²) ≤ (p_1⋯p_r)⁴/(2r) for arbitrary distinct primes | `proofs/results_2026-12-06b.md` §9; `reviews/ANS-077-codex-general-n.md` Theorem 3; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Directional core packing: deleting one fixed prime gives an order isomorphism with exact transverse filling; deleting all singletons gives a packing model but not the scalar survivor rule | `proofs/results_2026-12-06b.md` §10; `reviews/ANS-077-codex-general-n.md` “The vector core construction”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Directional survivors: equal-length survivors are unit bumps, forbidden exactly by consecutive exponents in one transverse fiber (at least two prime factors) | `proofs/results_2026-12-06b.md` §10; `reviews/ANS-077-codex-general-n.md` Lemma 4; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Directional assembly: exact local recurrence and finite signed-walk unrolling, with fewer-core-part merge corrections (at least two prime factors) | `proofs/results_2026-12-06b.md` §11; `reviews/ANS-077-codex-general-n.md` Lemma 5; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Directional walk bound: Σ_y \|W(ν,y)\| R^{−h} ≤ [x(R+1)/(R−C_x)]^{d(ν)}, x > 1, R > C_x = 1+1/(x−1)+x²; in particular 14^{d(ν)} at R = 6, with no dimension factor | `proofs/results_2026-12-06b.md` §12; `reviews/ANS-077-codex-general-n.md` Theorem 6; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Vector-extension counterexamples: simultaneous deletion, other-coordinate increments, consecutive total degrees, and noncontiguous fiber ordering fail; explicit witnesses in the summary | `proofs/results_2026-12-06b.md` §13; `reviews/ANS-077-codex-general-n.md` “Exact counterexamples to other extensions”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Shuffle bounds: Sh(e) ≤ H(n) ≤ 2^{K−1}Sh(e), H(n) ≤ n^ρ, ζ(ρ)=2; the exponential-times-H and exponential-times-Sh conjectures are equivalent | `proofs/results_2026-12-06b.md` §14; `reviews/ANS-077-codex-general-n.md` “The appropriate conjectural scale”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional color/product transfers give exponents ρ+log₂ B and ρ+log₂(DB) if S(k) ≤ B^k; product transfer with D=1 is false at five distinct primes (150 > 120); squarefree factorial growth rules out C^K alone | `proofs/results_2026-12-06b.md` §14; `reviews/ANS-077-codex-general-n.md` “The appropriate conjectural scale”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Residual equivalence: B_{e,i} ≤ a(n) ≤ H(n)14^K B_{e,i} ≤ n^{ρ+log₂14}B_{e,i}; for ω(n) ≥ 2 a polynomial bound is equivalent to min_i B_{e,i} ≤ n^b uniformly, using the corrected empty-maximum convention | `proofs/results_2026-12-06b.md` §14; `reviews/ANS-077-codex-general-n.md` “The exact remaining assembly gap”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two-size cancellation: Σ_{t=0}^{min(a,b)} μ(r^{a−t},s^{b−t},(r+s)^t)=0 for positive r ≠ s and a,b ≥ 1; simultaneous monochromatic-merge upper sets intersect in the double-merge upper set | `proofs/results_2026-12-06b.md` §15; `reviews/ANS-081-codex-repeated-size.md` §2, Theorem 2.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Collision-free two-color interval: with g=gcd(r,s), the scalar and colored intervals are isomorphic if a < s/g or b < r/g | `proofs/results_2026-12-06b.md` §16; `reviews/ANS-081-codex-repeated-size.md` §3, Proposition 3.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Closed exceptional-part recursion: distinct candidates from exceptional groupings and zero/one attachments, with an exact coefficient test excluding arithmetic collisions; strictly decreases total length | `proofs/results_2026-12-06b.md` §17; `reviews/ANS-081-codex-repeated-size.md` §4, Theorem 4.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Elementary scalar chain bound: \|μ(z)\| ≤ N!(N−1)! for every nonempty partition of length N | `proofs/results_2026-12-06b.md` §18; `reviews/ANS-081-codex-repeated-size.md` §5.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| At most J ≥ 1 exceptional parts plus one repeated size: \|μ(z)\| ≤ [J(J+1)]^{ℓ(z)−1}, uniform in all sizes; two-size strips use J=min(a,b) | `proofs/results_2026-12-06b.md` §18; `reviews/ANS-081-codex-repeated-size.md` §5.2, Theorem 5.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform repeated-multiplicity growth: for j normalized exceptions and c > ρ_j = 1/(2^{1/j}−1), \|μ(p_1,…,p_j,s^m)\| ≤ A_j(c)c^m with explicit size-independent constants; convergence for \|t\| < 2^{1/j}−1 | `proofs/results_2026-12-06b.md` §19; `reviews/ANS-081-codex-repeated-size.md` §5.3, Theorem 5.2; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Pointed residue formula (prior mechanism): one part nondivisible by q ≥ 2 and M other parts with multiplicities c_i gives μ = (−1)^M M!/Π c_i! | `proofs/results_2026-12-06b.md` §20; `reviews/ANS-081-codex-repeated-size.md` §6; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Pointed rational families: for distinct q-divisible repeated sizes r,s and j fixed exceptions with exactly one nondivisible occurrence and no overlap of other exceptions with r,s, the series is (−1)^{j−1}(j−1)!/Π e_i! · (1+x+y)^{−j} | `proofs/results_2026-12-06b.md` §20; `reviews/ANS-081-codex-repeated-size.md` §§6.1–6.2; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Per-part bases must diverge: C_d ≥ d−1 for d distinct sizes, even with a prefactor depending on a fixed terminal size set; exact balanced-multinomial family | `proofs/results_2026-12-06b.md` §21; `reviews/ANS-081-codex-repeated-size.md` §7.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Necessary mass base: T_0(n) ≤ D^n for all n ≥ 2 implies D ≥ 4^{1/5} | `proofs/results_2026-12-06b.md` §21; `reviews/ANS-081-codex-repeated-size.md` §7.2; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| No constant insertion factor, even after adding one to absolute values: zero-value and powers-of-two counterexamples | `proofs/results_2026-12-06b.md` §21; `reviews/ANS-081-codex-repeated-size.md` §7.3; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform absolute survivor majorant fails: C^{−j}B_j(C+1)−1 is unbounded for every fixed C > 0; its one-pair contribution already diverges | `proofs/results_2026-12-06b.md` §22; `reviews/ANS-081-codex-repeated-size.md` §9.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional replacement: \|μ(z)\| ≤ L^{ℓ(z)}ord(z) on no-ones partitions would imply their total absolute mass at n is ≤ (φ√L)^n; the premise remains conjectural | `proofs/results_2026-12-06b.md` §22; `reviews/ANS-081-codex-repeated-size.md` §9.3; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Separating-part formula: if v ∉ {Σ ε_i u_i : ε_i ∈ {−1,0,1}}, then μ((v, u_1, …, u_r), (k)) = (−1)^r r!/Π m_s! | `reviews/ANS-073-codex-walk-bound.md` §4.1 | paper proof (Codex; refereed by Claude) |
| Exactly one part not divisible by d: μ = (−1)^r r!/Π m_s!, e.g. μ((2^a, 4^b, 3), (2a+4b+3)) = (−1)^{a+b} C(a+b, a); total mass of this family 2^{⌊k/d⌋} (d ∤ k); vector version with coordinate moduli, mass 2F(N) | `reviews/ANS-071-codex-blind-attack.md` §2–§3; `reviews/ANS-073-codex-walk-bound.md` §6.2 | paper proof (Codex; refereed by Claude) |
| a(n) ≤ S(τ(n) − 1) (the factorization poset is an upper interval of P_{τ(n)−1}); any realization as an upper interval of some P_K needs K ≥ τ(n) − 2 (K ≥ τ(n) − 1 for squares) | `reviews/ANS-071-codex-blind-attack.md` §5; `reviews/ANS-073-codex-walk-bound.md` §6.1 | paper proof (Codex; refereed by Claude) |
| Elementary bounds: \|μ(x, (k))\| ≤ 2^{ℓ−2}(k−1)!/(k−ℓ)!, S(k) ≤ p(k) 2^{k−2}(k−1)!, a(n) = n^{O(log log n)} | `reviews/ANS-071-codex-blind-attack.md` §6 | paper proof (Codex; refereed by Claude) |
| Chain-count obstruction: (1^{d²}, 2^d) has ≥ d!·Π_{j<d}(j!)² = exp(½ k log k − O(k)) saturated chains to the top | `reviews/ANS-071-codex-blind-attack.md` §7 | paper proof (Codex; refereed by Claude) |
| (M) ∧ (U2) ⇒ S(k) ≤ (2e^c max(√A, B))^k | `reviews/ANS-073-codex-walk-bound.md` §5 | paper proof (Codex; refereed by Claude) |
| Generic cores: μ(ν ∪ 1^m, (k)) = (−1)^{ℓ+m−1}(ℓ+m−1)!/m! (the value is Mirzavaziri–Yaqubi Thm 6; new: the genericity criterion that identifies the intervals) | `proofs/upper_bounds.md` §13 | paper proof |
| Stratum identity: for 2 ≤ v < k and every j, Σ_{z ⊢ k, Σ⌊z_i/v⌋ = j} μ(z, (k)) = 0 | `proofs/upper_bounds.md` §14 | paper proof |
| μ(1^k, (k)) = 0 for k ≥ 3 (vanishing clause of Conjecture 8 for prime powers; apparently already in Babson–Hersh Prop. 5.1 — we give a two-line direct proof) | `proofs/basic.md` §0 | paper proof |
| Cores p^a: the merge layer vanishes; μ(2^a, (k)) = −Σ_{r≥1} μ(3^r 2^{a−r}, (k)) | `proofs/merge_vanishing.md` §1–§2 | paper proof |
| Crosscut identity over merge types | `proofs/crosscut.md` §1 | paper proof |
| μ(ν, (k)) = −Σ_y G(ν, y)·X̃(y, (k)) | `proofs/crosscut.md` §2 | paper proof |
| Balanced-6 theorem: μ_𝒩(4^d 3^b 2^c, 6^a) = (−1)^b C(a+c, b) T(c+d, c); μ(2^a 1^{4a}, (6^a)) = Catalan C_a | `proofs/basic.md` §4 | paper proof (single reading) |
| 2-saturated reduction; exact recursion for bins of any size v | `proofs/basic.md` §3, §5 | paper proof (single reading) |
| Two large parts: exact gap recursion with one defect | `proofs/two_large_parts.md` | paper proof |
| Peak rule for the rows on {4,5,6}^a | `conjectures.md` §1 | conjecture (all 80 shapes with a ≤ 6) |
| Dominant-part formula μ(x, (k)) = (−1)^{ℓ−1}(ℓ−1)!/Π c_i! (special case of the separating-part formula below) | `reviews/ANS-073-codex-walk-bound.md` §4.1; `proofs/basic.md` §0 | paper proof (Codex; refereed by Claude) |
| a(16) = a(81) = 4, a(36) = a(64) = 10 (agree with Mirzavaziri–Yaqubi and the Left to Solve statement, not with the OEIS listing 5, 5, 11, 11) | `compute/mu_ind.py` | numerical |
| Exact S(k), S±(k), max\|μ\| for k = 1..69 (k = 61 omitted until an independent cross-check is done) | `data/S_table.tsv` | numerical |

## Negative results

Each with its concrete counterexample in `negative_results.md`:

1. R2.H1 (sign alternation) is false: n = 93312 = 2^7·3^6, μ = −57 (§1). That sign alternation fails for
   integer partitions is due to Ziegler (1986); for prime powers our first explicit failure is at k = 22.
2. R2.H2 (sub-additivity of signed sums) is false at n = 2^42, 2^43, 2^44 (§2).
3. The sign clause of Conjecture 8 fails at n = 93312, a smaller counterexample than 2^7·3^7 (§3).
4. No local split/merge involution on merge chains: three chains 322 → 63 at k = 10 (§4).
5. Lemma (I) "inv ≤ C·r on critical chains" is false: x = 2³1^n, inv ≈ r²/8 (§5).
6. Key injectivity for critical chains fails at k = 16 (x = 4·3·2⁴·1) (§6).
7. The lexicographic Morse route cannot give C^k: skippable-chain counts have per-step rate 2.67 → 4.30 for
   k = 20 → 60 (§7).
8. Convolution submultiplicativity fails for ν = (2,2) (§8).
9. Shift invariance fails for cores with three or more parts (§9).
10. "D_ℓ ≤ C^ℓ" fails on staircase cores (§10).
11. "y_a^{1/a} → e" is doubtful: Δ ln y_a exceeds 1 from a = 13 on (§11).

## Open

- **R1.H1** (S(k) ≤ C^k) and the root problem (a(n) ≤ n^c) are open.
- What remains after the proved reductions: it is enough to prove T_0(n) ≤ D^n for all n ≥ 2, where
  T_0(n) is the largest absolute top Möbius value over partitions of n without ones. Dilation gives
  B_k ≤ S(k) ≤ p(k)T_0(2k), so exponential bounds for T_0, the at-most-one-one terminal maximum,
  B_k, and S(k) are equivalent. If T_0(n) ≤ D^n, then S(k) ≤ (2D²)^k. The walk theorem
  controls the walk factor but does not prove the terminal bound. Two exceptional parts are explicit;
  fixed exceptional count has uniform exponential bounds, but (2^a, 3^b) with both multiplicities
  unbounded remains open. For general integers, bounded prime exponents satisfy the elementary bound
  a(n) ≤ C_E n²/Ω(n), with C_2 = 1; unbounded exponents remain open. The scale
  a(n) ≤ C^{Ω(n)}H(n) is conjectural (H counts ordered factorizations).
  See `proofs/results_2026-12-06b.md`, including its corrections to ANS-077 and “What remains”.
  The terminal ordering majorant is false (287 > 276); an exponential loss in the ordering count is
  an unproved sufficient replacement. (M), (U2), (W1), and the unresolved range of (W2) retain
  their stated status in `conjectures.md`.
- The data (`data/S_table.tsv`): log₂ S(k)/k rises from 0.78 (k = 22) to 1.02 (k = 44) and about 1.22 (k = 67),
  with jumps of the step ratio near k = 23 and 45; the step ratio is about 2.0 at k = 69. The data do not decide
  between exponential and superexponential growth.

## Layout

- `proofs/`: paper proofs (each file headed by its status).
- `negative_results.md`, `counterexamples.md` (the R2 counterexamples in detail), `conjectures.md`.
- `data/`: `S_table.tsv` (exact S(k)), `y_a.tsv` (balanced-core growth), `h2_table.md`, per-core columns
  (`coredata_12_40.json`, `cM_*.txt`), the peak-rule rows (`rows_all.txt`), the skippable-chain counts
  (`skipdp_out.txt`) and the Morse-matching tables (`morse/`).
- `compute/`: the programs behind each table and claim; `compute/README.md` has a one-line usage note per program.
- `reviews/`: reports by OpenAI Codex, the earlier referee report by Claude, and the separate Codex
  referee reports ANS-082, ANS-084, and ANS-087. The six additional copies preserve their line numbers;
  corrections and a self-contained statement inventory are in `proofs/results_2026-12-06b.md`.
- `compute/referee/`: the referee's independent check programs and their outputs.

## License and credits

Apache License 2.0 (LICENSE). See NOTICE. Produced with Claude (AI-assisted); the walk bound
(`proofs/walk_bound.md`) and the results credited to `reviews/ANS-071…`, `reviews/ANS-073…` were first found by
OpenAI Codex and refereed by Claude. The additional reports ANS-075, ANS-077, and ANS-081 were found by
OpenAI Codex and refereed by separate OpenAI Codex runs (ANS-082, ANS-084, and ANS-087); the publication
summary and patch were edited by Codex, with publication check by Claude. The reports preserve the
referees' reading-independence qualifications. All are paper proofs, not machine-checked; no human has
checked them. The human owner of this repository decided to publish it.
