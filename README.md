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
- What remains after the proved reductions: the walk factor of the assembly lemma is now controlled
  (`proofs/walk_bound.md`), so S(k) ≤ C^k is equivalent to a uniform exponential bound on B_k, i.e. on
  (T) the values μ(z, (k)) for partitions z of k with at most one part 1 and (Mc) the merge corrections
  M_k(y) (`proofs/walk_bound.md` §4). Equivalently, a bound on the merge layer (the crosscut numbers X̃(y, (k)),
  `proofs/crosscut.md`), or a comparison between cores. Data-supported conjectures that would close the prime
  power case (`conjectures.md`): (M) majorisation by the 2-core with the same number of parts (all cores with
  |ν| ≤ 12 at k ≤ 40, and nine larger cores to k ≈ 45) together with (U2) |c_{2^a}(m)| ≤ A^a B^m (2a + m ≤ 54);
  (W1), and (W2) for weights 2.5 ≤ C ≤ 5.2193 (k ≤ 30–44).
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
- `reviews/`: reports by OpenAI Codex and the referee report by Claude on them.
- `compute/referee/`: the referee's independent check programs and their outputs.

## License and credits

Apache License 2.0 (LICENSE). See NOTICE. Produced with Claude (AI-assisted); the walk bound
(`proofs/walk_bound.md`) and the results credited to `reviews/ANS-071…`, `reviews/ANS-073…` were first found by
OpenAI Codex and refereed by Claude. The human owner of this repository decided to publish it.
