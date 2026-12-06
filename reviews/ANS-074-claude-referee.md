# ANS-074 — Referee report on ANS-071 and ANS-073 (A369713)

Referee: Claude (Anthropic), 2026-12-06 (JST, from `TZ=Asia/Tokyo date`: started 19:50, report written after 19:58).
Independence: for ANS-073 §2 every step was derived before reading the author's justification of it; the
numerical checks use two programs written from the definitions in `proofs/upper_bounds.md` (not from Codex code):
`compute/referee/check_w2.py` and `compute/referee/check_formulas.py` (outputs next to them).
The authors' programs were not run or copied.

Line numbers refer to `reviews/ANS-073-codex-walk-bound.md` (A73:) and `reviews/ANS-071-codex-blind-attack.md` (A71:).

## Summary

| item | verdict |
|---|---|
| ANS-073 §2, Theorem (2.1) = (W2) for R > C_x | **CORRECT** (two minor omissions, both repaired below) |
| constants (2.5): R = 6, c = 14; R = 5.22, c = 14151 | **CORRECT** (exact arithmetic re-done) |
| does it prove (W2) of `conjectures.md`? | **Yes for every C > min_x C_x ≈ 5.2193** (in particular C ≥ 5.22); the range 2.5 ≤ C < 5.22 stays open, as ANS-073 says |
| ANS-073 (3.3)–(3.6) (assembly with the new walk bound; B_k ≤ S(k)) | **CORRECT** |
| ANS-073 §4.1 separating-subset-sum formula (4.2), (4.3) | **CORRECT** (one implicit step made explicit below) |
| ANS-073 §5 (M) ∧ (U2) ⇒ S(k) ≤ (2e^c max(√A,B))^k | **CORRECT** |
| ANS-073 §6.1 Theorem (6.2): K ≥ τ(n) − 2 (τ(n) − 1 for squares) | **CORRECT** |
| ANS-073 §6.2 (6.3), (6.4) | **CORRECT** |
| ANS-071 §2 (2), (3) | **CORRECT** |
| ANS-071 §3 T_d(k) = 2^{⌊k/d⌋} | **CORRECT** |
| ANS-071 §4 (6), (7), (9), (10), a(n) ≤ n² with a simple prime | **CORRECT** (prior work: Mirzavaziri–Yaqubi) |
| ANS-071 §5 a(n) ≤ S(τ(n) − 1), interval isomorphism (11) | **CORRECT** |
| ANS-071 §6 (14)–(18), S(k) ≤ p(k) 2^{k−2}(k−1)! | **CORRECT** |
| ANS-071 §7 chain-count obstruction (20)–(21) | **CORRECT** |

No item was found WRONG.

## 1. ANS-073 §2 line by line

### 1.1 Is the statement our (W2)?

- A73:42 "within each equal-value block, the selected coordinates form a suffix": a canonical representative of
  a multiset step (bump t_v of the m_v parts of value v). This is a bijection with the multiset steps of
  `upper_bounds.md` §9 (survivors z = y + e "as multisets"). Same objects. **CORRECT.**
- A73:42 "allowed when it does not bump parts of two consecutive sizes": this is exactly the survivor rule of §9
  (y ⊔ (2) ≰* y + e), by Lemmas 3–5 of `upper_bounds.md`, re-proved in A73:194–198. I also checked it by brute-force
  bin packing for every unit bump from every core reached in the walks up to k = 36: 731,154 steps, 0 mismatches.
- A73:44–50: terminal = mass k − 1 or k; intermediates y_i (i < r) of mass ≤ k − 2; endpoint mass ≤ k; empty walk
  counts 1. Lemma 9.1 of `upper_bounds.md`: "every y_i nonterminal for i < r and |y_r| ≤ k", nonterminal =
  k − |y| ≥ 2. Identical, terminal endpoints included. **CORRECT.**
- d(ν) = number of distinct part sizes, h = |y| − |ν|: as in `conjectures.md` §4.
- Difference from `conjectures.md`: the conjecture is stated "for C ≥ 2.5"; the theorem holds for every
  R > C_x for some x > 1, i.e. R > min_{x>1}(1 + 1/(x−1) + x²) ≈ 5.2193 (minimum near x ≈ 1.565). The constant
  c = x(R+1)/(R − C_x) depends on R and blows up as R ↓ 5.2193. So (W2) is proved for C ≥ 5.22 (c = 14151) and
  C ≥ 6 (c = 14), not for 2.5 ≤ C < 5.22.

### 1.2 Inequality (2.2): A_h ≤ x^d C_x^h for the untruncated sum

My own derivation (done before reading A73:81–116): W_∞(ν, y) is a signed walk count over all of 𝒩, so the
involution of `upper_bounds.md` §5 applies with no constraint set at all; its fixed points are single-move walks
with forced descents, all of sign (−1)^h; hence |W_∞(ν, y)| = #fixed walks ending at y, and the test function
x^{m(s)} with m = number of block tops above the last moved index gives Σ_{s→s'} x^{m(s')} ≤ C_x x^{m(s)}.
At the start no index has been moved, so m = number of block tops = d(ν). Hence A_h ≤ x^{d} C_x^h. This is what
A73 writes.

- A73:83–87 (split): **CORRECT.** Omitted but true: E ∖ {max E} is again a suffix selection in the new state
  (the block of i = max E loses its top i, and E ∖ {i} is a suffix of the rest), and max E is a block top
  (it is the top of the highest block touched).
- A73:89–99 (interference, split direction): **CORRECT** (same argument as `upper_bounds.md` §5 fact 3).
- **GAP (minor, repaired).** A73:89 says "The only possible obstruction ... is interference one step earlier"
  but treats only the case where the operation at t is a split. If the operation at t is a merge of {j}, E into
  {j} ∪ E, one must also show that no merge becomes available at t − 1. Repair: step t − 1 is a singleton {j'}
  (otherwise a split at t − 1 would have been first); a merge at t − 1 would need j' > j and {j'} ∪ {j} ∪ E
  allowed; then {j', j} is allowed (forbidden is monotone under enlarging the bump set), so {j'} and {j} were
  already mergeable at t − 1, contradicting the choice of t. Also needed and true: a merge and a split cannot both
  be available at the same t (merge needs step t singleton, split needs it non-singleton), and operations at
  positions < t − 1 only look at unchanged steps. `upper_bounds.md` §5 contains this ("merge direction is safe by
  monotonicity"); the clean proof in the staging folder states it.
- A73:101 (fixed points, unique descent target): **CORRECT.** A surviving descent j → i < j has q_i = q_j − 1 and
  i a block top after the j-move, so i is the top of the block of value q_j − 1; unique.
- A73:103–114 (test function): **CORRECT.** Repeat: top status of indices > prev depends only on their values,
  unchanged, so m' = m. Ascent to the r-th top above prev: m' = m − r. Descent from j to i: new tops above i
  are among {j − 1, j} (indices i+1..j−1 now form one block of value q_j, j has q_j + 1), the tops above j are
  unchanged, so m' ≤ m + 2. Hence the factor 1 + Σ_{r≥1} x^{−r} + x² = C_x.
- A73:116 initial m = d, endpoint weights ≥ 1: **CORRECT.**

Numerical: max over all ν, k ≤ 36, h of A_h / (1.5^d 5.25^h) = 0.667 (attained at h = 0, ν = (2)).

### 1.3 Terminal truncation (2.3)

My derivation: masses strictly increase along a walk, so for an endpoint of mass ≤ k − 1 all intermediates have
mass ≤ k − 2 (W_k = W_∞); for an endpoint z of mass k, an unrestricted walk violates the restriction iff its
penultimate state u has mass k − 1, and then the last step is a singleton (mass +1). Removing those walks:
W_k(ν, z) = W_∞(ν, z) − Σ_u (−1)·W_∞(ν, u) = W_∞(ν, z) + Σ_u W_∞(ν, u). A73:118–131 is the same. **CORRECT.**
Checked numerically (W_k = W_∞ below mass k) in every case up to k = 36.

### 1.4 The estimate (2.4) and (2.1)

- H ≤ 1: only the identity walk; sum = 1 ≤ RHS. **CORRECT.**
- A73:135 "After total increase h, the number of distinct sizes is at most d + h": a step bumping s parts creates
  at most one new size per bumped value, so at most s new sizes. **CORRECT.** Consequently the number of
  singleton steps out of u (one per block top) is d(u) ≤ d + H − 1.
- (2.4): Σ_{h≤H} A_h R^{−h} ≤ x^d/(1 − q); the correction is ≤ Σ_{|u|=k−1} d(u)|W_∞(ν,u)| R^{−H}
  ≤ (d + H − 1) x^d C_x^{H−1} R^{−H} = x^d (d + H − 1) q^{H−1}/R. Then (H − 1)q^{H−1} ≤ q/(1 − q) and
  q^{H−1} ≤ 1. **CORRECT.**
- A73:153–157: a = 1/(1−q) + q/((1−q)R) ≥ 1, b = 1/R, a + b = (R+1)/((1−q)R) = (R+1)/(R − C_x); for d ≥ 1,
  a + bd ≤ a^d + d a^{d−1} b ≤ (a+b)^d. **CORRECT.** For d = 0 (empty core) the sum is exactly 1 (A73:68).
- Constants: x = 3/2 gives C_x = 1 + 2 + 9/4 = 21/4 and x(R+1)/(R−C_x) = (3/2)(7)/(3/4) = 14 at R = 6.
  x = 39/25: C_x = 45669/8750, R = 261/50 = 45675/8750, R − C_x = 6/8750 = 3/4375, and
  (39/25)(311/50)(4375/3) = 28301/2 = 14150.5 < 14151. Monotonicity in R is clear (each term is R^{−h}).
  **CORRECT.**
- Remark (sharper form, same proof): Σ_y |W_k(ν,y)| 6^{−h} ≤ (3/2)^d (55 + d)/6.

### 1.5 Numerical test (my program, from the definitions)

`check_w2.py`, all nonempty cores ν and all k with |ν| ≤ k ≤ 36 (99,096 pairs (ν, k); every endpoint y of mass
≤ k):

| R | worst Σ/c^{d(ν)} | where | max Σ^{1/d} |
|---|---|---|---|
| 6, c = 14 | 0.0862 | ν = 2^ℓ (all ℓ), Σ = 1.2069 | 1.208 (ν = 4³3³2³, k = 36) |
| 5.22, c = 14151 | 8.8·10^{−5} | ν = 2^ℓ, Σ = 1.2483 | 1.250 (same ν) |
| 2.5 (open range; data only) | Σ = 24.39 at ν = (7,6,5,4,3,2), k = 36 | | 2.08 (ν = 3⁴2⁴) |

So the proved constants are very far from tight (observed Σ ≈ 1.25^d at R = 5.22), consistent with
earlier exploratory data. No violation.

The assembly identity (Lemma 9.1) itself, with M(y) computed directly from the A-trick survivors in P_k and W_k
from my DP, holds for every core ν at every k ≤ 20 (0 failures; M(y) ≠ 0 in 99 of 490 nonterminal cases for
k ≤ 16, so the test is not vacuous; e.g. M_9(3,2,2) = −1, as A73:372 says). My μ reproduces S(k) of
`data/S_table.tsv` for k ≤ 20.

## 2. ANS-073 §3: what the walk bound gives

(3.1)–(3.3): **CORRECT** (this is `upper_bounds.md` §9; A73:194–198 is a correct short re-proof of Lemmas 3–5).
(3.4): |c_ν(k − |ν|)| ≤ Σ_y |W_k(ν,y)| B_k ≤ 6^{k−|ν|} B_k Σ_y |W_k| 6^{−(|y|−|ν|)} ≤ 14^{d(ν)} 6^{k−|ν|} B_k,
using |y| ≤ k. **CORRECT.** (3.5) with d(d+3)/2 ≤ k and p(k) ≤ e^{2√(2k)}: **CORRECT.** B_k ≤ S(k):
**CORRECT** (distinct cores z give distinct partitions z ∪ 1^{k−|z|} of k). A73:250 (c_∅ = 0 for k ≥ 3):
`basic.md` §0.

## 3. Other PROVED items

### ANS-073
- **§4.1 (4.1)–(4.2): CORRECT.** Implicit step (A73:293), made explicit: the marked value of a coarsening y is
  independent of the grouping. If two groupings put v into blocks of sums b ≠ b', then b' is also the sum of a
  block T not containing v in the first grouping, and b' = v + Σ_S u with S the other members of v's block in the
  second; T and S may overlap, but v = Σ_T u − Σ_S u = Σ_{T∖S} u − Σ_{S∖T} u has the form Σ ε_i u_i, contradicting
  (4.1). The same argument shows the marked value occurs once in y. The involution (split b into b_0 and b − b_0 /
  absorb the last word letter) is then well defined on [z, (k)] for every z ≥ x and reverses sign.
  Numerical: every x ⊢ k ≤ 18 and every distinguished value satisfying (4.1): 889 cases, 0 failures.
  It contains the dominant-part formula (v > Σ u), which `basic.md` §0 lists as numerical only: 356 dominant
  cases rechecked, 0 failures. (4.3) = ANS-071 (5), see below.
- **§5 (5.3): CORRECT.** k' = k is always in the window because |ν| ≥ 2ℓ; with A, B ≥ 1 and D = max(√A, B):
  e^{c|ν|} A^ℓ B^{k'−2ℓ} ≤ e^{ck} D^{k'} ≤ (e^c D)^k; p(k) ≤ 2^{k−1}; c_∅ = 0 for k ≥ 3; k ≤ 2 direct.
  Note: A, B ≥ 1 is an added hypothesis (harmless: (U2) with A < 1 or B < 1 implies it with A, B replaced by 1).
- **§6.1 Theorem (6.2): CORRECT.** Coatoms of the factorization poset: ⌈τ/2⌉ − 1 (checked n ≤ 2000); coatoms of
  an upper interval [x, (K)] are coatoms of P_K lying in it (an element strictly between would lie in the
  interval); P_K has ⌊K/2⌋. Only upper intervals are covered, as stated.
- **§6.2 (6.3)–(6.4): CORRECT.** Numerical: all n ≤ 2000 with ≥ 2 primes and all moduli d_i ∈ {1,2,3} with
  α ∉ L: 138,431 pointwise values and 29,506 masses, 0 failures.

### ANS-071
- **§2 (2), (3): CORRECT** (the d-divisibility hypothesis is a special case of (4.1); every coarsening keeps
  exactly one part ≢ 0 mod d). Numerical: all x ⊢ k ≤ 18, all d: 550 cases; (3): all 2a + 4b + 3 ≤ 18; 0 failures.
- **§3 T_d(k) = 2^{⌊k/d⌋}: CORRECT** (v = k − dj ≥ 1 automatically since d ∤ k). All k ≤ 18, d ∤ k: 113 cases.
- **§4: CORRECT; prior work** (Mirzavaziri–Yaqubi; the README already says so). F(M) ≤ M² by induction,
  a(qM) ≤ 2M² ≤ (qM)². Numerical: pointwise (6) for all n ≤ 2000 with a simple prime (15,860 values),
  a(qM) = 2F(M) and a ≤ n² (1,922 n), a(p^a q) = 2^a included.
- **§5 (11), (12): CORRECT.** E is injective on the divisor box, every group sum lies in the box, so an integer
  part determines its vector; integer coarsening ⇔ vector coarsening. Numerical: for all n ≤ 2000 with
  τ(n) − 1 ≤ 16 the up-set of x_0 in P_K has exactly as many elements as the factorization poset and the same
  absolute Möbius mass (1,856 n); a(n) ≤ S(τ(n) − 1) for τ(n) − 1 ≤ 18 (1,889 n).
- **§6 (14)–(18): CORRECT.** Covers are pairwise merges; covers of a partition ≤ C(d,2) + t ≤ k − ℓ + 1 since
  k − ℓ ≥ C(d,2) + C(t,2) and t − C(t,2) ≤ 1; product of branchings along a saturated chain ≤ (k−1)!/(k−ℓ)!;
  each saturated chain has 2^{ℓ−2} subchains through both ends. Numerical: (17) for all x ⊢ k ≤ 18 (1,578 cases),
  (18) for k ≤ 18. Also confirmed μ((1^18, 2^3), (24)) = 1581 > C(21,3) = 1330 (A71:19).
- **§7: CORRECT.** Distinct Young-diagram histories give distinct partition chains (parts 2 + λ_i recover λ);
  diagonal-by-diagonal fillings give d!·Π_{j<d}(j!)²; log L_d = d² log d − O(d²) = ½ k_d log k_d − O(k_d).
  Numerical: saturated chains from (1^{d²}, 2^d): 1, 69, 1,898,957 for d = 1, 2, 3 (≥ L_d = 1, 2, 24).

## 4. What (W2), now proved, buys

1. `upper_bounds.md` Lemma 9.2 is superseded: the terminal factor 2^{ℓ(ν)} and the factor x^{ℓ(ν)} are replaced
   by a factor exponential in d(ν) ≤ √(2k), for the *sum* over endpoints. The conditional "Consequence" after
   Lemma 9.2 becomes: if |M_k(y)| ≤ B and |c_z| ≤ B for all nonterminal y and terminal z, then
   |c_ν(k − |ν|)| ≤ 14^{d(ν)} 6^{k−|ν|} B, hence S(k) ≤ 6^k e^{O(√k)} B_k, and B_k ≤ S(k). Note: the old
   consequence (2p(k) 2^ℓ x^ℓ C^k B^k with ℓ ≤ k/2) was already exponential, so qualitatively "B_k ≤ D^k ⇒
   S(k) ≤ C^k" was already available; what is new is the base (6, or any R > 5.2193, instead of about 9.2) and the
   clean equivalence S(k) ≤ C^k for some C ⇔ B_k ≤ D^k for some D.
2. **Theorem 12.1 becomes polynomial-free (unconditional).** Same induction on ℓ, using (2.5) instead of
   Lemma 9.2 and the count (k+1)^ℓ: |μ(ν ∪ 1^m, (|ν|+m))| ≤ D'_ℓ 6^m with D'_1 = 1,
   D'_ℓ = 14^ℓ max(N_ℓ D'_{ℓ−1}, T_ℓ), N_ℓ = Bell(ℓ) 2^ℓ, T_ℓ = 2^ℓ((ℓ+1)!)², independent of k. Likewise with
   base 5.22 and 14151^ℓ, or any base R > 5.2193. For ℓ = 2 this gives |μ((p,q) ∪ 1^m, (k))| ≤ 28224·6^m
   (no polynomial; Theorem 11.1 keeps the better base 5.22 with a polynomial). D'_ℓ is still superexponential
   in ℓ because of N_ℓ and T_ℓ.
3. Conjecture (W2) of `conjectures.md` becomes a theorem for C ≥ 5.22 (and any C > 5.2193); (W1) and (W2) for
   2.5 ≤ C < 5.22 remain conjectures. The dominant-part formula (`basic.md` §0, listed as numerical) becomes a
   paper proof via ANS-073 §4.1.
4. Nothing about S(k) or a(n) becomes unconditional. **Smallest missing statement:** there is D with
   (T) |μ(z, (k))| ≤ D^k for every partition z of k with at most one part equal to 1, and
   (Mc) |M_k(y)| ≤ D^k for every core y with |y| ≤ k − 2, where M_k(y) is the signed sum of μ(z,(k)) over the
   A-trick survivors z of y ∪ 1^{k−|y|} with fewer non-one parts than y.
   Both are necessary (each is ≤ S(k)) and together sufficient (S(k) ≤ 6^k e^{O(√k)} D^k). Since the merged
   survivors are again values of the same column, (Mc) needs cancellation among them; the ℓ-induction of item 2
   only gives superexponential constants.

## 5. Not verified

- ANS-071/073 numerical claims beyond the items above (S(k) to k = 45 or 70, S(45), the ratio 11.82 for (M)).
- My checks of the walk bound stop at k = 36; formula checks at k ≤ 18 (P_k) and n ≤ 2000.
- ANS-073 §6.3 counterexamples and the (CT)/(WC) implications were read and look right (a(6) = 2, a(12) = 4,
  a(36) = 10 recomputed) but were not part of the requested list.
- No literature search was done for (2.1) or (4.2).

---

Copy prepared for publication: internal file paths were replaced by neutral descriptions (line numbers are unchanged); the mathematical text is unchanged. Not refereed by any human.
