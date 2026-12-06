# The weighted walk bound (W2) for the assembly lemma

> Paper proof, not machine-checked. The idea and the first proof are by OpenAI Codex (`reviews/ANS-073-codex-walk-bound.md`
> §2). The proof was refereed line by line by Claude (Anthropic) (`reviews/ANS-074-claude-referee.md`), who
> added the two small repairs marked **[repair]** below and wrote this version. No human has checked it.

Notation as in `upper_bounds.md` §0, §9. A **core** is a partition with all parts ≥ 2 (the empty core included);
|y| is its size, ℓ(y) its number of parts, d(y) its number of distinct part sizes.

## 1. Definitions

**Unit bumps.** For a core y with distinct values v and multiplicities m_v, a unit bump is a choice of numbers
0 ≤ t_v ≤ m_v, not all 0; it produces the core z obtained by replacing t_v copies of v by v + 1 for every v
(z is a multiset; |z| = |y| + Σ t_v). The bump is **allowed** if the bumped values {v : t_v > 0} contain no two
consecutive integers. By `upper_bounds.md` §3 (Lemmas 3–5) this is exactly the condition y ⊔ (2) ≰* z, i.e.
the unit-bump survivors of the A-trick in §9.

Canonical coordinates: write y sorted increasingly, y = (q_1 ≤ … ≤ q_ℓ). A **block** is a maximal run of equal
values, its **top** is its largest index. A unit bump is represented by the set E of indices obtained by taking,
in each block, the top t_v indices (a suffix of the block). This is a bijection between unit bumps and
suffix-closed index sets, and q + e_E is again sorted. In these coordinates a step is allowed iff no two indices
of E carry consecutive values.

**Walk sums.** Fix k ≥ |ν|. A core y is **terminal** if |y| ∈ {k − 1, k}. Put

    W_k(ν, y) = Σ (−1)^r  over walks ν = y_0 → y_1 → ⋯ → y_r = y of allowed unit bumps
                           with |y_i| ≤ k − 2 for i < r, and |y| ≤ k.

(The empty walk counts 1.) This is the W(ν, y) of the assembly lemma `upper_bounds.md` Lemma 9.1. Let
W_∞(ν, y) denote the same sum without the restriction on intermediate sizes.

For x > 1 put C_x = 1 + 1/(x − 1) + x². Its minimum over x > 1 is ≈ 5.2193 (at x ≈ 1.565).

## 2. Theorem

**Theorem.** Let x > 1 and R > C_x. For every core ν and every k ≥ |ν|,

    Σ_y |W_k(ν, y)| R^{−(|y|−|ν|)}  ≤  ( x(R+1) / (R − C_x) )^{d(ν)}.

In particular (x = 3/2, C_x = 21/4, R = 6):  Σ_y |W_k(ν, y)| 6^{−(|y|−|ν|)} ≤ 14^{d(ν)},
and (x = 39/25, R = 261/50 = 5.22, R − C_x = 3/4375):  Σ_y |W_k(ν, y)| R^{−(|y|−|ν|)} ≤ 14151^{d(ν)} for every
R ≥ 5.22. The proof gives the sharper form x^{d}(a + d/R) with a = (R + q)/((1 − q)R), q = C_x/R; for R = 6,
x = 3/2 this is (3/2)^{d}(55 + d)/6.

This proves conjecture (W2) of `conjectures.md` for every weight C > 5.2193 (with a constant depending on C).
(W2) for 2.5 ≤ C ≤ 5.2193 and (W1) remain open.

## 3. Proof

### Step 1: the sign-reversing involution (untruncated walks)

Represent a walk by its sequence of steps E_1, …, E_r (canonical index sets, each relative to the state before
it). Two operations:

- **split** a step E with |E| ≥ 2 into the two steps {i}, E ∖ {i}, where i = max E;
- **merge** two consecutive steps {j}, E with j > max E into the single step {j} ∪ E, if {j} ∪ E is allowed in the
  state before the j-step.

Rule: let t be the smallest position at which some operation applies (a merge at t uses steps t, t + 1; a split
at t uses step t) and apply it. A merge and a split never both apply at the same t (a merge needs step t to be a
singleton, a split needs it not to be).

(a) *Split is valid.* i = max E is the top of the highest block touched by E, so {i} is a canonical singleton.
After bumping i, the block of i has lost its top and E ∖ {i} is a suffix of what remains, so it is canonical.
Its indices carry the same values as before (only i changed), so it is allowed. Sortedness is preserved.

(b) *Merge is valid.* E is canonical in q + e_j and avoids j; within the old block of j (in q) it is a suffix of
the block minus j, so E ∪ {j} is a suffix in q. Allowedness is part of the condition.

(c) *Split and merge are inverse.* After a split at t, the merge at t applies (i > max(E ∖ {i}) and the union
E is allowed) and gives back E; after a merge at t, step t is a non-singleton and the split at t gives back
{j}, E (j is the maximum).

(d) *The first position does not move.* Operations at positions < t − 1 involve only unchanged steps. Position
t − 1 involves steps t − 1 and t. Step t − 1 is a singleton {j'} (else a split at t − 1 would apply).
- After a **split** at t, the new step t is {i}. A merge at t − 1 would need j' > i, {j', i} allowed. Before,
  no merge at t − 1: so j' < max E = i (impossible, since j' > i), or {j'} ∪ E is forbidden. Interference
  lemma: let q be the state before the j'-step. Since E is allowed (in q + e_{j'}, with the same values on
  E as in q), a consecutive pair in {j'} ∪ E involves j', so some i' ∈ E has q_{i'} = q_{j'} − 1. By sortedness
  q_{j'} − 1 = q_{i'} ≤ q_i ≤ q_{j'}. If q_i = q_{j'}, E contains values q_{j'} − 1 and q_{j'}: forbidden,
  contradiction. Otherwise q_i = q_{j'} − 1 and {j', i} is forbidden, contradiction.
- **[repair]** After a **merge** at t, the new step t is {j} ∪ E with maximum j. A merge at t − 1 would need
  j' > j and {j'} ∪ {j} ∪ E allowed; then the subset {j', j} is allowed (a subset of an allowed set is allowed),
  so the steps {j'}, {j} could already be merged at t − 1, contradicting the minimality of t.

Hence the rule defines an involution on walks with fixed endpoints, changing r by ±1, so

    W_∞(ν, y) = Σ over fixed walks of (−1)^r.

A fixed walk has only singleton steps (no split applies), so r = |y| − |ν| and all fixed walks to y have the
same sign: **|W_∞(ν, y)| = number of fixed walks from ν to y.** In a fixed walk, two consecutive moves j then
i < j ("descent") satisfy q_i = q_j − 1 in the state q before the j-move (otherwise they would merge), and i
must be a block top after the j-move; so i is the top of the block of value q_j − 1. A descent target is
therefore unique.

### Step 2: the test function

A state is (configuration, index of the last moved particle; "none" at the start). Let m be the number of block
tops with index larger than the last moved index (all block tops at the start, so m = d(ν) initially). From a
state, the possible next singleton moves of a fixed walk and their effect on m:

- **repeat** the last index (if it is still a top): the top status of a larger index depends only on its own
  value and the next one, which did not change: m' = m;
- **ascent** to the r-th block top above the last index (r ≥ 1): m' = m − r;
- the unique **descent** j → i: indices i+1, …, j−1 now form one block of value q_j and j carries q_j + 1, so the
  new tops above i are among j − 1 and j, besides the m old ones above j: m' ≤ m + 2.

Hence Σ_{s → s'} x^{m(s')} ≤ (1 + Σ_{r≥1} x^{−r} + x²) x^{m(s)} = C_x x^{m(s)}, and since x^m ≥ 1,

    A_h := Σ_{|y| = |ν| + h} |W_∞(ν, y)|  ≤  number of fixed walks of length h  ≤  x^{d(ν)} C_x^h.     (1)

### Step 3: the terminal truncation

Sizes increase strictly along a walk. If |y| ≤ k − 1, all intermediates have size ≤ k − 2, so
W_k(ν, y) = W_∞(ν, y). If |z| = k, an unrestricted walk violates the restriction iff its penultimate state u has
|u| = k − 1, and then its last step is a singleton. Removing these walks,

    W_k(ν, z) = W_∞(ν, z) + Σ_{|u| = k−1, u → z a singleton step} W_∞(ν, u).                          (2)

### Step 4: summation

Let H = k − |ν|, d = d(ν), q = C_x/R < 1. If H ≤ 1 only the empty walk exists and the sum is 1. If d = 0
(ν empty) there are no steps and the sum is 1. Let H ≥ 2, d ≥ 1.

A step bumping s parts creates at most s new part sizes, so d(u) ≤ d + (|u| − |ν|). A core u has exactly d(u)
singleton steps (one per block top). By (1), (2):

    Σ_y |W_k(ν, y)| R^{−(|y|−|ν|)} ≤ Σ_{h=0}^{H} A_h R^{−h} + R^{−H} Σ_{|u|=k−1} d(u) |W_∞(ν, u)|
                                 ≤ x^d/(1 − q) + (d + H − 1) x^d C_x^{H−1} R^{−H}
                                 = x^d ( 1/(1 − q) + (d + H − 1) q^{H−1} / R )
                                 ≤ x^d ( 1/(1 − q) + (d + q/(1 − q)) / R ),

using q^{H−1} ≤ 1 and (H − 1) q^{H−1} ≤ Σ_{j≥1} q^j = q/(1 − q). The bracket is a + b d with a ≥ 1, b = 1/R and
a + b = (R + 1)/((1 − q)R) = (R + 1)/(R − C_x). For d ≥ 1, a + bd ≤ a^d + d a^{d−1} b ≤ (a + b)^d. ∎

Arithmetic of the two constants: x = 3/2: C_x = 1 + 2 + 9/4 = 21/4, (3/2)·7/(3/4) = 14. x = 39/25:
C_x = 45669/8750, R = 45675/8750, R − C_x = 3/4375, (39/25)(311/50)(4375/3) = 28301/2 < 14151. The left side
decreases in R.

## 4. Consequences

Let B_k be the largest of |M_k(y)| over nonterminal cores y and |μ(z ∪ 1^{k−|z|}, (k))| over terminal cores z
(M_k(y) is the merge correction of `upper_bounds.md` §9). From Lemma 9.1 and the Theorem (R = 6):

- **Assembly bound.** |μ(ν ∪ 1^{k−|ν|}, (k))| ≤ 14^{d(ν)} 6^{k−|ν|} B_k. This replaces Lemma 9.2 and its
  2^{ℓ(ν)} x^{ℓ(ν)} loss. Since d(d + 3)/2 ≤ k and p(k) ≤ e^{2√(2k)}: S(k) ≤ 6^k e^{O(√k)} B_k. Conversely
  B_k ≤ S(k). So **S(k) ≤ C^k for some C ⇔ B_k ≤ D^k for some D.** (Qualitatively the direction ⇐ followed already
  from Lemma 9.2; the theorem improves the base from about 9.2 to 6, or to any R > 5.2193.)
- **Theorem 12.1 without the polynomial factor.** The induction of `upper_bounds.md` §12, with the Theorem in
  place of Lemma 9.2 and of the count (k + 1)^ℓ of endpoints, gives for every core ν with ℓ parts and every m ≥ 0:
  |μ(ν ∪ 1^m, (|ν| + m))| ≤ D'_ℓ · 6^m, D'_1 = 1, D'_ℓ = 14^ℓ max(N_ℓ D'_{ℓ−1}, T_ℓ), with N_ℓ = Bell(ℓ) 2^ℓ and
  T_ℓ = 2^ℓ((ℓ + 1)!)² as in §12. (Merged survivors z of y have fewer parts and |z| ≥ |y|, so
  |M_k(y)| ≤ N_ℓ D'_{ℓ−1} 6^{k−|y|}; terminal values are ≤ T_ℓ; then sum with the Theorem.) The constant no longer
  depends on k; it is still superexponential in ℓ. For two-part cores: |μ((p, q) ∪ 1^m, (k))| ≤ 28224 · 6^m.
- **What remains for S(k) ≤ C^k.** Exactly a uniform exponential bound on B_k: (T) |μ(z, (k))| ≤ D^k for
  partitions z of k with at most one part 1, and (Mc) |M_k(y)| ≤ D^k for all cores y with |y| ≤ k − 2. Each is
  necessary and together they are sufficient.

## 5. Numerical checks (not part of the proof)

Program written from the definitions (`compute/referee/check_w2.py`), independent of the authors' code:

- the packing definition of "allowed" agrees with the consecutive-value rule on 731,154 steps;
- the assembly identity (Lemma 9.1) with M_k(y) computed directly from A-trick survivors holds for every core at
  every k ≤ 20;
- for all 99,096 pairs (ν, k) with |ν| ≤ k ≤ 36 and all endpoints: the largest value of
  Σ_y |W_k| 6^{−h} / 14^{d} is 0.086 (ν = 2^ℓ, sum 1.207), and of Σ_y |W_k| 5.22^{−h} / 14151^{d} is 8.8·10^{−5};
  the largest (Σ_y |W_k| 5.22^{−h})^{1/d} is 1.25. At weight 2.5 (outside the theorem) the largest sum is 24.4
  (ν = (7,6,5,4,3,2), k = 36).
