ANS-155 — b = 3: structure data for Lemmas 1–3 (boundary families, L(y_l), global view)

Written 2026-12-12 (JST from `date`; started about 13:00). The raw files named below are not part of this repository.
No Lean. The runs were done one process at a time.


Notation as in ANS-150/154. Lower intervals are taken in S (the support subposet; L_S ≃ L_V). L(t) =
(0̂, z_t) for z_t = {(p,1),(q,1),(r,1)}, p ≤ q ≤ r. y_{a,l} = {(m,2),(l,1)} with m = a−l. All homology
is integral: element matching (`emorse`), plus an exact Smith form when critical cells remain in two degrees.
"Collapsible" means the matching left no critical cell at all. That is a sequence of elementary collapses to a point.

## 0. Summary

- **Lemma 1, boundary families: candidate recursions found, each of the form "remove a set M of coatoms, the
  rest is collapsible".**
  - Each rule was verified by exhibiting the collapse for every boundary triple with 1 ≤ p and a = p+q+r ≤ 14
    (28 triples).
  - The β-values they imply agree with all 124 computed triples (a ≤ 13, plus four with a = 14).
  - The rules split by q−p exactly as Theorem A (b = 2) does. With them, Lemma 1 would follow by the same induction
    as ANS-154 Thm 3.1, once each "L(t)∖M is contractible" is proved by hand (§1.3 gives the shape).
- **p = 1 (all q, r):** L(1,q,r)∖{(0,q,r)} is collapsible (a ≤ 14). Hence L(1,q,r) ≃ ΣL(q,r), and β = F_q or F_{q−2}
  (checked on all 29 computed p = 1 triples, generic ones included).
- **Lemma 2:** there are explicit one-coatom collapses in two regimes:
  - l ≥ m: L(y_{a,l}) ≃ ΣL(y_{a−1,l−1}), checked for a ≤ 8, with the single exception (a,l) = (6,3);
  - l = 1: L(y_{a,1}) ≃ ΣL(y_{a−1,0}) = ΣV̄_{a−1,2}.
  Together with l = 0 (Theorem A), Lemma 2 reduces to the region **2 ≤ l < m**. There, small cases (a ≤ 8)
  decompose as ΣL(y_{a−1,l}) ∨ ΣL(z), but no coatom set of size ≤ 4 works at a = 9 and 10 (§2).
- **Flagged coatoms (PROVED, short).** For a flagless u and the flagged element (u,1) (u plus a (2,0) block):
  - (0̂,(u,1)) ≃ ΣL(u).
  - Proof: adding the (2,0) block is a closure operator on (0̂,(u,1)) ∖ {(u,0)}, and its image has the minimum
    {(2,0)}, so that set is contractible. Then (F1) applies to the maximal element (u,0).
  So a flagged coatom of L(t) contributes Σ²L(u), and a flagless one contributes ΣL(u).
- Global view (Lemma 3): §3.

## 1. Lemma 1: the boundary families L(p,q,q), L(p,q,q+1)

### 1.1 Betti numbers (integral, top degree a−2 only, torsion-free; `data/lem_*.csv`, `rules.py`)

| p | β(p,q,q) for q = p, p+1, …, p+4 | β(p,q,q+1) for q = p, p+1, …, p+4 |
|---|---|---|
| 0 (= b = 2) | –, 0, 1, 1, 2 | 0, 1, 2, 3, 5 |
| 1 | 0, 1, 1, 2, 3 | 0, 2, 3, 5, 8 |
| 2 | 1, 3, 5, 8, 13* | 3, 8, 13, 21, 34* |
| 3 | 1, 10, 14, 24*, 38* | 6, 24, 38*, 62*, 100* |
| 4 | 5, 32*, 47*, 79*, 126* | 23, 79*, 126*, 205*, 331* |
| 5 | 14*, 103*, 149*, 252*, 401* | 70*, 252*, 401*, 653*, 1054* |

Unstarred entries were computed (a ≤ 13). Starred entries are predictions of the rules. Of these, (2,6,6) = 13,
(3,5,6) = 38 and (4,5,5) = 32 have a = 14, and their rule decompositions were checked geometrically (§1.2). Two
(1,1)-blocks give a contractible interval (β = 0).

Generating functions: for fixed p, put s_p(q) = β(p,q,q+1). The rules give:
- β(p,q,q) = s_p(q−2) for q ≥ p+3;
- s_p(q) = s_p(q−1) + s_p(q−2) for q ≥ p+3.
So Σ_q β(p,q,·) x^q is rational with denominator 1 − x − x² for each p. The initial values s_p(p), s_p(p+1),
β(p,p,p), β(p,p+1,p+1) and β(p,p+2,p+2) are 3, 8, 1, 3, 5 for p = 2; 6, 24, 1, 10, 14 for p = 3; 23, 79, 5, 32, 47 for
p = 4. I found no closed form in p. Exhaustive search for
relations of the form β(t) = Σ β(t−δ) with at most 4 positional shifts δ finds no single formula for a whole family.
The families must be split by q−p, as below.

### 1.2 The rules (each = an explicit coatom set M whose removal leaves a collapsible poset)

The generic step r ≥ q+2 is ANS-154 Thm 3.1. In the rules, "Σ L(u)" comes from a flagless coatom u, and "Σ² L(u)"
from the flagged coatom (u,1).

| family | case | L(t) ≃ |
|---|---|---|
| p = 1 | all q ≤ r | Σ L(0,q,r) ≅ Σ L(q,r) |
| r = q | q ≥ p+3 | Σ² L(p,q−2,q) |
| r = q | q = p+2 | Σ L(p−1,q,q) ∨ Σ² L(p,q−2,q) |
| r = q | q = p+1 | Σ² L(p−2,q,q) ∨ Σ² L(p,q−2,q) (first term absent if p < 2) |
| r = q | q = p | Σ² L(p−2,p,p) |
| r = q+1 | q ≥ p+2 | Σ L(p,q−1,r) ∨ Σ L(p,q,r−1) |
| r = q+1 | q = p+1 | Σ L(p,q−1,r) ∨ Σ² L(p,q−2,r) ∨ Σ L(p,q,r−1) |
| r = q+1 | q = p | Σ² L(p−2,q,r) ∨ Σ² L(p,q,r−2) |

Verification (`checkM.py`, `data/rule_check.txt`): for every boundary t with p ≥ 1 and a ≤ 14, the predicted M
consists of coatoms of L(t), and L(t) ∖ M is collapsible.
- a ≤ 13: 24 triples.
- a = 14: (1,6,7), (2,6,6), (3,5,6), (4,5,5).

Since M is an antichain of maximal elements, (F1) gives L(t) ≃ ⋁_{m∈M} Σ Δ(L_{<m}). The lower intervals are
L(u) (flagless) or ΣL(u) (flagged, §0). Every term on the right has smaller a, so by induction each L(t) is a wedge
of S^{a−2}.

Parallels with Theorem A (ANS-150 A.4), my reading:
- "r = q, q ≥ p+3" is the analogue of L(i,i) ≃ Σ²L(i−2,i).
- "r = q+1, q ≥ p+2" is the analogue of L(i,i+1) ≃ ΣL(i,i) ∨ ΣL(i−1,i+1), applied to the (q,r) pair.
- The extra term in "q = p+1" is the swap effect of Claim 3, now between the p and q blocks.
- The cases q = p and q = p+1 of r = q, which use flagged coatoms of the p-slot, are new.

### 1.3 Other removal sets, and what W looks like

The exhaustive search over all coatom subsets for a ≤ 11 (`cov.py`, `data/coatom_removal*.txt`, readable via
`summarize_cov.py`) lists every minimal M. Often there are several, for example:
- (2,3,4) has 4 minimal sets of size 3;
- (2,2,3) has 4 of size 2;
- (1,q,q), q ≥ 4, also has M = {flagged (1,q−2,q)};
- (2,5,6) also has M = {Σ² L(2,3,6), Σ² L(2,4,5)} (all flagged).

Every minimal M found satisfies Σ_{m∈M} β(L_{<m}) = β(L(t)). For a ≤ 11 the search found no case where a smaller M
would have to work.

For a hand proof in the style of ANS-154: the flagless coatoms in M lie in W(t) (flag lemma). The flagged coatoms
(u,1) lie outside W, in the contractible part L(t)∖W. Removing them therefore changes the contractible piece, so an
argument has to remove them together with the matching part of W. I have not worked this out.

## 2. Lemma 2: L(y_l)

### 2.1 β(L(y_{a,l})) (integral, top degree a−1 only, torsion-free; `data/lem_*.csv`, a ≤ 10)

| a \ l | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 2 | 1 | 1 | 1 | | | | | | | |
| 4 | 3 | 2 | 1 | 1 | 1 | | | | | | |
| 5 | 4 | 3 | 3 | 1 | 1 | 1 | | | | | |
| 6 | 5 | 4 | 5 | 4 | 1 | 1 | 1 | | | | |
| 7 | 7 | 5 | 7 | 7 | 4 | 1 | 1 | 1 | | | |
| 8 | 9 | 7 | 9 | 10 | 7 | 4 | 1 | 1 | 1 | | |
| 9 | 12 | 9 | 13 | 13 | 12 | 7 | 4 | 1 | 1 | 1 | |
| 10 | 15 | 12 | 17 | 20 | 17 | 12 | 7 | 4 | 1 | 1 | 1 |

### 2.2 Decompositions found (`covy.py`, `data/covy*.txt`)

Coatoms of y_{a,l} in S:
- the z = {(i,1),(j,1),(l,1)} with i+j = m;
- y_{a−1,l} (one red out of the (m,2) block) and y_{a−1,l−1} (one red out of the (l,1) block), each plus a (1,0);
- the flagged versions, (m−2,2)(2,0)(l,1) and (m,2)(l−2,1)(2,0).

- **l = 0**: Theorem A. Many M work, e.g. {y_{a−1,0}, z_{(0,2,a−2)}} for a = 7, 8.
- **l = 1** (a ≤ 8): M = {y_{a−1,0}} alone, so L(y_{a,1}) ≃ ΣL(y_{a−1,0}) ≅ ΣV̄_{a−1,2}. The β-column confirms it up to
  a = 10: β(a,1) = |ν(a−1,2)|.
- **l ≥ m** (a ≤ 8): M = {y_{a−1,l−1}} alone works, so L(y_{a,l}) ≃ ΣL(y_{a−1,l−1}). The one exception is
  (a,l) = (6,3), with l = m = 3: there only pairs work, and β(6,3) = 4 ≠ β(5,2) = 3. The table confirms
  β(a,l) = β(a−1,l−1) for every other l ≥ m with a ≤ 10, including l = m = 2, 4, 5. For l = a, a−1 the other
  coatoms also work singly. Iterating reduces l > m to l = m or m−1.
- **2 ≤ l < m** (and (6,3)): the open region.
  - For a ≤ 8, M = {y_{a−1,l}, z} works for a suitable z < y. Examples:
    - z = z_{(0,l,m)}, i.e. split (m,2) into (m,1),(0,1): a = 7, l = 2 gives 5 + 2 = 7 (an example from an earlier report), and
      a = 8, l = 3 gives 7 + 3 = 10;
    - z = z_{(1,l,m−1)} (a = 7, 8, l = 2).
  - But the β-identity β(a,l) = β(a−1,l) + β(0,l,m) fails from a = 9: (9,2) gives 13 against 11, (10,2) gives 17
    against 15, and (10,3) gives 20 against 16.
  - The exhaustive search over ≤ 4 coatoms found nothing for (9,2) before its time limit.
  - So in this region L(y) is not a wedge over a small coatom set. A different decomposition is needed: non-coatom
    removal, or the closure "merge the blue blocks lying in the (m,2) slot", which is not well defined when several
    blue blocks fit the (l,1) slot.

The simple coatom formula β(L(y)) = Σ_{z<y} β(L(z)) (the analogue of Theorem A's first step) holds only for l = 0.
It is off by 1 to 4 elsewhere (29 of 60 cases).

### 2.3 Update (after 15:20 JST): exact extent of coatom wedges for L(y)

The search was redone with the β-filter: only coatom sets whose β-sum equals β(L(y)) are tested. That is necessary for
a coatom wedge. Each failing set's complement was then certified non-acyclic by its integral homology (`covy2.py`,
`covy3.py`, `data/covy2.txt`).
- **Positive (a ≤ 10): for 2 ≤ l < m and m ≤ 6, M = {J(m−1,l), D(0,l,m)} works.** Here J(m−1,l) = y_{a−1,l} with one
  red removed from the (m,2) block, and D(0,l,m) = z_{(0,l,m)}. Examples:
  - (8,2): 7 + 2 = 9; this is the stuck case J(6,2) of ANS-154 §5.
  - (8,3), (9,3): 10 + 3 = 13.
  - (10,4): 12 + 5 = 17.
  Together with §2.2, every y with m ≤ 6 has a coatom-wedge certificate.
- **Negative: for m ≥ 7 ((9,2), (10,2), (10,3)) no coatom set works.** All 3, 8 and 5 candidate sets leave a
  complement with nonzero integral homology in two adjacent degrees, e.g. H_8 = H_7 = Z^2 at (9,2). So in this
  region L(y) is not a coatom wedge, and Lemma 2 there needs the connecting maps (§3.2).

## 3. Lemma 3 and the global view

**Status.** ∂ is onto over Z for a ≤ 10 (ANS-151 §2: Lemmas 1–2 for a ≤ 10 plus H̃_{a−1}(V̄_{a,3}) = 0). The
explicit bases and the block structure of ∂ are in §3.2 (added after 15:40 JST). Parts (a) and (b) below are the two
global routes tested first.

**(a) Coatom decomposition of S̄_{a,3} itself** (`covv.py`, `data/covv.txt`; a ≤ 6). The coatoms of S̄_{a,3} are:
- the y_{a,l};
- {(a−1,3),(1,0)}, whose lower interval is ≅ V̄_{a−1,3};
- {(a−2,3),(2,0)}, whose lower interval is ≃ ΣV̄_{a−2,3} by the flag argument of §0.

I searched every coatom set M with Σ β(lower interval) = |ν(a,3)| for one with S̄∖M acyclic over Z.
- a = 4: M = {(3,3)+(1,0), y_{4,1}} gives V̄_{4,3} ≃ ΣV̄_{3,3} ∨ ΣL(y_{4,1}), with 3 + 2 = 5 (collapsible).
- a = 5: M = {(4,3)+(1,0), y_{5,2}} gives ΣV̄_{4,3} ∨ ΣL(y_{5,2}), with 5 + 3 = 8 (collapsible). There is also
  {(4,3)+(1,0), y_{5,1}}, which is acyclic over Z.
- a = 6: **no** coatom set works (15 candidate sets with the right β-sum; none acyclic).
  - The natural continuation ΣV̄_{5,3} ∨ ΣL(y_{6,3}) would give 8 + 4 = 12 ≠ 13.

So a one-step coatom wedge decomposition of V̄_{a,3} stops at a = 6. A global proof must pass through non-maximal
elements (as ANS-150 §B does with B3) or use a different kind of argument.

A caveat: a set counts as acyclic only when `emorse` certifies it, either by collapsing it or by a Smith form when
critical cells remain in two adjacent degrees. In principle a set with a messier matching could be missed. At a = 4, 5
some candidate sets are acyclic over Q but carry Z/2 (Smith divisor 2). Those were correctly rejected.

**(b) A uniform matching rule** (`natorders.py`, `bluevar.py`; beat cores of V̄_{a,3}). This is the number of
non-top critical cells of the sequential element matching under natural element orders:

| order | a = 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|
| export order (more blocks first, then label) | 1 | 3 | 5 | 9 | 15 |
| height ascending, label reversed | 0 | 0 | 3 | 10 | 17 |
| **blue structure first** (sorted list of (blue, red) of the blue blocks, then the red blocks) | **0** | **0** | **0** | 2 | 6 |
| red blocks first, then blue | 2 | 4 | 8 | 12 | 25 |
| blue-structure order reversed | 2 | 8 | 15 | 22 | 38 |

None of the 48 variants of the blue-structure key does better than 2 and 6 at a = 7, 8. Variants tried:
- (b,r) vs (r,b) for each blue block;
- red part ascending or descending;
- the number of blue blocks first, ascending or descending, or not at all;
- inner sort ascending or descending;
- global order reversed or not.

The hill-climbed orders of ANS-151 (perfect at a = 7, 8) are not of this form. So the matchings do **not** converge to an
evident uniform rule. The best natural rule is "match by blue structure first". It is perfect for a ≤ 6, and the
defect grows slowly (2, 6). That makes it the natural starting point for a hand-designed matching. It probably needs a
correction on the elements where two blue blocks have equal blue count and adjacent red counts (my guess, not tested;
it is the same place where the rules of §1.2 change form).

### 3.2 Explicit bases and the block structure of ∂ (added 16:49 JST; computer-assisted, exact over Z, not independently re-run)

**Bases** (`basis.py`). For each lower interval L(x) (x = y or z), a sequential element matching is built on the chains;
the order is taken from a fixed list of seeds. If the only critical chains lie in the top two sizes, the gradient flow
gives one chain ζ_σ for each top critical cell σ. Its coefficient is 1 on σ and 0 on the other critical cells. H̃_top
is the integer kernel of the Morse boundary on the ζ_σ, and every kernel vector is checked to give a true cycle.
- When the matching is perfect (always for a ≤ 7), {ζ_σ} is a Z-basis indexed by the critical chains.
- For b = 2, L(i,j) has F_i (resp. F_{i−2}) critical chains, as expected.
- The link map H̃_top(L(y)) → H̃_top(L(z)) (z a coatom of L(y)) is computed in these bases: the chains of a cycle
  with maximum z, with z deleted and sign (−1)^{S−1}. This is the (y,z) component of ∂ (ANS-150 §B.1).

**∂ in these bases** (`lemma3.py`, `lemma3sub.py`, `data/lemma3_D_*.json`, `data/sub_9_*.json`).

| a | D (rows y-cells × cols z-cells) | onto over Z |
|---|---|---|
| 5 | 13 × 5 | yes |
| 6 | 21 × 8 | yes |
| 7 | 33 × 13 | yes |
| 8 | 49 × 20 | yes |
| 9 | 73 × 31 | yes |

Entries are small (|·| ≤ 4), but they are not all ±1.

**Block-triangular form.** Assign each z-type (p,q,r), p ≤ q ≤ r, to y-blocks as follows:

  (p,q,r) ↦ y_0 if p = 0;  y_1 if p = 1;  y_r if p ≥ 2.

Then group the columns of D by the assigned y, and the rows by the l of y_l.
- **a = 4..8:** every diagonal block (the y_s rows against the columns assigned to y_s) is onto over Z, and the block
  graph "y_s has a nonzero entry in a column assigned to y_t ≠ y_s" is acyclic. Hence ∂ is onto block by block:
  solve for y_0 first (it is a sink), then y_1, and so on.
  - The y_0 block is the square case of Theorem A.
  - The y_1 block is (a−1)×(number of z with p = 1).
  - At a = 8 the blocks are y_0 9×9, y_1 7×5, y_3 10×3 (z = (2,3,3)), y_4 7×3 (z = (2,2,4)).
- **a = 9:** a single-y assignment no longer exists. An exhaustive search over all 2·2·…·3 assignments of the 11
  z-types found 0 working assignments.
  - The obstruction is z = (2,3,4), with rank 8. Its map from y_2, y_3 or y_4 alone is not onto: ranks 6, 6, and
    8 with a divisor 2. The pair y_3 + y_4 is onto.
  - With y_3, y_4 merged into one block, the rule above works: (2,3,4), (3,3,3) go to {y_3,y_4}, and (2,2,5) goes
    to y_5. Every diagonal block is onto and the block graph is acyclic.
  - 22 assignments work with this merge. Merging y_2, y_3 instead gives 0.
- The same picture shows up in the poset itself (`gcheck.py`, `gsearch.py`): H̃(L(y_s) ∖ {z assigned to y_s}) is
  concentrated in the top degree and torsion-free exactly when the block works. At a = 9 the single-y version fails
  for every assignment. One example is y_4 ∖ {(1,4,4),(2,3,4)} with torsion Z/2 ⊕ Z/2.

**Reading for a proof.** The ∂-surjectivity of Lemma 3 reduces to two statements:
1. (Theorem A) y_0 onto the z with p = 0.
2. For each larger block, a "relative" surjectivity: y_s, or a merged y-group, onto the z it is assigned.

The p = 1 block looks uniform (all z = (1,q,r) to y_1 for a ≤ 9). The p ≥ 2 part needs merged groups from a = 9,
so a uniform statement there will probably have to use the merged object ⊕_{l ∈ group} H̃_top(L(y_l)), or the union
of the L(y_l) in the poset, rather than single y.

**Cross-check with ANS-162 §5 (added 17:00 JST; exact, computer-assisted).**

Setup:
- ANS-162 §5.1 gives ∂_{≥2} at a = 9 as a 12×45 matrix, in Codex's path/tiling bases.
  - Its sources are y_2..y_5, with ranks 13, 13, 12, 7, the same as β here.
  - Its targets are D(2,2,5), D(2,3,4), D(3,3,3), with ranks 3, 8, 1, the same as the z-ranks here.
- I parsed that matrix and recomputed, for each target block and each set of sources, the rank and the non-unit
  elementary divisors. These are basis-independent.

The results agree with mine (`data/sub_9_*.json`) in every block:

| target | y_2 | y_3 | y_4 | y_5 | {y_3, y_4} |
|---|---|---|---|---|---|
| (2,2,5) | rank 3, divisor 2 | — | — | onto | — |
| (2,3,4) | rank 6 | rank 6 | rank 8, divisor 2 | — | onto |
| (3,3,3) | — | onto | — | — | onto |

- {y_3, y_4} onto (2,3,4) ⊕ (3,3,3): onto (9 of 9) in both data sets.
- The whole 12×45 matrix: onto.

So the a = 9 description "(2,2,5) ↦ y_5; (2,3,4), (3,3,3) ↦ the merged block {y_3,y_4}" holds verbatim in Codex's
bases. Within ∂_{≥2} the source y_2 is used for no target, and the resulting block system is triangular.

Codex's remark (§5.3) is the same fact seen from the other side: (2,2,5) has entry −2 from l = 2 and 1 from l = 5,
so assigning by the smallest coordinate loses surjectivity. That is the divisor 2 from y_2 in the table.

No discrepancy found.

## 4. What would be most useful next (my assessment)

1. **Lemma 1:** prove "L(t) ∖ M is contractible" for the seven boundary rules of §1.2. They have the same shape as
   ANS-154 Step B (antichains of maximal elements plus beat points). Flagged coatoms are new, but their lower intervals
   are handled by §0.
2. **Lemma 2:** the region 2 ≤ l < m needs a new idea. Coatom wedges stop working at a = 9. One could try removing
   the up-set of the elements whose (m,2) block is split, i.e. B3 below y. For l = 0 that is exactly Theorem A's
   first step.
3. **Lemma 3:** in view of §3(a), stay with the exact sequence of ANS-150 §B.1. Computing ∂ in explicit bases is the
   next data task.

Files (not part of this repository):
- Scripts: `lem.py` (β data), `rules.py` (rule recursion vs data), `cov.py` / `covy.py` / `covv.py` (coatom-set searches),
  `checkM.py` (verifies the rule sets), `natorders.py`, `bluevar.py`.
- Data: `data/lem_*.csv`, `data/coatom_removal*.txt`, `data/rule_check.txt`, `data/covy*.txt`, `data/covv.txt`.

---

*Editorial note (added on publication; not part of the report; lines 3, 4, 5, 139, 144, 159 and 308 were neutralized: working folders, process and resource settings, and a task name).* Source version sha256 8878222adeccbcbfb18a20875ff330e4644669e67f05cfa7d00da244ff9aca3f (311 lines). It replaces the version with sha256 c4efe181c3ea3c5fb6e76e2b7334f20a67d00fad8b7e08ef591ce3f3706e0599 (215 lines) published before: the author added §2.3 and §3.2 and rewrote the status paragraph at the start of §3; the rest is unchanged. This data report is by Claude and is **not refereed**. Its numbers are NUMERICAL or computer-assisted (exact, not independently re-run). The recursions of its §1.2 for the boundary families of Lemma 1 were first found here, numerically; they were proved for all a by hand in ANS-161 (OpenAI Codex), refereed in ANS-163 (`proofs/results_2026-12-12f.md`). Its "Flagged coatoms (PROVED, short)" in §0 is the same statement as ANS-161 (8), refereed there; its §§2–3 (Lemma 2, global view, the boundary map) are not refereed. The phrase "are new" in §1.2 means only new relative to the rules of Theorem A; no novelty is claimed. ANS-166 §6 notes that its negative search for m ≥ 7 covers three cases only. See `proofs/results_2026-12-12g.md` §4. No human has checked this report.
