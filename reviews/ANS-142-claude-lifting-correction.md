ANS-142 — The lifting correction D = ν − PL: structure of r(c), the perturbation idea, and the Burnside/regularisation idea

Written 2026-12-12 00:05 JST (from `date`; work 2026-12-11 23:15 – 2026-12-12 00:05).
No Lean was run. The largest run (a+b = 10) was stopped
after finishing (10,0), (9,1), (8,2) and (7,3).
Already in ANS-120 §7: PL = E(a,b) (eq. 25), D = ν − PL = Σ_c (−1)^{dim c}(1 − r(c)) (eq. 26),
the edge example in V_{4,1}, and |E| ≤ 2^{a+b}. Everything below goes beyond ANS-120 unless marked.

## Summary
1. **PROVED: r(c) is not a product of step counts, but it is bounded below by that product.** The correct formula
   counts isomorphism classes of levelled vector-labelled forests (§1). This formula reproduces PL exactly for every
   (a,b) with a+b ≤ 9 and for (10,0), (9,1), (8,2), (7,3) (`forests.py`).
2. **The perturbation expansion in ζ_r − ζ is not available as stated**, because r is not multiplicative. The
   multiplicative surrogate μ_{ζ_r} with step weights differs from PL: (5,0) gives −1 vs 0, (5,2) gives −5 vs 3,
   (6,2) gives 8 vs −3.
3. **Numbers (§3): there is enormous cancellation.** The chains with r ≥ 2 are 15–45 % of all chains, yet
   D_j := Σ_{c: r(c)>j} (−1)^{dim c} is 0 for every j and every (a,b) with a+b ≤ 8, except three entries
   (all at j = 2, of size 1–2).
   At a+b = 10 the D_j are still in the tens, while the chain counts are in the millions. The cancellation is the whole
   content of the problem; there is no small parameter k to expand in.
4. **PROVED: the "Burnside / regularisation" route cannot give ν.** For any finite G-CW complex X,
   χ(X/G) = (1/|G|) Σ_g χ(X^g). So if X/G ≅ Δ(V̄_{a,b}) and χ(X^g) = χ(Δ(Π̄_n)^g) for all g (in particular if X is
   G-homotopy equivalent to Δ(Π̄_n)), then χ̃(Δ(V̄)) = PL. This is false at (5,2) (ν = 4, PL = 3). Any orbit-space
   formula for Δ(V̄) needs a G-complex with different (cyclic) fixed-point Euler characteristics than Π̄_n. The orbit
   Euler characteristic sees only cyclic fixed points, so a mark-table combination over non-cyclic H cannot come from an
   orbit-space construction either. (I did not consult Babson–Kozlov; this argument does not depend on their
   construction.)

## 1. The structure of r(c)
**Forest formula (PROVED).** Let c = (x_1 < … < x_k) be a chain of V̄ (x_k top). A lift is a chain of set partitions
σ_1 < … < σ_k of the coloured set. Record it as a levelled forest:
- the nodes at level i are the blocks of σ_i, labelled by their colour vectors;
- the parent of a node is the block of σ_{i+1} containing it.
A colour-preserving permutation induces an isomorphism of labelled levelled forests. Conversely, an isomorphism of the
forests extends to a colour-preserving bijection of points: inside each bottom block, any two blocks of the same type
are related by a colour-preserving bijection. Hence

  r(c) = #{isomorphism classes of levelled forests whose level-i multiset of labels is x_i and in which every
  label is the sum of its children's labels}.

Check: −1 + Σ_c (−1)^{dim c} r(c), computed with this count, equals [x^a y^b] PLog(1+x+y) in every case listed in
Summary 1. This also re-verifies the orbit identity (25), independently of the Burnside check in ANS-140.

**Step counts.** r(x,y) for a single step is the number of ways to distribute the blocks of x among the blocks of y
(each group summing to its block), up to permuting equal blocks of y. This is the step count under examination.

**r(c) ≥ ∏_i r(x_i, x_{i+1}) (PROVED).** The map
  (orbits of chain lifts) → ∏_i (orbits of step lifts)
is surjective. To realise prescribed step orbits, build the chain from the top down: having fixed σ_{i+1}, move a
representative pair of the prescribed orbit by a group element so that its upper entry becomes σ_{i+1}.

**The inequality can be strict (PROVED by hand; found by `mult.py`).** One colour, chain {3,2} > {2,2,1} > {2,1,1,1}:
- both steps have r = 1;
- the chain has r = 2, because the "2" that splits into 1+1 may sit under the 3 or under the 2.

In `mult.py`, r(c) > product holds for 1 of 17 chains at (5,0), 332 of 3215 at (5,2), and 5152 of 50223 at (4,4).
"r < product" never occurs, as the inequality says.
The correct chain formula, as a double-coset count, is the forest count above. It is a product only when no node has
two isomorphic sibling subtrees whose isomorphism is broken lower down.

## 2. Perturbation in ζ_r − ζ
With step weights, μ_{ζ_r}(0̂,1̂) is computed in `mult.py`. It is not PL: (5,0): −1 vs 0; (3,3): −1 vs −3;
(5,2): −5 vs 3; (4,3): −1 vs 5; (6,2): 8 vs −3; (5,3): 9 vs −7; (4,4): 2 vs −8.
So the incidence-algebra expansion μ_ζ = μ_{ζ_r} Σ_k ((ζ_r − ζ) μ_{ζ_r})^k relates ν to μ_{ζ_r}, not to PL. It
loses the one quantity (PL) with a closed generating function. I did not classify the r ≥ 2 step types further.

## 3. Numbers
Columns: D = ν − PL; D_j = Σ_{r(c)>j} (−1)^{dim c}, j = 1..8; N_j = #{c : r(c) > j}, j = 1..3; max r.
Identity: D = −Σ_j D_j.

| (a,b) | D | D_1..D_8 | N_1, N_2, N_3 | max r | all chains |
|---|---|---|---|---|---|
| (7,0) | 0 | 0 … | 110, 30, 10 | 6 | 313 |
| (5,2) | 1 | 0,−1,0 | 550, 23, 8 | 4 | 3,215 |
| (6,2) | −2 | 0,2,0,… | 6284, 772, 380 | 12 | 23,748 |
| (5,3) | −1 | 0,1,0,… | 7884, 675, 268 | 12 | 42,007 |
| (4,4) | 0 | all 0 | 8180, 736, 484 | 12 | 50,223 |
| (7,2) | 3 | 3,−8,3,0,−2,0,0,1 | 69685, 16524, 9305 | 12 | — |
| (6,3) | 4 | 3,−9,3,0,−2,0,0,1 | 109601, 17249, 9303 | 18 | — |
| (5,4) | −1 | 0,1,0,… | 135604, 16603, 10332 | 24 | 537,926 |
| (9,1) | 0 | all 0 | 233054, 100266, 62702 | 36 | — |
| (8,2) | −4 | −6,14,−6,0,4,0,0,−2 | 741418, 249790, 157330 | 48 | — |
| (7,3) | −8 | −10,25,−21,2,11,10,8,−9 | 1435220, 360023, 215623 | 36 | — |

Observations (numerical only):
- One colour and b = 1: every D_j = 0, although up to 45 % of the chains have r ≥ 2.
- (7,2) and (6,3) have almost the same D_j sequence.
- The D_j do not decay in j; signs alternate irregularly.

So "the terms with k ambiguous levels" give no decaying expansion. The cancellation inside each D_j is the essential
phenomenon. No closed form for D_1 was fitted; with values 0, 0, 3, 3, 0, −6, −10 there is too little data.

## 4. What would be needed
- Since |PL| ≤ 2^{a+b}, the target is equivalent to |D| ≤ A^{a+b} (ANS-140 §4).
- The data suggest that, for each j, the set {c : r(c) > j} has small Euler characteristic. A topological explanation
  would be: {c : r(c) ≤ j} is a subcomplex (r monotone under passing to subchains) whose inclusion is close to a
  homotopy equivalence. Monotonicity was **not** checked. Note that restricting a lift to a subchain need not be
  surjective onto lifts of the subchain, so monotonicity is not automatic.
- Smallest sufficient proposition (open): for each (a,b), |Σ_c (−1)^{dim c}(r(c) − 1)| ≤ A^{a+b}.
  Equivalently, the Euler characteristic of the cellular surjection Δ(Π̄_n)/G → Δ(V̄_{a,b}), summed over fibres
  (fibre over c = r(c) cells), differs from that of Δ(V̄) by at most A^{a+b}.

Files: `forests.py` (forest-count r(c), check against PL), `mult.py` (step products, μ_{ζ_r}), `layers.py` (D_j, N_j),
`layers7.pkl`, `layers8.pkl`, `layers9.pkl`.

---

*Editorial note (added on publication; not part of the report; lines 1–104 unchanged except lines 3–7, 21 and 45, which were neutralized).* This report is **not refereed** as a whole; its forest formula, the inequality r(c) ≥ ∏ r(x_i, x_(i+1)), the strict example and the Burnside argument were refereed by a separate Claude instance in ANS-148 (ACCEPT; ANS-148 itself is not refereed). Its starting point is ANS-120 §7: equation (25) (PL = E(a,b), the orbit Euler characteristic) and equation (26) (D = ν − PL = Σ_c (−1)^{dim c}(1 − r(c))) are unchanged; this report describes the multiplicities r(c) in (26) (forest count, lower bound by the product of step counts) and splits (26) as D = −Σ_j D_j. The column D of the table in §3 agrees with ν − PL computed from `data/nu_table.csv` and the closed formula for PL in all eleven rows. The table lists D_1, …, D_8 only, because the program printed only the first eight terms; j runs to max r − 1. For (7,3) (max r = 36) the listed entries sum to 16, so the omitted tail is Σ_(j≥9) D_j = −8 and D = −8. For every row with a+b ≤ 9 the tail is 0 (checked on the saved data in ANS-148), so those rows are complete; for (8,2) the listed entries already sum to −D, so its tail sums to 0. The programs named in the last line are not part of this repository.
