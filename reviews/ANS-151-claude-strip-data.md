ANS-151 — Data for the homotopy type of V̄_{a,2} and V̄_{a,3} (evidence and structure)

Written 2026-12-12 (JST from `date`; started about 11:01). The raw files named below are not part of this repository.
Revised 2026-12-12 15:15 JST (from `date`) for the six points of referee report ANS-156 Part 2. Labels,
F_p wording, the a = 10 z-list and the shelling table changed, and an integral check of one (9,2) interval was added (§3).
No data changed.
No Lean. The runs were done one process at a time.


Labels. "Computer-assisted (exact; not independently re-run)" marks statements certified by an exact computation:
a perfect acyclic matching, or a Morse boundary whose integral Smith form has only unit divisors. The program
(`emorse.cpp`) has not been refereed. "NUMERICAL" marks statements that rest on homology over finite fields only.
F_p below always means p = 1000003.

Notation as in ANS-150. V̄ = (0̂,1̂) in V_{a,b}. d = a+b−3 is the top dimension of Δ(V̄). Block (i,j) is written i.j
in the raw files.

## 0. Summary

- **Integral, all degrees, b = 2 (a ≤ 15) and b = 3 (a ≤ 10): H̃(V̄) is free and concentrated in degree d, of rank
  |ν|.** For b = 2 and for b = 3 with a ≤ 8 this comes with an explicit acyclic matching whose only critical cells
  are |ν| cells of dimension d. That gives V̄ ≃ ⋁_{|ν|} S^d (and π_1 = 0) for those cases (computer-assisted;
  exact; not independently re-run). For (9,3) and (10,3)
  the matching leaves critical cells in degrees d and d−1 only. The integral Morse boundary between them has all
  elementary divisors equal to 1, so H̃ = Z^{|ν|} in degree d, and nothing else. The Morse CW complex has one
  0-cell and no cells of dimension 1..d−2, so it is simply connected. By Hurewicz and Whitehead it is a wedge of
  |ν| spheres S^d there too (same label).
- ANS-150 now proves the case b = 2. The data agree with every intermediate statement there: β(L(i,j)) = F_i (i < j) or
  F_{i−2} (i = j), computed in V (not S) for i+j ≤ 9 over F_2, F_3 and F_p, top-only. Freeness over Z is not
  shown by these data; it follows from ANS-150 Theorem A.
- **Lemmas 1–2 of ANS-150 (b = 3)**: see §2. **Lemma 3** follows for the computed a from §1 and the exact sequence of
  ANS-150 §B.1: coker ∂ ≅ H̃_{a−1}(V̄_{a,3}) once Lemmas 1–2 hold, and H̃_{a−1}(V̄_{a,3}) = 0 by §1.
- Intervals: in V many intervals are NOT top-concentrated. Over F_2 (2-torsion) this starts at (8,2) and (8,3);
  over F_p the first failures are at (9,2). For one (9,2) interval the failure is checked over Z (§3). All of them have a bottom with at least
  two (2,0) blocks. Only one of them is of product type. So shelling/CM arguments must be run in the support
  poset S, not in V (§3).
- Shellings of Δ(V̄) were found by greedy search for (a,2), a ≤ 7, and (a,3), a ≤ 6 (§4).
- (8,6) is out of reach of these methods (§6).

## 1. Integral homology of V̄ (item 1)

Method (`emorse.cpp`). The input is the beat core of V̄. Beat-point removal is a sequence of elementary collapses
of the order complex. On it we use a sequential element matching on the augmented chain complex: for x in a fixed
order, pair each unmatched chain σ ∌ x with σ ∪ {x} when that is a chain and is unmatched. This is acyclic
(Jonsson, Simplicial complexes of graphs, Lemma 4.1 / element matching), and it stores only one bit per chain. If it
is not perfect, the order is improved by hill climbing (swap/move steps). When critical cells remain only in degrees
d and d−1, `emorse` builds the Morse boundary over Z by gradient paths and computes its Smith form exactly.
Checks: (4,4) gives H_4 = Z/2, H_5 = Z^8, matching an earlier computation. (5,2) and (7,3) give 4 and 20 top cells.

| (a,b) | cells of Δ (beat core) | critical cells, by dimension | result over Z |
|---|---|---|---|
| (a,2), 2 ≤ a ≤ 15 | up to 6.4·10^9 for (15,2) | |ν| cells of dim a−1 only (identity order) | ⋁_{|ν|} S^{a−1} |
| (3,3)…(7,3) | ≤ 6.4·10^5 | 3, 5, 8, 13, 20 of dim d only | ⋁ S^d |
| (8,3) | 3.6·10^6 | 29 of dim 8 (after hill climbing) | ⋁_{29} S^8 |
| (9,3) | 2.2·10^7 | 50 of dim 9, 8 of dim 8 | H_9 = Z^42, all else 0; divisors all 1 |
| (10,3) | 1.2·10^8 | 102 of dim 10, 42 of dim 9 | H_10 = Z^60, all else 0; divisors all 1 |

|ν(a,2)| for a = 2..15: 1, 2, 3, 4, 5, 7, 9, 12, 15, 20, 25, 33, 41, 54. |ν(a,3)| for a = 3..10: 3, 5, 8, 13, 20, 29, 42, 60.
Raw: `out/b2_first.txt`, `out/b3_first.txt`, `out/b3_second.txt`. Saved orders: `out/order_{8,9,10}_3.txt` (the
(10,3) result used seed 73).

## 2. ANS-150 Lemmas 1 and 2 (b = 3), lower intervals — answers the open points of ANS-150

`lemmas.py` takes every y = {(a−l,2),(l,1)} ∈ B2 and every z = {(p,1),(q,1),(r,1)} ∈ B3 of V_{a,3}. It forms the
lower interval (0̂,y) or (0̂,z) in V (not S, so it does not depend on the fibre lemma), beat-reduces it, and runs `emorse`
(element matching with 8 orders plus hill climbing, then the integral Smith form of the Morse complex).
Raw: `lower/lemmas_{3..10}.csv`. There is one line per interval, with its critical cells and H over Z.

**Result, 3 ≤ a ≤ 10 (123 intervals): Lemma 1 and Lemma 2 hold over Z** (computer-assisted; exact; not
independently re-run). Every H̃(L(y)) is free and concentrated
in degree a−1. Every H̃(L(z)) is free and concentrated in degree a−2. The one exception per a is z = {(a−2,1),(1,1),(1,1)},
whose beat core is a single point (contractible), as ANS-150 predicts.
- Most intervals already have a perfect matching (critical cells only in the top degree, so they are wedges of
  spheres).
- The rest are a = 10, y = (8,2)(2,1), (7,2)(3,1), (6,2)(4,1), (4,2)(6,1), (5,2)(5,1). For these the Smith form has
  only unit divisors.

**Lemma 3 for 3 ≤ a ≤ 10 (over Z).** By the exact sequence of ANS-150 §B.1,
⊕_y H̃_{a−1}(L(y)) →∂ ⊕_z H̃_{a−2}(L(z)) → H̃_{a−1}(V̄_{a,3}) → ⊕_y H̃_{a−2}(L(y)) = 0 (Lemma 2), so
coker ∂ ≅ H̃_{a−1}(V̄_{a,3}). This is 0 by §1. So ∂ is onto over Z for a ≤ 10. Equivalently, the theorem of ANS-150 §B
holds for these a, giving an independent second route to ⋁ S^a.

Sums of top Betti numbers (they check the rank formula Σβ(L(y)) − Σβ(L(z)) = |ν(a,3)|):

| a | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|
| Σ_y β(L(y)) | 5 | 8 | 13 | 21 | 33 | 49 | 73 | 107 |
| Σ_z β(L(z)) | 2 | 3 | 5 | 8 | 13 | 20 | 31 | 47 |
| difference = \|ν(a,3)\| | 3 | 5 | 8 | 13 | 20 | 29 | 42 | 60 |

β(L(y)) per y for a = 10, written as (a−l,2)(l,1) : β:
- (10,2)(0,1) : 15 = |ν(10,2)| (l = 0, as in ANS-150 §B.2)
- (9,2)(1,1) : 12
- (8,2)(2,1) : 17
- (7,2)(3,1) : 20
- (6,2)(4,1) : 17
- (5,2)(5,1) : 12
- (4,2)(6,1) : 7
- (3,2)(7,1) : 4
- (2,2)(8,1) : 1
- (1,2)(9,1) : 1
- (0,2)(10,1) : 1 (l = a, as in §B.2)

β(L(z)) for z without (0,1) at a = 10:
- (7,1)(2,1)(1,1) : 2
- (6,1)(3,1)(1,1) : 3
- (6,1)(2,1)(2,1) : 3
- (5,1)(4,1)(1,1) : 5
- (5,1)(3,1)(2,1) : 8
- (4,1)(4,1)(2,1) : 5
- (4,1)(3,1)(3,1) : 6

The z containing (0,1) at a = 10 (among them (9,1)(1,1)(0,1) : 1) are in `lower/lemmas_10.csv`. Their β sum to 15,
and the seven above sum to 32, total 47.

## 3. Intervals (u,v) of V (item 1, second half)

`intervals.cpp`: reduced homology mod 2, mod 3 and mod 1000003 of every open interval (u,v) of V_{a,b} of length
≥ 2, up to 3·10^5 chains per interval. `classify.py` flags the intervals that are not top-concentrated or not torsion-free,
and tests product type: the blocks of u are distributed into the blocks of v in exactly one way, and no two equal
v-blocks receive equal parts.

| (a,b) | intervals | computed | not top over F_p | only mod 2 differs (2-torsion) |
|---|---|---|---|---|
| (4,2),(5,2),(6,2),(7,2) | 114, 316, 822, 1921 | all | 0 | 0 |
| (3,3),(4,3),(5,3) | 131, 426, 1211 | all | 0 | 0 |
| (6,3) | 3147 | 3146 | 0 | 0 |
| (7,3) | 7574 | 7568 | 0 | 0 |
| (8,3) | 17260 | 17201 | 0 | 2 |
| (8,2) | 4321 | 4319 | 0 | 2 |
| (9,2) | 9121 | 9094 | 45 | 2 |

For (9,2), the log `ints/int_9_2.log` reports 47 non-top-concentrated intervals: 47 = 45 not top over F_p + 2 that
differ only by 2-torsion.

The flagged intervals (`ints/flagged_intervals.csv`) all have a bottom u with two or three (2,0) blocks, or with
(3,0) and (2,0). Examples:
- (8,2): u = {2.0, 2.0, 1.0^4, 0.1, 0.1}, v = 1̂. Over F_3 and F_p, H_5 has rank 55. Over F_2, H_4 = 1 and H_5 = 56. So
  H_4(Z) has 2-torsion. This interval is not of product type.
- (9,2), upper intervals (u,1̂) that are not top-concentrated over F_p (the same ranks over F_2 and F_3):

| u | H̃ over F_p (degree:rank) |
|---|---|
| 2.0 2.0 1.1 1.0^4 0.1 | 4:3, 5:112 (checked over Z: H̃_4 = Z^3, H̃_5 = Z^112) |
| 2.0 2.0 2.0 1.0^3 0.1 0.1 | 4:4, 5:72 |
| 3.0 2.0 1.0^4 0.1 0.1 | 4:3, 5:106 |
| 2.0 2.0 2.0 1.1 1.0 1.0 0.1 | 3:3, 4:61 |
| 3.0 2.0 1.1 1.0^3 0.1 | 3:2, 4:122 |
| 3.0 2.0 2.0 1.0 1.0 0.1 0.1 | 3:3, 4:92 |
| 3.0 2.0 2.0 1.1 1.0 0.1 | 2:2, 3:61 |

  Integral check of the first row (added after referee report ANS-156; `interval_export.py`, then
  `emorse`): after hill climbing, the matching leaves 8 critical cells in degree 4 and 117 in degree 5. The integral
  Morse boundary has rank 5 with unit divisors only. Hence H̃_4 = Z^3 and H̃_5 = Z^112, all else 0 (computer-assisted;
  exact; not independently re-run). The other rows are NUMERICAL.
  These are upper intervals, so they are multicolour posets V_μ (one colour per block type of u). The same
  multicolour phenomenon as (8,6) in Krstic's data appears here already with small totals.
- The only flagged interval of product type is (9,2), u = {2.0, 2.0, 1.0^5, 0.1, 0.1}, v = {8.2, 1.0}. It is the
  (8,2) example times a point.
- No lower interval (0̂,v) is flagged in any computed case.

Consequence. V_{9,2} is not Cohen–Macaulay over Q or Z: the interval checked over Z above has H̃_4 = Z^3 below its
top degree 5. Also, V_{8,2} and V_{8,3} are not Cohen–Macaulay over F_2
(computed cases; presumably the same for larger a). So in these cases V_{a,b} itself, as a bounded poset, is not
shellable or CL-shellable. Statements about V̄ alone (e.g. the homotopy type of
the open interval) are not affected. Lower intervals behave well. This fits ANS-150, which works in S and with lower
intervals only.

## 4. Structure tests on small cases (item 2)

- **Shellability of Δ(V̄).** (`shell.cpp`) This tests a lexicographic order of the maximal chains (identity and reverse
  linear extensions, read bottom-up and top-down). If none of those works, it runs a greedy search: add any facet
  whose intersection with the earlier ones is pure of codimension 1. The count of facets whose restriction is
  the whole facet (= spheres) is checked against |ν|.

| (a,b) | facets | result | spheres |
|---|---|---|---|
| (3,1), (4,1) | 5, 15 | lex order (identity) is a shelling | 1, 1 |
| (2,2), (3,2), (4,2), (3,3) | 7, 26, 111, 144 | lex order (reverse identity) is a shelling | not recorded (\|ν\| = 1, 2, 3, 3) |
| (5,2), (6,2), (7,2) | 512, 2602, 14056 | lex fails; greedy finds a shelling on the first try | 4, 5, 7 |
| (4,3), (5,3), (6,3) | 822, 4988, 31714 | lex fails; greedy finds a shelling | 5, 8, 13 |

  So Δ(V̄) is shellable (pure, so not only nonpure-shellable) in all cases tested. The plain lexicographic orders stop
  working at (5,2), so an EL/CL labelling of V itself should not be expected (compare §3). ANS-150 finds a recursive
  atom ordering of S_{a,2} (a ≤ 14) and of S_{a,3} (a ≤ 7).
- **Vertex decomposability:** not tested.
- **Discrete Morse:** §1. With the identity order (the export's linear extension: more blocks first, then
  lexicographic), the element matching is perfect for every (a,2) with a ≤ 15, and for (3,3). For (a,3) with
  4 ≤ a ≤ 7, a height-sorted random order is perfect (seeds 4, 4, 19, 19). (8,3) needed hill climbing (4004 steps).
  Best counts found for (9,3) and (10,3) are 58 and 144, against |ν| = 42 and 60.
- **π_1.** It is trivial in every case of §1. Where the matching is perfect, the Morse complex has cells only in
  dimension d ≥ 2 (plus the base point). In (9,3) and (10,3) the cells have dimension ≥ 8.

## 5. Recurrence structure for b = 2 (item 3)

`deletion.py` uses the following notation:
- Q_T is the set of elements of V̄_{a,2} that contain a block of type T. This is an upper set.
- D_T = V̄ ∖ Q_T.

It computes the reduced homology of D_T and of Q_T (mod 2 and mod 1000003; the two agree everywhere). Raw:
`out/deletion_b2.csv`. Entries are degree:rank, "0" means acyclic.

| a (\|ν\|) | T=(1,1) | (2,1) | (1,2) | (2,2) | (0,2) | (3,0) | (2,0) |
|---|---|---|---|---|---|---|---|
| 4 (3) | 0 | 0 | 3:2 | 3:2 | 3:2 | 3:3 | 2:2 |
| 5 (4) | 0 | 0 | 4:3 | 4:3 | 4:3 | 4:4 | 3:1 |
| 6 (5) | 0 | 0 | 5:4 | 5:4 | 5:4 | 5:5 | 3:2 |
| 7 (7) | 0 | 0 | 6:6 | 6:6 | 6:6 | 6:7 | 4:4 |
| 8 (9) | 0 | 0 | 7:8 | 7:8 | 7:8 | 7:9 | 5:2 |

Q_T is acyclic in every case. Reading of the table:
- Deleting (1,2), (2,2) or (0,2) removes exactly one sphere.
- Deleting (3,0) changes nothing.
- Deleting (1,1) or (2,1) kills everything.
- Deleting (2,0) leaves homology in a lower degree.

**No single block-type deletion produces Betti numbers ν(a−2,2) or ν(a−4,2).** The geometric counterpart of the
recurrence is the coatom splitting of ANS-150 §A:
- V̄_{a,2} ≃ ⋁_i Σ L(i,a−i).
- L(i,j) ≃ Σ L(i,j−1) for j ≥ i+2.
- L(i,i+1) ≃ Σ L(i,i) ∨ Σ L(i−1,i+1).
- L(i,i) ≃ Σ² L(i−2,i).

This gives β(L(i,j)) = F_i. Summing gives |ν(a,2)| = |ν(a−2,2)| + |ν(a−4,2)| + 1 (checked a = 6..15 from §1), which is
the recurrence of (1+x)(1−x²−x⁴). The Fibonacci step is the passage from L(i,·) to L(i−1,·) and L(i−2,·) in Claims 3–4
of ANS-150. I did not find a single subposet whose deletion realises it.

§3 confirms numerically, for i+j ≤ 9 in V, that every L(i,j) is a wedge with β = F_i (i < j) or F_{i−2} (i = j).

## 6. (8,6) (item 4)

Not attempted: it does not fit the available memory.
- In an earlier computation the largest two-colour case done was (7,6), top degree only, with the coflow projection
  (`v2/top1.cpp`).
- (7,7) and (9,5) were already out of reach.
- (8,6) has d = 11 and more chains than (7,6) at every level.

Reproducing H9 = 1, H10 = 400, H11 = 226 needs the ranks of the boundary maps in degrees 9–12. That means either
- a much larger machine for the storage-light rank method of that earlier computation, or
- a much better Morse matching. The matchings of §1 leave few critical cells for b ≤ 3, but for b = 4, 5 they left
  thousands (in that earlier computation).

The (9,2) intervals of §3 show that the failure of top-concentration is already visible in small multicolour upper
intervals. Those are cheap to study first.

---

*Editorial note (added on publication; not part of the report; lines 3, 7, 8, 38, 48, 62, 152, 232, 233, 235, 239, 241 were neutralized: working folders, task numbers, process and resource settings).* Source version sha256 ae2fc78fe835700b102fc7e703451282eaded5454093897a226a1be3eafd547c (244 lines). This data report is by Claude. An earlier version (sha256 39c4f263ece50d93d6e83c28607480411731cc94f7d97792a9fbf722432a9e69) was checked for internal consistency and labelling by a separate Claude instance in `reviews/ANS-156-claude-referee-ANS-154.md` Part 2 (MINOR, six points); this version addresses the six points (the a = 10 z-list, the labels, "free" claims resting on finite-field data, F_p instead of "over Q", where the first failures occur, and two cosmetic points) and adds the integral check of one (9,2) interval in §3. The frozen ANS-156 (sha256 f13b6e1494754d7a76326c123afdf2dbc71af647a3df2ba79e5e3d9c6e9b0c71, last paragraph) confirms the six fixes and the added integral check for this version and gives ACCEPT; no referee re-ran its programs. Labels, following ANS-156 Part 2 point 2: a perfect acyclic matching or a Morse boundary with only unit elementary divisors is a certificate, labelled "computer-assisted (exact; not independently re-run)"; statements resting on homology over finite fields only are NUMERICAL. In particular, §5 rests on finite-field data, and its last sentence ("§3 confirms numerically … every L(i,j) is a wedge") is NUMERICAL; the wedge itself is Theorem A (`proofs/results_2026-12-12d.md` §1). The programs and raw files named here (`emorse.cpp`, `lemmas.py`, `intervals.cpp`, `classify.py`, `shell.cpp`, `deletion.py`, `interval_export.py`, `v2/top1.cpp`, `out/`, `lower/`, `ints/`) are not part of this repository and are not refereed. No novelty is claimed. No human has checked this report.
