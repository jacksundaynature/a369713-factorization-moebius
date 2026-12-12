# ANS-165 — b = 3, Lemma 2: coatom-wedge certificates for L(y), and where they fail

Written 16:58–16:59 JST, 2026-12-12. This file supersedes nothing: it collects and re-certifies the Lemma 2 material
of ANS-155 §2.2–2.3 in one place, with every instance re-run (16:20–16:58 JST).

## 0. Setting and notation

- Notation:
  - V_{a,3} is the poset of multiset partitions; S is the support subposet. Lower intervals are computed in S
    (L_S ≃ L_V, ANS-150).
  - A block (r,c) has r reds and c blues. Singletons (1,0) are not written.
  - J(m,l) = {(m,2),(l,1)}.
  - y_{a,l} = J(m,l) with m = a − l.
  - D(p,q,r) = {(p,1),(q,1),(r,1)}.
  - L(x) = (0̂, x) in S.
- **Lemma 2** (as in ANS-154): H̃_*(L(y_{a,l}); Z) is free and concentrated in degree a − 1.
- **Coatom wedge principle.** Let M be a set of coatoms of L(y) such that L(y) ∖ M is contractible. Then
  L(y) ≃ ⋁_{c∈M} Σ L(c).
  - If all the L(c) satisfy the statement inductively, so does L(y), with β(L(y)) = Σ_{c∈M} β(L(c)).
  - Every c used below is unflagged: J(·,·) or D(·,·,·).
- The case l = 0 is Theorem A (ANS-150) and is not treated here.

## 1. Labels

- **collapsible (certified)**, computer-assisted, exact, not independently re-run:
  - the complement L(y) ∖ M was first beat-reduced;
  - the program `emorse` then found an acyclic matching on its order complex with 0 critical cells;
  - hence the complement is collapsible, in particular contractible.
- **Z-homology (exact)**, computer-assisted, not independently re-run: integral homology of a Morse complex of the
  complement, with its Smith normal form. "div none" means torsion-free; "div 2" means a Z/2 summand.
- Nothing in this file is NUMERICAL (finite-field only). The β values are the integral top Betti numbers of
  ANS-155 §2.1 (`data/lem_*.csv`).

## 2. Positive: the rules (all instances a ≤ 10 outside the open region)

| case | M | consequence |
|---|---|---|
| l = 1 | {J(m,0)} = {y_{a−1,0}} | L(y_{a,1}) ≃ Σ L(y_{a−1,0}) |
| l ≥ m, (a,l) ≠ (6,3) | {J(m,l−1)} = {y_{a−1,l−1}} | L(y_{a,l}) ≃ Σ L(y_{a−1,l−1}) |
| (a,l) = (6,3) | {J(3,2), D(0,3,3)} | L ≃ Σ L(y_{5,2}) ∨ Σ L(0,3,3); 3 + 1 = 4 |
| 2 ≤ l < m, m ≤ 6 | {J(m−1,l), D(0,l,m)} | L(y_{a,l}) ≃ Σ L(y_{a−1,l}) ∨ Σ L(0,l,m) |

**Certified instances.** Each line of the data files names y, M and the result. All 48 instances are collapsible
(certified), with each element of M checked to be a coatom of L(y).
- a = 3..8, all l ≥ 1: 33 instances (`data/certify_lemma2.txt`).
- a = 9, 10, all l ≥ 1 except the open region: 15 instances (`data/certify_lemma2_9_10.txt`).
- The third and fourth rows of the table, in detail:
  - (6,3);
  - (a,l,m) = (5,2,3), (6,2,4), (7,2,5), (7,3,4), (8,2,6), (8,3,5), (9,3,6), (9,4,5), (10,4,6).

**Remarks.**
- (8,2) is J(6,2) with a = 8, the case ANS-154 §5 was stuck on: L ≃ Σ L(J(5,2)) ∨ Σ L(0,2,6), with 7 + 2 = 9.
  Alternative sets also occur, e.g. (9,3) also works with {J(5,3), D(1,3,5)} (`data/covy2.txt`).
- For l = m the single coatom J(m,l−1) suffices for m = 2, 4, 5, but not for m = 3 (the (6,3) exception). There
  β(6,3) = 4 ≠ β(5,2) = 3, and the extra summand is D(0,3,3).
- These are **per-instance** certificates. An all-a proof of the bottom row needs a family argument: show that
  L(y) ∖ {J(m−1,l), D(0,l,m)} is collapsible for every a with m ≤ 6. A natural route is a closure operator or a
  type lemma reducing to a base case; I have not attempted one.
- The other two rows (l = 1, l ≥ m) are probably the easier family statements: one coatom, and the complement is
  likely a cone.

## 3. Negative: the open region m ≥ 7, 2 ≤ l < m (within a ≤ 10: (9,2), (10,2), (10,3))

**What was tested** (`covy3.py`, output in `data/covy3_negative.txt`).
- Take all coatoms of L(y) in S, both flagged and unflagged, and compute β(L(c)) for each (8, 9 and 8 coatoms).
- A coatom wedge forces β(L(y)) = Σ_{c∈M} β(L(c)), because all homology is free and in one degree. So every
  subset M of coatoms with this β-sum was enumerated, and the integral homology of L(y) ∖ M was computed for each.
- **Result: no candidate works.** Every complement has nonzero homology in the two top degrees (a−1, a−2):

| y | β(L(y)) | candidate sets | complements (H_{a−1}, H_{a−2}) |
|---|---|---|---|
| (9,2) = J(7,2) | 13 | 3 | (Z², Z²) torsion-free; (Z², Z²) with Z/2; (Z², Z²) with Z/2 |
| (10,2) = J(8,2) | 17 | 8 | Z^5,Z^5 (2 sets); Z^4,Z^4 (4 sets); Z^2,Z^2; Z^3,Z^3 — all torsion-free |
| (10,3) = J(7,3) | 20 | 5 | Z^7,Z^7; Z^5,Z^5 (3 sets); Z^2,Z^2 — all torsion-free |

The candidate sets, with the β of each coatom (`data/covy3_negative.txt` has the full list):
- (9,2): coatom β's are 7, 7, 2, 9, 2, 7, 3, 8. The candidates are:
  - {(7,1)(2,1)(0,1), J(6,2), (6,1)(2,1)(1,1)};
  - {(7,1)(2,1)(0,1), (5,1)(2,1)(2,1), (4,1)(3,1)(2,1)};
  - {(6,1)(2,1)(1,1), (5,1)(2,1)(2,1), (4,1)(3,1)(2,1)}.
- (10,2) and (10,3): see the data file.
- The analogue {J(m−1,l), D(0,l,m)} of the m ≤ 6 rule is not even a candidate in any of the three cases: its β-sum
  is too small (gaps below).

**β-gaps** for the natural pair {J(m−1,l), D(0,l,m)}, i.e. β(L(y)) − β(J(m−1,l)) − β(L(0,l,m)):
- (9,2): 13 − 9 − 2 = 2;
- (10,2): 17 − 13 − 2 = 2;
- (10,3): 20 − 13 − 3 = 4.

**Scope of the negative.**
- It rules out exactly the decompositions "L(y) ∖ M contractible, M ⊆ coatoms of L(y)".
- It does not rule out:
  - removing non-coatom elements;
  - discrete-Morse or closure arguments that do not split L(y) as a wedge;
  - proving Lemma 2 there via the connecting maps (explicit bases).
- The β-filter assumes each L(c) has its homology in one degree, free. This holds for all c above: they are
  smaller instances of Lemmas 1–2, which are verified for a ≤ 10 (ANS-151 §2).
- The failure is already rational: every complement has positive Betti numbers. Two of the (9,2) complements also
  carry a Z/2.

**Status of Lemma 2 after this file.**
- Proved per instance for a ≤ 10 outside m ≥ 7 by §2, and as data for a ≤ 10 everywhere (ANS-151).
- Open as a general statement:
  - (i) family proofs of the four rules in §2;
  - (ii) the region m ≥ 7, 2 ≤ l < m, which has no coatom wedge.

## 4. Data and scripts (not part of this repository)

| file | content |
|---|---|
| `certify.py` | builds y and M for each (a,l) by the rules of §2; asserts M are coatoms; certifies the complement |
| `data/certify_lemma2.txt` | a = 3..8 (33 lines, all collapsible) |
| `data/certify_lemma2_9_10.txt` | a = 9, 10 (15 certified; 3 open-region lines marked skipped) |
| `covy3.py`, `data/covy3_negative.txt` | §3: all β-matching coatom subsets and their complements' Z-homology |
| `covy2.py`, `data/covy2.txt` | the same search for all l at a = 9, 10 (alternative working sets) |
| `covy.py`, `data/covy.txt` | the first unfiltered search, a ≤ 8 |
| `data/lem_*.csv` | β(L(y_{a,l})) and β(L(p,q,r)), integral |
| `cov.py` (homology routine), `poset.py`, `export.py`, `emorse` | shared code |

---

*Editorial note (added on publication; not part of the report; line 107 was neutralized: a working folder).* Source version sha256 3d045489c574925993b49f717435cf66e125f0255a208e175dac3580113594cf (118 lines). This data report is by Claude and is **not refereed**. Its certificates are computer-assisted, exact, and not independently re-run; they are per-instance and do not prove Lemma 2 for all a. Its negative result covers only the three cases (9,2), (10,2), (10,3). The programs, data and logs named in the report are not part of this repository. See `proofs/results_2026-12-12g.md` §4. No human has checked this report.
