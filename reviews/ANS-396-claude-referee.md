# Review of ANS-396 (balanced region: obstruction to absolute-value bounds)

Object: `reviews/ANS-396-codex-balanced.md`, sha256 `80cff5e8252b203f51db53fbb3ea9b3b7b816c7187d4b9cdc918634ac2df62d4`
(the hash was the same at the start and before writing this report).
Reviewer: Claude. The author is Codex, so the two models differ. The author's `verify.py` was not opened; its output
file `verification.json` was opened only after my own programs had finished.

**Verdict: the theorem (5), (6) and the bound (19) are CORRECT.** No WRONG item. One GAP, in the wording of Section 5
(lines 299-307): it can be read as excluding a single use of the triangle inequality. Only the iterated bound (18) is
excluded, and the one-step route is open. A corrected wording is given in item 9.

## 1. Judgement table

| # | Claim (lines of ANS-396) | Verdict | Basis |
|---|---|---|---|
| 1 | (1), (2) are ANS-120 Section 6, (19), (20) (35-49) | CORRECT | Same text, same class of cores, same sum. (2) should say "for every nonempty core P". ANS-120 (Codex) was refereed in ANS-123 (Claude), Theorem 4 "CORRECT". |
| 2 | M is the least supersolution; \|w\| <= M; B >= M for every B in (4) (52-68) | CORRECT | Induction on rank; M satisfies (4) with equality. |
| 3 | (7): same total implies c = 1 (92-101) | CORRECT | proof below; all same-total pairs for k = 2..6 (216 at k = 6) |
| 4 | (9), (8), (10): seeds (109-158) | CORRECT | proof below; all r,s <= 6 by direct packing |
| 5 | (11), (12): product paths (162-198) | CORRECT | proof below |
| 6 | (13), (14): S_N >= A_q (200-234) | CORRECT | proof below; it is ANS-116 Theorem 4, refereed in ANS-117 (Codex, separate run) |
| 7 | (6), (15) and the form in n = 2k (236-261) | CORRECT | proof below |
| 8 | (16)-(19), g_t(P_{N,N}) = 1 (263-297) | CORRECT | proof below |
| 9 | "insufficient if one subsequently bounds the fixed-total predecessor sum term by term"; "the precise failing step" (299-307) | **GAP (wording)** | item 9 below |
| 10 | The interval [P_{N,N},{Nu,Nv}] is I_N x I_N; Moebius number 0 for N >= 3 (309-317) | CORRECT | proof below; N <= 5 by computation |
| 11 | Tables of Section 6 (319-358) | CORRECT | all numbers reproduced, Section 3 below |
| 12 | Scope: lines 3-9, 61-68, 88, 375-377 | CORRECT | with the limits listed in Section 4 |
| 13 | Relation to earlier work (362-371) | CORRECT, incomplete | Section 5; the external searches were not repeated |

## 2. Proofs checked by hand (proof, handwritten; this section is the referee's own derivation)

**Item 3.** If Q fits into P and sigma(Q) = sigma(P), every receiving block is filled exactly. A nonempty S adds positive
total, so Q with S does not fit. Only S = empty remains in (1).

**Item 4.** A core block has size at least 3 and u, v have size 3, so a core block inside u or v equals it. The core
predecessors are the P_{i,j}, and d copies of u and e copies of v stay free. The block u admits (2,0) and (1,1), v admits
(0,2) and (1,1), and no bin admits two atoms (size 4 > 3). Cases:
(1,0): 1-2 = -1. (d,0), d >= 2: 1-2+1 = 0. (1,1): each atom and each pair fits, the triple needs three bins, 1-3+3 = 1.
Both types and d+e >= 3: every subset fits, sum 0. These are all cases up to symmetry. The recurrence for w then has the
constant solution 1, also on the boundary r = 0 or s = 0. With absolute values it is the Delannoy recurrence.

**Item 5.** All states a*u, b*v are cores. Phi is injective because u and v are linearly independent. The first half of a
path changes only lambda, the second only kappa, so the pair of chains is recovered from the path. All steps are strict
comparisons of equal total, with coefficient 1 by (7); the last step {Nu,Nv} -> {(3N,3N)} is of the same kind.
M is a sum over paths of products of nonnegative coefficients, so distinct paths add. (3) has one term per state Q, so
assignments are not counted twice. The bound is not sharp: interleaving the two chains gives C(2N-2,N-1)*S_N^2
paths from P_{N,N} to {Nu,Nv}. This does not matter for (6).

**Item 6.** |rho|+l(rho) <= ql+l <= q(q+1). The number of ones falls by 1 when a row grows and by 2 when a row starts, and
the new diagram satisfies the same inequality, so the ones needed are present. Removing 1 from each part >= 2 recovers rho.
At the q x q square the number of ones is N-q^2-q = 0. The antidiagonal orders give q!*prod_{j<q}(j!)^2 chains.

**Item 7.** For q = 2h the lengths >= h are h,...,2h,...,h, that is 2h+1 of them. A_q^2 >= (h!)^{2(2h+1)} and
6N = 12h(2h+1) give the exponent 1/(6h). Since log A_q = q^2 log q + O(q^2), k = 3q^2+O(q) and
k log k = 6q^2 log q + O(q^2), the constant is 2/6 = 1/3, and 1/6 in n = 2k. The statement is along
k = 3q(q+1), which is what (6) and (15) say.

**Item 8.** If Q precedes P and sigma(Q) is not t, then sigma(Q) is smaller than t, so (16) uses only smaller totals;
(17) is (2) with (7). A core of total t below P_{N,N} fills every bin, and each core block in a bin equals the bin, so
it is P_{N,N}. Hence the sum in (17) is empty, g_t(P_{N,N}) = w(P_{N,N}) = 1 and B_t(P_{N,N}) = 1. All coefficients in
(18) are 1 and |g_t| >= 0, so the paths of item 5 give (19).

**Item 10.** In equal total every block of an intermediate state is a*u+b*v. Blocks assigned to Nu add up to Nu exactly,
so b = 0 for each of them. The same argument shows that the order is the product order. I_N has a single atom for
N >= 2, and for N >= 3 it is not the top, so the Moebius number is 0.

### Item 9: the gap in wording

Lines 299-307 name the single inequality |g_t(P) - sum w(Q)| <= |g_t(P)| + sum |w(Q)| as "the precise failing step".
What is proved is that the *recursion* (18), in which this inequality is applied again at every state of total t, fails.
One application, at the top state only and with the exact |w(Q)|, is not excluded:

- By (17) and ANS-120 (8), g_t({(k,k)}) = 1-k for every k >= 2. So one application at the top is
  |nu(k,k)| <= (k-1) + sum_{|Q|>=2, sigma(Q)=(k,k)} |w(Q)|.
- This is the diagonal case of ANS-120 (9) with its sufficient condition (27), called (S1) in ANS-123 Section 2.6.
  An exponential bound on that sum would give the target on the diagonal. It is unproved and not refuted.
- Computation (k = 2..7): the one-step value is 1, 3, 8, 26, 88, 856; the iterated B_t is 1, 3, 8, 26, 130, 1318.

A reader of lines 299-307 could therefore wrongly file (27)/(S1) as a closed route. Suggested replacement for line 299:

> Hence exact cancellation among all smaller-total contributions is insufficient if the triangle inequality is then
> applied at every state of total t, that is, if one uses the recursion (18). A single application at {t} with the exact
> values |w(Q)| is not excluded; it is the sufficient condition (27) of ANS-120, which remains open.

and "This identifies the precise failing step" should become "The step that fails when it is iterated is". Line 375 ("the
defined absolute-value core recurrences") is accurate and needs no change.

## 3. Recomputation (computation; own programs, exact integers)

`check.py` builds V_(k,k) by merging two blocks, computes w = mu(0,P) from the definition, tests "fits into" by membership
in down-sets, and only then forms c, (2), (3), (16), (18). `chains.py` uses a direct packing test and separate code for
partitions.

| Check | Result |
|---|---|
| (2) against the definition, k = 2..6 | 0 differences on 4, 10, 27, 66, 163 cores |
| nu(k,k), k = 2..6 | -1, -3, -8, -18, -4 |
| M({(k,k)}), k = 2..6 | 3, 13, 210, 4482, 142088 |
| k = 6: states, cores, strict pairs, same-total pairs | 1043, 163, 3824, 216 |
| same-total coefficients different from 1, k = 2..6 | 0 (of 0, 1, 11, 52, 216) |
| (9), r,s <= 6, direct packing | 0 differences; all weights 1 |
| (10), the 11 seeds in the 6 x 6 box | M values are the Delannoy numbers (1, 3, 5, 13) |
| S_N at N = 2, 6, 12, 20 | 1, 11, 39700, 71158660160 |
| A_q, q = 1..4 | 1, 2, 24, 3456 |
| (13): injective; one-cell steps that are merges, q = 1..4 | yes; 1, 6, 30, 140, all of them |
| g_t(P_{2,2}), B_t(P_{2,2}) | 1, 1 |
| [P_{N,N},{Nu,Nv}], N = 1..5: size | 1, 4, 9, 25, 49 = p(N)^2 |
| the same: Moebius number | 1, 1, 0, 0, 0 |
| the same: saturated histories | 1, 2, 6, 80, 1120 = C(2N-2,N-1)*S_N^2 |

These agree with every number printed in Section 6 of ANS-396.

Controls (k = 5, 66 cores; number of weights that then differ from the definition):

| Change | Differences |
|---|---:|
| one coefficient negated, c({(3,3)},{(2,1),(1,2)}) | 14 |
| one coefficient negated, c({(2,1),(1,2)},empty) | 46 |
| the triple S left out of (1) | 40 |
| all nonempty S left out | 61 |
| (13) without the "+1" | not injective |

The bound (5) is asymptotic. A_q^2 first exceeds 2.2149^(2k) (the rate of the published nu(20,20)) at q = 47, k = 6768
(`threshold.py`, floating point). The finite tables check the ingredients of the theorem, not the growth itself.

## 4. What the theorem covers

Covered: every nonnegative B with (4) for the coefficients c(P,Q) of ANS-120, also after a positive reweighting that is
undone at the end, and the recursion (18). The word "precisely" in line 61 is right as a definition of the class.

Not covered, and not claimed in lines 3-9, 88 and 375-377:

- the row-transfer majorant of ANS-125 Section 2.1, first table, and any other recurrence for nu;
- bounds that group terms of (2) before taking absolute values, or use exact weights or signs within the total t;
- one application of the triangle inequality at the top (item 9);
- the size of nu itself, and diagonal k outside the subsequence k = 3q(q+1) as far as the rate (15) is concerned.

A public text should say "this recurrence", not "absolute-value methods" in general.

## 5. Overlap with the published negative results

- `negative_results.md` (public commit ffa2c06): no item states this. The nearest are Section 7 (lexicographic Morse
  route, one colour) and Section 10; both concern other quantities.
- `proofs/results_2026-12-11b.md` Section 2 (from ANS-125) already has M({(k,k)}) = 3, 13, 210, 4482, 142088, 6071882,
  335558728 for k = 2..8, labelled NUMERICAL, and states that positive majorants do not close. ANS-396 proves this for
  the core recurrence. Its table of M is therefore a recomputation of published values; line 368 should say so.
- `proofs/results_2026-12-07a.md` Section 5 (ANS-116, ANS-117) already has (14) and the superexponential raw chain count.
- ANS-123 Section 2.5 already says, without proof, that iterating absolute values through (20) meets a superexponential
  chain count. ANS-396 does not cite it and should.
- Not found in these files: the seed identity (8), (9), the embedding (11), (12), and (19).

If it is added to `negative_results.md`, the "What remains" line of `results_2026-12-11b.md` ("No positive majorant ... of
the forms tested", NUMERICAL) can point to it for the core recurrence only.

## 6. Not checked

The external searches of line 371; `verify.py` itself; the proof of ANS-120 Theorems 1, 2, 4 beyond the numerical agreement
above (it rests on ANS-123).

Programs of the referee (not published): `check.py`, `check.out`, `chains.py`, `chains.out`, `onestep.py`, `onestep.out`, `threshold.py`, `threshold.out`.

---

*Editorial note (2026-12-24; added on publication, not part of the report).* The object of this review is ANS-396 before the changes made on publication. SHA-256 of the report before these changes: `10dd30ac210a52acc305f5056a5812ca0c7d44ec6b9561858ae0a01edd372ed9`.
