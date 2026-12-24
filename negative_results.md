# Negative results

Each item states a hypothesis or proof strategy that was tested and refuted, with the concrete counterexample.
All counterexamples were found and checked by exact computation (integer arithmetic). None is machine-checked
in a proof assistant.

## 1. R2.H1 (sign alternation) is false

Hypothesis of the merged Left to Solve reduction R2: (−1)^{|x|+1} μ(x, {n}) ≥ 0 for all factorizations x of n.
Smallest counterexample: n = 93312 = 2^7·3^6, x = the prime factorization (|x| = 13), μ = −57. Prime powers also
fail, first at n = 2^22, x = {8,8,8,8,4,4,2,2,2,2,2,2}, μ = 148. Details: `counterexamples.md` Part 1; checker
`compute/a369713_signcheck.py`.

## 2. R2.H2 (sub-additivity of the signed sums) is false

S±(n) ≤ 1 + Σ_{1<d<n, d|n} S±(d) fails at n = 2^42, 2^43, 2^44 (and holds for all n ≤ 10^7). Details:
`counterexamples.md` Part 2, `data/h2_table.md`; `compute/sdown.c` prints `42 -9549989373102`.

## 3. The sign clause of Mirzavaziri–Yaqubi Conjecture 8

"μ at the prime factorization is 0 or has sign (−1)^{Ω(n)+1}" fails at n = 93312 (μ = −57, Ω = 13). It was
refuted earlier at n = 2^7·3^7 (μ = +344) in the-omega-institute/trureturing issue #31640; ours is a smaller
counterexample. The vanishing clause holds for prime powers (`proofs/basic.md` §0).

Confirmation and extent (2026-12-11; numerical, exact): five independent computations give −57 (the ANS-115
source table, its referee ANS-118, the blind report ANS-120, its referee ANS-123, and the 24-line program
`data/nu_sign_check.py`). Among n = p^a q^b with a,b ≥ 2 and a+b ≤ 13 it is the only violation. The rule
also fails at p^k q^k for 7 ≤ k ≤ 20 (ν(k,k) > 0 while Ω is even) and at p^(k+1) q^k for 6 ≤ k ≤ 19
(ν(k+1,k) < 0 while Ω is odd); values outside the 17×17 square come from one algorithm only (the range was
extended to k = 20 on 2026-12-11, `proofs/results_2026-12-11b.md` §0). Infinitely many
counterexamples are likely but not proved. Integers with at least three distinct prime factors and
10 ≤ Ω ≤ 12 were not examined, so minimality in Ω is open. See `proofs/results_2026-12-11a.md` §0.

Note (2026-12-12): A. Krstic (preprint, Zenodo, 29 November 2026, DOI 10.5281/zenodo.24662811), Theorem 1(c), gives the same value −57 for λ = (7,6). According to the description of the record it also contains a computational check that this counterexample is minimal; that check was not examined here, and "minimality in Ω is open" above refers to this repository's computations. See `proofs/results_2026-12-12a.md` §2. Krstic's Table 1 tabulates the signs of μ for two colours with a+b ≤ 17 (`proofs/results_2026-12-12b.md` §3).

## 4. A local split/merge involution on merge chains does not exist

Elementary steps: a unit bump, or a slack-0 merge of two parts. All fixed-point chains ν → z of the split/merge
involution of `proofs/upper_bounds.md` §5 would have the same length, hence the same sign. Counterexample at
k = 10, from ν = (3,2,2) to z = (6,3), with three chains

    A = 322 → 52 → 63 (+),   B = 322 → 52 → 62 → 63 (−),   C = 322 → 62 → 63 (+).

B admits two operations (merge at t = 0 and at t = 1); A and C each admit only one, and both map to B. So no
"act at the first possible position" rule, for any order of the elementary steps, is an involution. The cause is
non-transitivity: 63 is a survivor step from 52 but not from 322.

## 5. Lemma (I) "inv(σ) ≤ C·r for critical chains" is false

In the lexicographic (Babson–Hersh) Morse matching, consider the created-size sequence s of a critical chain and
its inversion number inv. For x = 2³ 1^{2m+1} and the critical chain s = 3, 4, 2, 5, 2, 6, 2, 7, …, 2, M, k:

| k | r | inv | inv/r |
|---|---|---|---|
| 15 | 11 | 14 | 1.27 |
| 17 | 13 | 20 | 1.54 |
| 19 | 15 | 27 | 1.80 |
| 21 | 17 | 35 | 2.06 |

inv grows like r²/8 (`compute/bhinv.py`, `compute/bhprefix.py`).

## 6. Key injectivity for critical chains fails at k = 16

The encoding (merge tree, descent positions, delayed set) is injective on critical chains at k = 12 (657 chains)
and k = 14 (4,154), but has 26 collisions among 32,111 critical chains at k = 16. Smallest pair: x = 4·3·2⁴·1;
the two chains differ only in the order of two created parts of size 5, one from 4+1 and one from 3+2
(`compute/morse/`, `data/morse/`).

## 7. The lexicographic Morse route cannot give an exponential bound

A(x) := number of saturated chains x → (k) all of whose interior elements are skippable. These chains are
critical, so ΣA ≤ Σ#critical. Exact DP over covers (`compute/skipdp.c`, `data/skipdp_out.txt`):

| k | ΣA | rate per step | log ΣA / k |
|---|---|---|---|
| 20 | 7.11e5 | 2.67 | 0.674 |
| 30 | 4.08e10 | 3.19 | 0.814 |
| 40 | 1.01e16 | 3.63 | 0.921 |
| 50 | 7.11e21 | 3.99 | 1.006 |
| 60 | 1.15e28 | 4.30 | 1.077 |

The rate keeps rising (S(k) has rate about 2.3–2.6), and ΣA(60) = 1.15e28 > S(65) ≈ 9.2e23. Tie-breaks inside
equal-size creations do not help (Σ#crit changes by 2–3%). The excess comes from coincidence intervals: a rank-2
interval with m atoms has m − 1 skippable chains under any lexicographic order.

## 8. Convolution submultiplicativity is false

Candidate: |c_ν(m)| ≤ C^{|ν|} Σ_{m′+m″=m} |c_{ν′}(m′)||c_{ν″}(m″)| for a split ν = ν′ ⊔ ν″. For ν = (2,2),
ν′ = ν″ = (2): |c_{22}(m)| = 15, 177, 1973, 8361 at m = 10, 20, 30, 36, while the convolution is 11, 21, 31, 37
(`data/coredata_12_40.json`). c_ν grows like β(ℓ(ν))^m with β increasing in the number of parts.

## 9. Shift invariance fails for three or more parts

Is c_ν(m) = c_{ν − min ν + L}(m) for large L (only the gaps matter)? Exactly equal for (3,2), (4,2), (2,2)
(m ≤ 12), but not for three or more parts (`compute/fc/shift.py`; columns: small parts / shifted):

| ν | first m | values from that m on |
|---|---|---|
| (4,3,2) | 2 | 13/12, 23/21, 38/33 |
| (3,2,2,2) | 2 | 12/10, 28/20, 56/34 |
| 2^4 | 3 | 7/5, 15/8, 30/13 |
| 2^6 | 3 | 17/13, 48/22, 111/23 |
| (3,3,3) | 10 | 59/60, 83/85, 121/125 |

Pure-ones blocks that coincide with small parts are the dominant source of growth; the gap walk of
`proofs/two_large_parts.md` describes only cores with all parts larger than m.

## 10. "D_ℓ ≤ C^ℓ" is false

D_ℓ(β) := max over cores with ℓ parts (k ≤ 30) of |c_ν(m)|/β^m. For β = e: 1, 1, 2.21, 9.56, 50.3, 308, 816, 2028,
5768, 10013 for ℓ = 1..10 (`compute/fc/dell.py`). The maximisers for ℓ ≤ 6 are staircases such as 765432 ∪ 1²,
with |μ| ≈ (ℓ−1)!. In terms of the core size this is harmless ((ℓ−1)! = e^{O(√|ν| log|ν|)}), and the data are
consistent with a bound B^{|ν|}.

## 11. "y_a^{1/a} → e" is doubtful

y_a := lim_v |μ(2^a, v^a)|^{1/v} (the per-bin growth of the balanced cores, computed exactly with the walk model
of `proofs/upper_bounds.md` §3–§5; `compute/walk.c`, `data/y_a.tsv`). Δ ln y_a = ln y_a − ln y_{a−1} is 0.9851,
0.9945, 1.0025, 1.0093 for a = 11..14, so ln y_a − a stopped decreasing at a = 12 and increases afterwards.
Hence y_a^{1/a} probably converges to a limit above e. (Heuristic only: the increments of Δ ln y_a, 0.0094,
0.0080, 0.0068, shrink by a factor of about 0.85; extrapolating geometrically gives Δ → about 1.05, i.e.
y_a^{1/a} → about e^{1.05} ≈ 2.85.) It cannot exceed 5.22: y_a ≤ C(1.55)^a by
`proofs/upper_bounds.md` §6.

## 12. The Theorem-1 involution does not extend to repeated mixed blocks

(ANS-128, not refereed; numerical, exact.) In the core recurrence of ANS-120, adding an absent size-2 block negates
the weight and two copies give 0 (Theorem 1). For mixed blocks of size ≥ 3 nothing of the kind holds: among the
194,216 core weights with σ ≤ (15,15), only 822 are zero, and the smallest repeated mixed block already has
w({(2,1),(2,1)}) = 1. Also w((3,3)^m) = −3, −8, 194, 586, −48073 for m = 1, …, 5. The largest weights sit on
two-block cores with distinct blocks, so an involution deleting repeated blocks would not remove them anyway.
See `proofs/results_2026-12-11c.md` §2 and `reviews/ANS-128-claude-signed-cancellation.md` §1.

## 13. The complementation formula fails in V_(a,b)

(ANS-128, not refereed; numerical, exact.) For x = {(a,0),(0,1)^b} the complements of x are exactly
y_λ = {(1,λ_1),…,(1,λ_a)}, λ a partition of b into at most a parts. The Björner–Walker/Crapo identity
ν(a,b) = Σ_λ μ(0̂,y_λ)μ(y_λ,1̂), valid in lattices, fails: the smallest counterexample is (a,b) = (3,2) with
ν = 2 and right side 1; also (4,2): −3 against −1, (5,4): 13 against 7. In particular V_(3,2) is not a lattice.
See `proofs/results_2026-12-11c.md` §2 and `reviews/ANS-128-claude-signed-cancellation.md` §3.

## 14. The fibre theorem does not apply directly to the orbit map

(ANS-132, not refereed; paper proof with computed Betti numbers.) Let G = S_a × S_b act on Π̄_n, n = a+b, and let
Π̄_n → V̄_(a,b) be the orbit map. If the Björner–Wachs–Welker fibre theorem applied (in either orientation), its
equivariant form would give β_d(V̄_(a,b)) ≤ dim H̃_d(Π̄_n)^G. At (5,2) the right side is 3 and β_d = 4; likewise
(5,3): 7 < 8 and (6,2): 3 < 5. The lower fibres already fail at n = 4; the upper fibres first fail at (4,2), each
time by exactly one degree. See `proofs/results_2026-12-11d.md` §3 and `reviews/ANS-132-claude-fibre-connectivity.md`.

## 15. The thin-block family does not determine the diagonal

(ANS-130, not refereed; numerical.) For thin cores {(l_1,1),…,(l_b,1)}, max |M|^(1/(a+b)) is 1.000, 1.204, 1.301,
1.368, 1.380, 1.386, 1.392 for b = 1, …, 7 (a ≤ 2b+14), against |ν(k,k)|^(1/2k) ≈ 2.18 at k = 18: the family governs
the row rates, not the diagonal amplitude. Also, the equal-parts recurrence at b = 4 has degree 7 in t = x^4, so the
pattern "deg P_b = b" of ANS-129 fails at b = 4. See `proofs/results_2026-12-11d.md` §4 and
`reviews/ANS-130-claude-two-top-degrees.md` §3.

## 16. No product bound for two-block lower intervals

(ANS-135, not refereed; paper proof.) A bound β_top((0̂,{u,v})) ≤ K β(u)β(v), with β the top Betti number of V̄_u
and a constant K, would close the coatom inequality β_d ≤ Σ_c β_top((0̂,c)) with an exponential majorant. It fails:
for x = {(1,i),(1,i)}, μ(0̂,x) = F_(i−1) by ANS-120 Theorem 3, so the total Betti number of (0̂,x) is at least F_(i−1),
while V̄_(1,i) ≃ S^(i−2) (ANS-133) gives β(1,i) = 1. Small exceptions occur already for a+b ≤ 8, e.g. {(1,3),(1,2)}:
2 against 1. See `proofs/results_2026-12-11d.md` §5 and `reviews/ANS-135-claude-top-betti-bound.md` §B.2.

## 17. Conjecture G is false for upper intervals

(ANS-139, not refereed; numerical, cross-checked by three programs.) Conjecture G of ANS-132 stated that every upper
interval W̄(v) has H̃_i = 0 for i < |v|−4. For v = {(3,0),(2,0),(2,0),(1,1),(1,1),(1,0),(0,2),(0,1)} (an upper interval
of V_(10,5)), W̄(v) has dimension 5 and H̃_3 = 30, H̃_4 = 11, H̃_5 = 1260; independently of the low-degree output, the
top Betti number 1260 and μ(v,1̂) = −1279 force rational homology below degree 4. For the one-colour λ = (8,7,4,3,3,2,2,1)
⊢ 30, H̃_3 = 6, H̃_4 = 176, H̃_5 = 1262. Each contains a rank-4 interval whose open part is S² ⊔ S² (two disjoint pairings).
Concentration for the full V̄_(a,b) is not refuted: every interval of V_(a,b) with a+b ≤ 10 is top two. (Correction 2026-12-12: concentration for the full V̄_(a,b) is refuted by Krstic's data (numerical, not reproduced here; ANS-145, not refereed) at (8,6); see §21.)
See `proofs/results_2026-12-11f.md` §0 and `reviews/ANS-139-claude-coatom-induction.md` §3.

## 18. The coatom induction breaks at the coatom step

(ANS-139, not refereed; paper proof plus numerical.) Building P̄ rank by rank, top-two concentration holds iff each
step satisfies a surjectivity condition (S_k) (Proposition 2 of ANS-139). At the coatom step k = R−2 this says that
H̃_(D−2)(P̄ minus its coatoms) is generated by the coatom lower intervals. No condition on proper intervals implies it
(a rank-4 example with all proper intervals chains has H̃_0 ≠ 0 in dimension 2), and it fails for the upper intervals
of §17. In V_(a,b), depth ≥ dim fails from mass 15 on. See `proofs/results_2026-12-11f.md` §1.

## 19. The perturbation expansion in ζ_r − ζ does not reach PL

(ANS-142, not refereed; numerical.) In the chain-lifting correction D = ν − PL = Σ_c (−1)^(dim c)(1 − r(c)) of
ANS-120 (26), r(c) is not a product of the step counts r(x_i, x_(i+1)) (it is a count of levelled forests and is
bounded below by that product; one colour, {3,2} > {2,2,1} > {2,1,1,1}: steps 1 and 1, r(c) = 2). The
multiplicative surrogate μ_(ζ_r) with step weights is not PL: (5,0): −1 vs 0; (3,3): −1 vs −3; (5,2): −5 vs 3;
(4,3): −1 vs 5; (6,2): 8 vs −3; (5,3): 9 vs −7; (4,4): 2 vs −8. So the incidence-algebra expansion around ζ_r
relates ν to μ_(ζ_r), not to PL. See `proofs/results_2026-12-12a.md` §4.

## 20. No orbit-space (Burnside / regularisation) construction gives ν

(ANS-142, not refereed; paper proof.) For a finite G-CW complex X, χ(X/G) = (1/|G|) Σ_g χ(X^g). If
X/G ≅ Δ(V̄_(a,b)) and χ(X^g) = χ(Δ(Π̄_n)^g) for all g (for instance if X is G-homotopy equivalent to Δ(Π̄_n)),
then χ̃(Δ(V̄_(a,b))) = PL. This fails at (5,2) (ν = 4, PL = 3). See `proofs/results_2026-12-12a.md` §4.

## 21. Top-two concentration for V̄_(a,b) is false

(Krstic's data, `betti.json` of the Zenodo record DOI 10.5281/zenodo.24662811; numerical, not reproduced here; read
in ANS-145, not refereed.) The conjecture that H̃(Δ(V̄_(a,b))) is concentrated in the top two dimensions d = a+b−3 and
d−1 fails. The smallest two-colour case is (8,6), d = 11: H̃_9 has rank 1 at every odd prime used and rank 4 at p = 2,
H̃_10 = 400, H̃_11 = 226, and μ = −1 + 400 − 226 = 173 = ν(8,6). Further two-colour shapes with homology at d−2:
(8,7), (9,6), (8,8), (10,6), (11,6), (12,6), (13,6). The concentration holds in those data for every two-colour shape
with a+b ≤ 13 and for (7,7), (9,5), (10,4). With three or more colours: 2-torsion at d−2 from n = 10 ((4,4,2),
(4,2,2,2), (2,2,2,2,2)), rational homology at d−2 from n = 11 ((4,4,3), (5,4,2)), homology at d−3 for (5,4,4) and
torsion at d−4 for (4,4,4,2). The values for (4,4,2) and (4,4,3) were reproduced numerically here with separate code (ANS-148, not refereed):
(4,4,2) mod 2 H5 = 2, H6 = 4, H7 = 322, mod 3 and mod 1000003 H6 = 2, H7 = 322, so H̃_5(ℤ) is a nonzero 2-group;
(4,4,3) H6 = 1, H7 = 12, H8 = 1058 at six primes. (8,6) is not reproduced. Torsion occurs at the primes 2 and 3 and not only in H_(d−1). Consequently the
"overtaking = sign change" description and "2-torsion only, in H_(d−1)" are statements about the range a+b ≤ 13.
See `proofs/results_2026-12-12b.md` §1.

## 22. Iterated absolute values in the core recurrence of ANS-120 give no exponential bound

(ANS-396, Codex; refereed by Claude and, as part of Appendix B, by a separate Codex run; paper proof.) Replace every
term of the recurrence ω(P) = −Σ_(Q≺P) c(P,Q)ω(Q) over mixed states by its absolute value. The resulting bound K for
|ν(k,k)| satisfies K ≥ A_q² with A_q = q!·Π_(j<q)(j!)² at k = 3q(q+1), so log K ≥ (1/3 − o(1)) k log k along this
subsequence, and no bound C^k holds for all k. The same is true if all contributions of smaller total content are first
evaluated exactly and the triangle inequality is then iterated at the states of content (k,k). This concerns one recurrence
and one way of using it. It is not a statement about absolute-value methods in general, nor about the size of ν(k,k). A
single application of the triangle inequality at the top, condition (27) of ANS-120, is not excluded and remains open. The
values of K for k ≤ 8 were already in ANS-125 §2.1 (numerical). See `papers/moebius-order/paper.md`, Appendix B,
Theorem B.4.
