# ANS-148 (Claude): referee of ANS-130 §3 and ANS-142; independent reproduction of Krstic (4,4,2), (4,4,3)

Written 2026-12-12 00:48 JST (from `date`).

Scripts:
- multi.py: multi-colour poset.
- res.cpp: my minimal-generator homology over F_p.
- rchain.py: brute-force r(c) from all chains of Π̄_n.
- thin.py: thin recurrence against brute force.

Conditions: no Lean or git; one run at a time. One hm run did not complete within the resource limits, and the
method was then changed.

## 1. ANS-130 §3 (thin blocks)

### §3.1 recurrence: ACCEPT (one wording point)

**Line-by-line check.** Core blocks are mixed blocks of size ≥ 3. Every block (l,1) of P has second coordinate 1, so:
- each slot holds at most one core block (m,1), with 2 ≤ m ≤ l;
- the atom (0,2) never fits, and S ⊆ 𝒜 is a set, so the triangle term vanishes.

**Fit conditions.**
- (1,1) fits iff there is an empty slot, i.e. m < b.
- (2,0) fits iff some slot has first-coordinate residual ≥ 2. If m < b, an empty slot with l ≥ 2 works.
- "Both fit" must be read as: within one matching, (a) two empty slots, or (b) an empty slot with l ≥ 3, since (3,1) ≤ (l,1), or
  (c) an empty slot together with an occupied residual ≥ 2.
  - The text lists these conditions, but not explicitly as "in the same matching". Wording only.

**Resulting coefficients.**
- m = b: c = 1 − [(2,0) fits], so c = 1 iff every perfect matching is tight.
- m = b−1: c = −1 + [both], so c = −1 iff every injective matching has its empty slot at l = 2 and all residuals ≤ 1.
- m ≤ b−2: c = 0.
- Q = ∅ enters only for b = 1 (special iff l = 2). With Theorem 4 of ANS-120 this gives exactly the stated recursion.

**Numerical check.**
- I wrote the recurrence from the statement only; I did not read the author's thin.py.
- It agrees with brute-force μ(0̂,P) from the definition (an earlier program, mu.py) on all 55 thin cores with b ≤ 4 and a+b ≤ 15: 0 mismatches.

### §3.2 lemma: ACCEPT

**Tight Q ≠ P.**
- Parts equal to 2 cannot be lowered, since core parts are ≥ 2.
- So Q = 2^z ⊔ ρ', where ρ' lowers a nonempty subset of ρ by 1 each. This gives at most 2^{len ρ} − 1 terms, all with smaller excess.

**Special Q, |Q| = b−1.**
- In every matching the total residual is Σ l − Σ m. For Q = 2^{z−1} ⊔ ρ it equals 2, so the empty slot is a 2 and all other residuals are
  0. Hence Q is special, with coefficient −1, and contributes +M(Q).
- Every other special Q deletes a 2 and lowers a nonempty subset of ρ: smaller excess, at most 2^{len ρ} − 1 terms.
- The bound 2^{len ρ + 1} holds. ∎ as written.

**Numerical claims.** My recurrence, independently checked against brute force, gives for z = 0..4:

| family | values, z = 0..4 | claimed formula |
|---|---|---|
| M(2^z,3) | −1, −2, −3, −4, −5 | −(z+1) |
| M(2^z,3,3) | 1, 3, 6, 10, 15 | C(z+2,2) |
| M(2^z,3,4) | −3, −8, −15, −24, −35 | −((z+2)²−1) |

All three match the claimed formulas.

## 2. ANS-142

**Forest formula: ACCEPT.**
- An isomorphism of levelled, vector-labelled forests extends to a colour-preserving bijection. Level-1 nodes with equal labels
  contain the same numbers of each colour, so the converse holds.
- Independent check (rchain.py): I enumerated all chains of Π̄_n and canonicalised each lift. This gives D, max r, the D_j and N_1..N_3,
  which agree with the table for (5,2) and (7,0):
  - (5,2): D = 1, D_j = 0, −1, 0, N = 550, 23, 8, max r 4, 3215 chains;
  - (7,0): all D_j = 0, N = 110, 30, 10, max r 6, 313 chains.
- The same holds for (5,0), (4,1), (3,2), (6,0), (4,2), (3,3), (4,3), all with D = ν − PL. Here PL is recomputed from PLog(1+x+y), with
  PL(5,2) = 3.

**r(c) ≥ ∏ r(x_i, x_{i+1}): ACCEPT.**
- The map is well defined: orbit of a chain ↦ tuple of orbits of consecutive pairs.
- It is surjective by the top-down construction. G is transitive on the lifts of x_k, and at each step a representative pair can be moved
  so that its top matches the chosen σ_{i+1}.

**The example is strict: ACCEPT.** The chain {2,1,1,1} < {2,2,1} < {3,2} has steps r = 1 and 1 but r = 2. Confirmed by brute force; it
is the only such chain at (5,0), matching "1 of 17".

**Burnside argument: ACCEPT.**
- χ(X/G) = |G|^{-1} Σ_g χ(X^g) holds for finite G-CW complexes whose cells are fixed pointwise when fixed setwise. Δ(Π̄_n) is such a
  complex, because the vertices of a chain have distinct ranks.
- So equal fixed-point Euler characteristics would force χ̃ = PL, but ν(5,2) = 4 ≠ 3.
- The sentence about mark-table combinations over non-cyclic H is a remark, not a proof. It is harmless.

**§3 table, (7,3) row: GAP (an omission, not a wrong value).**
- D(7,3) = ν − PL = −20 − (−12) = −8 is correct; I recomputed PL from PLog(1+x+y).
- The row shows D_1..D_8 = −10, 25, −21, 2, 11, 10, 8, −9, which sum to 16. Since D = −Σ_{j ≥ 1} D_j with j running to max r − 1 = 35,
  the omitted tail Σ_{j ≥ 9} D_j must equal −8.
- Cause: layers.py prints `Dj[:8]` only (line 14 of layers.py).
- Check on the saved files: for every (a,b) with a+b ≤ 9 in layers7/8/9.pkl the tail j ≥ 9 is 0, so those rows are complete.
  - These include (7,2) and (6,3), even though their max r is 12 and 18.
- There is no pickle for the a+b = 10 run, so I could not recompute the D_j for (8,2) and (7,3). For (8,2), D_1..D_8 sum to 4 = −D, so its
  tail must sum to 0.
- Fix: mark the (7,3) row as truncated ("…", tail sum −8) and state that j runs to max r − 1. The other rows need no change.
- The individual D_9..D_35 values for (7,3) need the a+b = 10 run, which has no saved data.

## 3. Krstic's small counterexamples, reproduced independently

**Method.** res.cpp, my own code, written without consulting Krstic's minres.cpp, which I did not open.
- One generator sits at 0̂. For each y in a linear extension, the homology of the subcomplex of generators below y is computed by
  column reduction with representative cycles, and one generator of degree i+1 is attached per class.
- Then dim H_{i}(C(<y)) = β̃_{i−1}(Δ(0̂,y)).
- Validation against known values:
  - (4,4): mod 2 H4 = 1, H5 = 9; mod 3 and p: H5 = 8.
  - (5,4): H5 = 1, H6 = 14.
  - (4,2,2): mod 2 H4 = 2, H5 = 54; mod 3 and p: H5 = 52. This equals Krstic's SNF result.
- The poset is built from the definition by multi.py, with any number of colours.

**(4,4,2): n = 10, d = 7, 1259 elements.** Generic Smith normal form was not feasible: hm exceeded the resource limits for 43 M chains, and the
S core equals the beat-point core with 876 elements.
- mod 2: H5 = 2, H6 = 4, H7 = 322. mod 3 and mod 1000003: H6 = 2, H7 = 322.
- By universal coefficients:
  - H4(F_2) = 0, so H4 ⊗ F_2 = 0 and Tor(H4, F_2) = 0.
  - Hence H5(F_2) = H5 ⊗ F_2 = F_2².
  - H5(F_3) = H5(F_p) = 0, so H5 has no free part.
- Therefore **H̃_5(Δ;Z) = H̃_{d−2} is nonzero and is a 2-group** (finite; its 2-part needs exactly 2 generators). This agrees exactly
  with Krstic's field data.

**(4,4,3): n = 11, d = 8, 3058 elements.** At each of the six primes 2, 3, 5, 7, 999983 and 1000003: H6 = 1, H7 = 12, H8 = 1058, so
χ̃ = 1047.
- Integral consequence: H5(F_p) = 0 gives Tor(H5, F_p) = 0, so H6 ⊗ F_p = F_p for each tested p.
- Hence **H̃_6(Δ;Z) = H̃_{d−2} ≠ 0, PROVED modulo correctness of the computation.**
- Rationally: H6(Q) = 1 unless H6(Z) is finite with nontrivial p-part for each of the six tested primes, i.e. of order divisible by
  2·3·5·7·999983·1000003. NUMERICAL, not certified; Krstic's data say the same.

**Conclusion.** "Homology only in the top two degrees" is now refuted by our own code as well:
- integrally at (4,4,2) and (4,4,3);
- rationally at (4,4,3), up to the torsion caveat above.

The public text "Krstic's data, not reproduced here" can be updated for these two shapes.

---

*Editorial note (added on publication; not part of the report; lines 1–132 unchanged except lines 3, 11, 37, 91 and 111, which were neutralized: a working folder, task numbers and resource figures).* This report is **not refereed**. Its §3 reproduces two of Krstic's values numerically with separate code (a confirmation of those values, not a result beyond them); in particular the integral statements for (4,4,2) and (4,4,3) rest on the correctness of that computation and are not certified. The programs named in it are not part of this repository. See `proofs/results_2026-12-12c.md`.
