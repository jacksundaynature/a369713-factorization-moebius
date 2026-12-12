# ANS-156 (Claude, separate instance): referee of ANS-154 (Lemma 1 for b = 3)

Written 2026-12-12 12:40 JST (from `date`). No Lean. All runs were made
one process at a time, within fixed resource limits.

**Refereed version:** ANS-154 (an earlier version)
- 10459 bytes, 153 lines, mtime 2026-12-12 12:33:27 JST.
- sha256 28885589ee3abd9b5035b176c2136620a8ed14515ccef6e0b4d38cad4d1a77fe.
- I asked the author to announce a frozen hash. None had arrived when this was written, so the verdicts below apply to
  this hash.

**Code read:**
- read and imported, but not modified: the author's l3tc.py, l3tc_run.py and model3.py (now in `compute/b3_lemma1/`);
- written by me without looking at l3tc.py:
  - myprover.py: own order relation, own W computed by scanning the interval, own tie-breaking;
  - typecheck.py, cmp.py, direct.py, memogap.py.

## Verdicts
- **(i) §3, Theorem 3.1 (r ≥ q+2 ⇒ L(p,q,r) ≃ Σ L(p,q,r−1)), by hand: ACCEPT** (one wording point).
- **(ii) §4.1–4.2, the local prover and the run for a ≤ 120: ACCEPT.**
  - The rules are sound as implemented, and a success certifies integral, free, top-degree concentration.
  - This is a genuine computer-assisted proof of Lemma 1 for a ≤ 120.
- **(iii) §4.3, the extension to all a: MAJOR as written.**
  - The argument has the right shape: it is an induction, not mere extrapolation.
  - It has a real gap: the base check covers only the (t,D) pairs reached by the run, and the induction needs more
    than that. I demonstrate this below.
  - The type lemma is only sketched.
- **Both points are repairable, and I have repaired them** (E below): a proof of the type lemma, and a base check
  over all D ⊆ W(t), run with two independent provers.
- With the repair, **Lemma 1 holds for all a as a computer-assisted proof** (finite check 14 ≤ a ≤ 32 plus the
  by-hand type lemma and induction). ANS-154 should adopt the repaired argument before §4.3 is labelled PROVED.

## (i) §3 by hand
I re-derived every step.

**Lemma 3.2.**
- If x3 ≤ r−2, the sorted identity matching gives gain ≥ 2. Then h(x) is defined and lies below t, so x ∉ W.
- x3 ≥ r−1 ≥ q+1 forces x3 into the r-slot, also in comparisons inside W.
- What remains is exactly the b = 2 condition for (x1,x2), including (x1,x2) = (p,q): then x = c, and h is
  undefined.

**Step A.**
- By 3.2 and the upper-set property, the up-set of (s,r−1) consists of the (s',r−1) with s' > s (already removed,
  or c) and the (s',r) with s' ≥ s other than the top. Its minimum is (s,r), so each removal is F2.

**Step B, case by case.** I recomputed W(t) ∩ L(u) in every case.
- p = 0: {c(u)}.
- q = p+1: {c(u)} for both u. The element (p−1,p,·) is not in W, because of the swap.
- q = p:
  - W(t) ∩ L(u1) = {(p−1,p,r−1), u3, (p−1,p−1,r−1)}.
  - These are exactly the W(u1) elements with a first-deficit-0 representation, using W(u1) = Ŵ2(p−1,p) × {r,r−1}.
  - So L(u1) ∖ W(t) = N(u1).
- q ≥ p+2:
  - W(t) ∩ L(u2) gives N(u2), by the same check.
  - K_{<u1} = L(u1) ∖ {c(u1), (p−1,q−1,r−1)}: u3 stays.
  - In A(u1), the up-set of (p−1,q−1,r−1) is {u3}. (p−1,q,·) is not below u1, and the element is in W(u1), so it has
    no flagged elements above it.

**Step C.**
- The removal orders and up-sets are correct in all four cases, and the links are N(u2), A(p−1,p+1,r) and
  A(p−1,p−1,r).
- All referenced triples are valid, have smaller a, and satisfy r' ≥ q'+2.
- The base is t = (0,0,r), where W = {c} and A = N = L ∖ W.
- Wording point: in Step C, case q = p+1, the sentence "(p,p,·) also has the representation with first deficit 1 and
  second 0 (swap), so it is removed" is backwards. (p,p,·) is removed because it HAS a first-deficit-0 representation
  (p−0, (p+1)−1). The conclusion is unaffected.

**Corollary 3.3** follows, since suspension preserves free top-degree concentration.

## (ii) The prover: soundness as implemented (l3tc.py read line by line)
**W(t) (l3tc l.16–25).** Only x = sort(t−d) with d ∈ {0,1}^3 are considered.
- This is complete: a sorted deficit ≥ 2 gives an identity gain ≥ 2 with h(x) defined, so x ∉ W.
- My myprover.Wset scans the whole interval for a ≤ 20 and raises an error on any other element. None occurred.

**Beat rule (l.35–41).**
- Up-sets of w ∈ Q in P lie in Q, because W is an upper set of L. So the check inside Q is the correct F2 check.
- The removed set B is carried into D for P'.

**Empty rule (l.42).** Q = ∅ means P = L ∖ W, which is contractible by the flag lemma. This needs r ≥ 2, which l.31
ensures.

**Cone rule (l.45–59).**
- c is taken from Q. It is maximal in Q, hence maximal in P, and flagless, so L(c) is in the family.
- P' = L ∖ (D ∪ B ∪ {c}) is correct.
- The link is L(c) ∖ (rem ∩ L(c)), and Dc = rem ∩ L(c) ⊆ W(t) ∩ L(c) ⊆ W(c). This holds because h(w) ∈ L(c) would
  give h(w) ∈ L(t). My prover asserts this inclusion at every call; it never failed.

**Integrality.** Write m = a−2 = dim P. The link has dimension rk c − 2.
- Case rk c = a−1: if P' and the link are concentrated in degrees m and m−1, the pair sequence over Z reads
  0 → H̃_m(P') → H̃_m(P) → H̃_{m−1}(link) → H̃_{m−1}(P') = 0.
  All other groups vanish. H̃_m(P) is free, as the top homology.
- Case "link acyclic": H̃(P) ≅ H̃(P').
- A connecting map with nonzero cokernel can never occur, so no torsion can appear.
- A success ("TC") therefore certifies concentration and freeness over Z, by induction on (a, |W∖D|).

**Special branch (l.50–55)** for c with max(c) < 2: L(c) = ∅, which is S^{−1}. It is sound, and it only matters for
a = 2. In my code, L(0,0,1) is treated as the empty complex with H̃_{−1} = Z, rank 1. Without this, the base L(0,0,2)
= S^0 is not reached.

**Independent re-implementation (myprover.py), compared with other sources:**

| check | scope | differences |
|---|---|---|
| ranks vs l3tc | all 2240 valid triples, a ≤ 40 | 0 |
| p = 0 vs Theorem A (F_q or F_{q−2}) | 437 triples | 0 |
| vs the ANS-151 data files lemmas_*.csv (H_top; H_top−1 = 0, torsion "none") | 55 B3 rows, a ≤ 10 | 0 |
| vs my own direct homology of L(z) computed in V (lab3 framework + res.cpp), at p = 2, 3, 1000003 | 31 triples, a ≤ 8 | 0 |

In the direct V computation, the 18 z with two parts equal to 1 are acyclic, as Step 5 of ANS-150 says.

**What "computer-assisted proof for a ≤ 120" is worth.**
- It is a complete certificate of Lemma 1 for every triple with a ≤ 120, relative to two things:
  - the correctness of l3tc.py together with the model of §1 (proved by hand; machine-checked against S for a ≤ 7);
  - the trivially checkable rules.
- No homology is computed anywhere, so there is no numerical-precision issue.
- My independent prover reproduces it for a ≤ 40.

## (iii) §4.3: the extension to all a

**Type lemma: true and provable, but ANS-154 only sketches it.** Precise statement and proof:

> Let t, t' be valid with κ4(t) = κ4(t'), where κ4 caps p, q−p and r−q at 4. For d, e ∈ {0,1}^3 put
> x_d = sort(t−d) and x'_d = sort(t'−d). Then validity, the equalities x_d = x_e, every comparison
> (x_d,f) ≤ (x_e,g) (with e = 0 allowed), W-membership, the tie-break order, rk = a−|d|, the minimal relative
> deficit of x_d below x_e, and κ3(x_d) all agree between t and t'.

*Proof.*
1. Comparisons. (x,f) ≤ (y,g) iff some permutation π has t_i − t_{π(i)} ≤ d_i − e_{π(i)} ∈ {−1,0,1}. When f = 1 and
   g = 0 there is also the gain condition t_{π(i)} − t_i ≥ 2 + e_{π(i)} − d_i ∈ {1,2,3} for some i. The differences
   t_i − t_j lie in {0, ±g1, ±g2, ±(g1+g2)}. So these conditions depend only on min(g,3).
2. Validity. Validity and "an entry equals 1" test t_i ∈ {d_i, 1+d_i}, so they depend on min(p,3) and the capped
   gaps.
3. Equality and sorting. Equality of multisets and the sorting are comparisons of the same kind.
4. Children. κ3(x_d) involves p−δ and g ± 1 (δ, the deficit of the coordinate that becomes the smallest, is 0 or 1).
   Capping these at 3 needs caps 4 on t. ∎

The prover's run on (t,D) is a deterministic function of these data, of the statuses of (t,D') with D' ⊋ D, and of
the statuses of the children (x_d, D_c). I checked this signature numerically (typecheck.py (2)): for 14 ≤ a ≤ 32 it is
constant on each of the 70 κ4 classes, with 0 differences.

**Gap 1 (real): the base covers only reached pairs.**
- l3tc_run.py checks type-consistency only on the memo, i.e. on the (t,D) reached from (t,∅) with a ≤ 120.
- The induction step at size a uses statuses of children (c, D_c) of size a−1, a−2 and a−3, and those of a
  representative t0. For a = 121, 122 and 123 these children have size ≤ 120 but need not have been reached.
- Test (memogap.py, with l3tc itself, N = 40): the run up to 40 reaches 11391 pairs of size ≤ 40. The runs for sizes
  41–43 need **266 further pairs of size ≤ 40** that the run up to 40 never reached, e.g. ((0,20,20), {(0,19,19)}) and
  ((1,3,36), {(0,2,36), (0,3,36), (1,2,36)}).
- So "status depends only on (κ, pattern)" was never verified for pairs that the induction actually uses. As written,
  the step is unsupported, even though it turns out to be true.

**Gap 2 (minor): the choice of t0.**
- The text allows 14 ≤ a0. But t0's children (size a0−1 to a0−3) must lie in the range where the hypothesis is
  asserted, so a0 ≥ 17 is needed.
- Such a t0 always exists:
  - for a > 18, some capped coordinate is ≥ 4;
  - raising p, g1 or g2 changes a by 3, 2 or 1;
  - every κ4 class has a member of size in [17,32].

**Repair (done).** typecheck.py (1) and theirs_allD.py ran the base check over **all D ⊆ W(t)**, not only reached
pairs, for 14 ≤ a ≤ 32:
- with my prover: 76146 pairs, 1794 classes (κ3(t), pattern), 0 inconsistencies, 0 failures at D = ∅;
- with the author's l3tc, keyed as in l3tc_run.py: 76146 pairs, 1794 classes, 0 inconsistencies.

The induction then reads:
- **P(a):** status(t,D) = Φ(κ3(t), pattern(D)) for all valid t of size a and all D ⊆ W(t).
- **Base:** for 14 ≤ a ≤ 32 this is the finite check above.
- **Step, a > 32.**
  1. Choose t0 with κ4(t0) = κ4(t) and 17 ≤ a0 ≤ 32.
  2. By the type lemma, the runs on (t,D) and (t0,D0) are isomorphic step by step:
     - the same-t recursion is handled by an inner induction on |W∖D|;
     - the children correspond with equal κ3 and patterns, and have sizes ≥ 14;
     - so by P they have equal statuses.
  3. Hence status(t,D) = status(t0,D0) = Φ(κ3(t), pattern(D)).
- **Conclusion:** Φ(κ, ∅) is never "fail", so TC(t,∅) holds for all t. For a ≤ 32 this is also the direct run.

Hence Lemma 1 (Theorem 4.1) holds for every a: **PROVED, computer-assisted**. The finite input is the 14 ≤ a ≤ 32
all-D check (two independent provers agree) plus the a ≤ 40 direct runs; the rest is by hand.

**Answers to the questions put to the referee.**
1. *Are the rules sound, and is the result integral?* Yes. A success certifies free top-degree concentration over Z;
   torsion cannot hide (see "Integrality" above).
2. *Is the family closed, with a well-founded measure?* Yes.
   - D ⊆ W(t), and Dc ⊆ W(t) ∩ L(c) ⊆ W(c).
   - The measure is (a, |W∖D|), ordered lexicographically: the children have smaller a, and P' has the same a with
     smaller |W∖D|.
3. *Is the type dependence proved?* In ANS-154 it is only observed and sketched. The type lemma above proves it, with
   cap 3 for the local data and cap 4 for the children.
4. *Does the hypothesis only involve covered sizes?* Not as written: Gap 1 (only reached pairs are checked) and Gap 2
   (a0 ≥ 17). Both are fixed above.
5. *Constancy on 14 ≤ a ≤ 120: argument or extrapolation?* An argument, once the type lemma is proved and the base
   covers all D. The lemma needed is exactly the type lemma above, and the base needed is only 14 ≤ a ≤ 32.
   - The 176-class memo statistic for a ≤ 120 is neither necessary nor sufficient.

Files (the programs myprover.py, typecheck.py and theirs_allD.py are in `compute/b3_lemma1/referee/`; the others are not part of this repository):
- myprover.py, myprover_40.txt;
- cmp.py, direct.py, direct_out.txt;
- typecheck.py, type_out.txt;
- theirs_allD.py, theirs_out.txt;
- memogap.py.


## Part 2. ANS-151 (strip data): internal consistency and labelling

Added 2026-12-12 12:42 JST (from `date`). Refereed version: ANS-151 (an earlier version)
- 13031 bytes, 224 lines, mtime 2026-12-12 12:28:16 JST;
- sha256 39c4f263ece50d93d6e83c28607480411731cc94f7d97792a9fbf722432a9e69.

**Verdict: MINOR.** The data are internally consistent and agree with my independent computations. Labels and two
small errors should be fixed before publication.

**The 47 vs 45 discrepancy: resolved; both numbers are right but count different things.**
- ints/int_9_2.log says "non-top-concentrated 47". That counts every interval that is not top-concentrated over some
  field.
- 45 of them are not top-concentrated mod 1000003, i.e. "not top over Q" in the table.
- The other 2 are top-concentrated except for 2-torsion (topconc = 0, torsionfree = 0 in
  ints/flagged_intervals.csv; one is the product-type (8,2)-example × point).
- I recounted from int_9_2.csv: 9121 rows, 9094 ok, 27 skipped, 45 + 2. These match the table.
- Suggest one sentence in §3: "47 = 45 not top over Q + 2 with 2-torsion only".

**Checks that pass.**
- §1 and the summary: |ν(a,2)| and |ν(a,3)| agree with the strip series and with ANS-150 and ANS-152.
- The (9,3) and (10,3) critical counts agree with §4 (58 and 144).
- §2:
  - 123 intervals = Σ_{a=3}^{10} [(a+1) + #(partitions of a into ≤ 3 parts)] = 60 + 63.
  - Exactly one contractible z per a.
  - The Σβ table agrees with ANS-150 (a ≤ 9) and with my lab3 run (a ≤ 7, computed in V).
  - The per-y list for a = 10 sums to 107.
  - Every β(L(z)) in the a = 10 list equals my independent prover's value.
- §3: all rows recounted from ints/int_*.csv (ok / skipped / flagged) and flagged_intervals.csv. They agree.
- §5: |ν(a,2)| = |ν(a−2,2)| + |ν(a−4,2)| + 1 holds for a = 6..15.

**Points to fix.**
1. §2, line 92: the list is headed "z without (0,1)", but its first entry (9,1)(1,1)(0,1) contains (0,1).
   - The arithmetic is still right: the list sums to 33, plus the other z containing (0,1) = 14, gives 47.
   - Fix: move this entry, or retitle the list "z without (0,1), plus (9,1)(1,1)(0,1)".
2. Labelling of proofs.
   - §0 says the matchings "prove" V̄ ≃ ⋁S^d. That is correct as a computer-assisted proof (exact integer Smith form
     and acyclic matchings), but ANS-150 §Summary and §B.3 call ANS-151 "NUMERICAL".
   - The two documents must use one label. I recommend "computer-assisted (exact; not independently re-run)": a
     perfect acyclic matching, or a unimodular Morse boundary, is a certificate.
   - Unrefereed: emorse.cpp itself.
3. "Free" claims that rest only on mod-p data.
   - §0, lines 19–20 ("free and top-only" for L(i,j)) and §5, line 208 cite §3, which is mod 2, 3 and 1000003 homology
     only.
   - That shows equal ranks and no 2- or 3-torsion. It does not show freeness over Z. Label it NUMERICAL, or cite the
     proof (ANS-150 Theorem A), which now gives freeness.
4. §3, "not top over Q".
   - These are mod-1000003 computations. Strictly, non-top homology mod 1000003 together with non-top homology mod 2
     and mod 3 shows non-top rational homology only up to torsion at those primes.
   - Say "over F_1000003 (and F_2, F_3)", or keep "over Q" marked NUMERICAL.
   - The consequence "V_{9,2} is not CM over Q" inherits this label. The F_2 statements for (8,2) and (8,3), and hence
     non-shellability, are fine as computed.
5. Summary, line 23: "NOT top-concentrated from (8,2) on" is true over F_2 (torsion). Over Q the first failures are at
   (9,2), per the §3 table. Say which.
6. Cosmetic.
   - §2, line 63 writes "(6,1)(4,2)" where the other entries are written "(a−l,2)(l,1)".
   - In §4, the spheres column is empty for the lex-shelled rows (2,2)…(3,3).

## Part 3. Final verdicts on the FROZEN ANS-154

**Frozen version:** ANS-154 (the version published here, up to its neutralized line 5)
- 15907 bytes, 233 lines, mtime 2026-12-12 12:44:20 JST.
- sha256 479179fa616535747a6a4106ed851e980d9e8347553361104c3adef1751c5433. This matches the author's announcement.
- §1–§4.2 are unchanged from the version refereed above, apart from the Step C wording, which is now correct.

**§4.3 (rewritten), checked line by line against Part 1 (iii).**
- Type lemma: statement and proof agree with mine. Caps 3 for the local data; caps 4 for κ3 of children.
- "Run determined by local data": I agree. This holds for l3tc.py as I read it.
  - The class returned in the coatom case is "+" iff P' or the link is "+".
  - The tiny-t branches are never reached at the top level for a ≥ 14.
- Induction:
  - P(a) is stated for all D.
  - Base 14 ≤ a ≤ 32 over all D, run by two independent programs; the author's re-run (l3allD.py) gives the same
    counts as mine.
  - Step a ≥ 33 with a0 ∈ [17,32]: the children of t0 have size ≥ 14, and the children of t have size ≥ 30.
  - Inner induction on |W ∖ D|.
- Conclusion: Φ(κ, ∅) ≠ fail.
- The 176-class statistic is withdrawn.

**Final verdicts (for sha256 479179fa…5433).**
- (i) §3 (Theorem 3.1): **ACCEPT.**
- (ii) §4.1–4.2 (prover; a ≤ 120): **ACCEPT.** This is a genuine computer-assisted proof.
- (iii) §4.3 (all a): **ACCEPT.** Lemma 1 of ANS-150 (Theorem 4.1) is PROVED for all a, computer-assisted.
  - The finite input is the all-D check for 14 ≤ a ≤ 32.
  - The rules, the type lemma and the induction are by hand.
- §5 (Lemma 2, partial): **not refereed.**
  - l2tc.py and model2y.py were not read.
  - "PROVED for the certified instances" depends on them and on their base cases "decided by direct integral
    homology", which I have not checked.
  - The stated obstruction (H̃_5 = Z below the top for L(2,3,3) ∖ {(2,2,3),(1,3,3)}) was not re-computed.
  - Until refereed, label §5 "computer-assisted, unrefereed".
- §6 (status): consistent with the above. Lemmas 2 and 3 are open in general.

## Part 4. Delta check, and freeze of this report

The frozen ANS-154 is the same version as in Part 3: sha256 479179fa616535747a6a4106ed851e980d9e8347553361104c3adef1751c5433.

**Is the rewritten §4.3 a faithful and complete statement of the repaired induction?** Yes.
- Type lemma: it covers every ingredient the prover reads (lines 148–167 and 169–175): validity, equalities, all
  comparisons including the top, W-membership, rank, tie order, the relative patterns of children, and κ3 of children.
  Caps 3 and 4 are used.
- Inner induction on |W ∖ D|: line 188.
- Base 14 ≤ a ≤ 32 over all D: lines 179–183, by two programs.
- Small a: a < 14 is covered by the direct run of §4.2 (line 196, "for a ≤ 120 … direct run").
- a0 ∈ [17,32]: lines 186 and 192. The children of t0 have size ≥ 14.

**Is Step C fixed?** Yes. Line 90 now says that (p,p,·) is removed because of its first-deficit-0 representation.

**Are §5–§6 labelled honestly?**
- §5 says that Lemma 2 is "NOT PROVED in general", and §6 says "partial".
- The certified instances in §5 are called "PROVED … (computer, sound rules)". I have not refereed l2tc.py or
  model2y.py, so that label rests on the author alone (see Part 3).

**Is the status label of Lemma 1 honest?** Yes: "computer-assisted proof; the repaired induction cross-checked by
author and referee" is accurate.

**What a reader must trust.**
1. The model of §1 for L(p,q,r): the order on (sorted triple, flag) and the independence of a. It is proved by hand,
   and model3.py checks it against S_{a,3} for a ≤ 7.
2. l3tc.py implements the four sound rules exactly as stated:
   - W from the deficits d ∈ {0,1}^3 (proved complete);
   - beat deletions checked inside Q;
   - cones only at maximal flagless c ∈ Q, with D_c = removed ∩ L(c) ⊆ W(c);
   - the two rank rules.
   The referee read it line by line. An independent re-implementation (referee/myprover.py) gives identical ranks for
   all 2240 triples with a ≤ 40.
3. The finite base computation: over all D ⊆ W(t) for 14 ≤ a ≤ 32, the class of status(t,D) depends only on
   (κ3(t), pattern), and it is never "fail" at D = ∅. Three runs agree: the referee's own prover
   (referee/typecheck.py), l3tc driven by the referee (referee/theirs_allD.py), and the author's l3allD.py. In each,
   76146 pairs, 1794 classes, 0 inconsistencies.
4. The direct run for a < 14, and the Python interpreter.

No floating-point or homology computation is involved: every step is a combinatorial check on posets with at most
seven W-elements. The type lemma and the induction are proved by hand. The type lemma is a statement about l3tc's
deterministic choices; the referee's prover has its own, equally type-determined choices, so the same argument applies
to it independently.

**Verdict line.** Lemma 1 of ANS-150 §B.1 (Theorem 4.1 of ANS-154: for every z = {(p,1),(q,1),(r,1)}, H̃(L(z)) is free
and concentrated in degree a−2): **PROVED for all a, computer-assisted. ACCEPT.** This applies to ANS-154
sha256 479179fa…5433.

**ANS-151 fixes (sha256 ae2fc78fe835700b102fc7e703451282eaded5454093897a226a1be3eafd547c; 244 lines).**
All six points of Part 2 are fixed:
- the a = 10 z-list: 32 + 15 = 47;
- one label paragraph;
- F_p wording;
- (4,2)(6,1);
- the shelling gap;
- the summary separates F_2 from F_p and states 47 = 45 + 2.
The added integral check is consistent: 8 − 5 = 3 and 117 − 5 = 112 equal the F_p ranks, so non-CM over Q and Z is
computer-assisted. **ANS-151: ACCEPT.**

ANS-156 is frozen with this paragraph; any later remark goes to a new file.

---

*Editorial note (added on publication; not part of the report; lines 1, 3, 4, 6, 9, 13, 106, 162, 179, 194, 200, 201, 204, 261, 263, 273, 294, 325 and 329 were neutralized: working folders, process names, resource settings, and two leftover shell lines (200–201) that were blanked).* Source version sha256 f13b6e1494754d7a76326c123afdf2dbc71af647a3df2ba79e5e3d9c6e9b0c71 (353 lines), the frozen version; lines 341–353 were added when it was frozen and are reproduced unchanged. This report is by Claude, a separate instance from the author of ANS-154, and is **not refereed** itself; it is not a peer review. Its Part 1 (iii) found the first version of ANS-154 §4.3 MAJOR and gave the repair (type lemma and all-D base check); the frozen ANS-154 adopts it, and Parts 3–4 ACCEPT §§3–4 for that version. Its Part 2 referees an earlier version of the data report ANS-151 (MINOR, six points). Its last paragraph (lines 341–353) confirms that all six points are fixed in the version with sha256 ae2fc78fe835700b102fc7e703451282eaded5454093897a226a1be3eafd547c, which is the one published as `reviews/ANS-151-claude-strip-data.md`, checks the added integral (9,2) computation, and gives **ANS-151: ACCEPT**. The programs myprover.py, typecheck.py and theirs_allD.py are in `compute/b3_lemma1/referee/`; cmp.py, direct.py and memogap.py and the output files are not part of this repository.
