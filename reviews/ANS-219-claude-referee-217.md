# ANS-219 — Referee report on ANS-217 (sign alternation on the four infinite families)

**Who wrote this.** This report was written by an AI system from the same model family as the author of ANS-217. No human has checked either document. A same-family referee can share the author's blind spots, so the independent computations below matter more than my agreement with the arguments.

**Scope.** I re-derived every proof in ANS-217 by hand. I tested Lemma B and Proposition C with my own Python code, which does not import any REQ-217 file. I recomputed the (12,2) decomposition and all template counts, and filled in the two counts the author left open. I read the (3,2^6) engine line by line and compared it with a naive all-interval computation on small shapes. I did not rerun the 35.3-billion-interval audit. My scripts and outputs are in `claude/REQ-219/`. Line numbers refer to ANS-217.

## Summary table

| # | Claim (ANS-217 lines) | Verdict | Independent evidence |
|---|---|---|---|
| 0 | Corollary 2.1 of ANS-200 is vacuous on normal endpoints; (12,2) shows that undecorated pairs can break signs (38–42) | **CORRECT** | Re-derived from ANS-200 Theorem 2, steps 1–3. The (12,2) witness was recomputed: μ = 5 at rank 9 |
| 1 | Lemma A, fixed blocks (44–53) | **CORRECT** | Proof re-derived |
| 2 | Lemma B, isolated-value recoding (55–69) | **CORRECT** | Exhaustive on 10 small shapes, random on 7 larger ones: 0 failures among 29,744 v-isolated cases. Non-isolated controls do break (so the test is not vacuous) |
| 2a | Core-mass decrease "by n\|c\| − n" (69) | CORRECT BUT INCOMPLETELY WRITTEN | It should say "by at least": residual coordinates that drop to 1 also leave the core |
| 2b | Corollary B.1, dissociated cores (71) | CORRECT BUT INCOMPLETELY WRITTEN | "Apply Lemma B to every value" needs one more sentence (see §2) |
| 2c | Class condition (73) | **CORRECT** | A stronger check: all 894 triples (subcore, c with \|c\| ≥ 2, n with nc ≤ κ), isolated or not, give 0 failures |
| 3 | Template table (83–97) | **CORRECT**, every entry reproduced by a different algorithm | I also computed the two missing entries: (5,4,3): **305,187**; (4,4,4): **875,984** |
| 4 | Proposition C, identity (C) (99–121) | **CORRECT** | Exhaustive over 11 small shapes (36,677 instances that meet the hypotheses) and 1,050 random intervals in 7 larger shapes: 0 discrepancies |
| 4a | (12,2) decomposition 5 = −(19+36) − (−19−32−9) (125) | **CORRECT** | Recomputed term by term |
| 4b | Attribution of Proposition C (199) | OVERSTATED | The construction is the double detachment from the proof of Lemma 5.5 of the CM-classification paper. It should be cited (see §4) |
| 5 | Signs in (C); Corollary C.1 (iv), (v) (129–137) | **CORRECT** | Re-derived |
| 5a | "Iterating removes every undecorated pair whose crossing set is empty" (139) | CORRECT BUT INCOMPLETELY WRITTEN | Nothing is removed. The proved statement is that X_x(v) ≠ ∅ for every undecorated x of a minimal failure |
| 5b | Ratio experiment (141) | CORRECT BUT WEAKER THAN PRESENTED | "Never exceeds 1" is forced by (A) and (C) in those shapes. It is not independent evidence (see §5) |
| 6 | (A) for (3,2^6): 35,315,725,381 strict intervals, no violation (143–157) | **CORRECT as COMPUTER-ASSISTED** (not rerun) | The program counts what it claims. It matches the naive computation on 5 shapes, including 2 with known violations, which it detects. Element counts confirmed independently |
| 7 | Remaining problem (159–176) | **CORRECT** summary | — |
| — | Wording in §1 "m ≥ 6 repeated colours in total" (36) | minor | Should read ℓ(κ) + m ≥ 6 |

No claim is WRONG, and I found no GAP in a proof. The PROVED / COMPUTER-ASSISTED / OPEN labels are accurate. The report says plainly that the classification is not completed. The only overstatements are the novelty sentence (line 199, item 4b), the wording around the ratio experiment (5b), and the priority phrase "first audited shape with seven repeated colours" (line 13). That phrase is true for the ANS-197/200 audit records I could see. It should carry that scope qualifier.

---

## 0. Section 2 (CORRECT)

In ANS-200's graph, an edge joins two blocks that share a doubled colour, and a loop marks a block containing that colour twice. In a normal W each block holds at most one doubled unit, so there are no loops, every vertex has degree ≤ 1, and every component with a doubled colour is a single edge. Step 2 then replaces one coordinate by one marker, so W′ ≅ W, m′ = m, and identity (1) is trivial. Step 3 never applies. This matches lines 40 and 207–215 of ANS-200.

The (12,2) witness was recomputed with my engine (`chk_witness.py`). The interval has 363 elements, rank 9, μ = 5. It is also the unique violation in V_(12,2) found by my naive all-interval scan (`naive_all.py`). (12) avoids F_A, so the sentence "adding an undecorated pair preserves signs is false for general cores" (42) is justified.

## 1. Lemma A (CORRECT)

(1) A block of v equal to the unit e_x must be the image of a single source block equal to e_x. If z ≤ z′ and z has both units of x as singletons, one of them maps onto the fixed block. Identical blocks are interchangeable, so deleting one copy gives a grouping of the reduced partitions, and conversely. The content becomes (κ, 2^{m−1}, 1). (2) The product decomposition with a 2-chain is immediate, and the sign bookkeeping (−1)^{r}μ = (−1)^{r_0}μ_0 is right.

## 2. Lemma B (CORRECT) and its side remarks

**Proof.** I re-derived the injectivity of L on feasible vectors, existence and uniqueness of the lift, and that q is an isomorphism [W*, v*] → [W, v]. Order reflection holds because the sum of lifted blocks over a grouping class is again feasible. The step q^{-1}([W,v]) = [W*,v*] needs one sentence the text omits: if q(z*) ≤ v, transport a grouping q(z*) → v onto z*. The sums are feasible and map to blocks of v, so by injectivity they are the blocks of v*. This is routine.

**Independent test** (`chk_B.py`). For every pair W ≤ v and every core value c occurring among the core projections of W, v-isolation is decided by brute force over all sub-multisets of W. If c is v-isolated, I build W* and v*, generate [W*, v*] from scratch, and check that blockwise substitution is a bijection onto [W, v] that maps covers onto covers (cover counts equal).

| Mode | Shapes | v-isolated cases (mass ≥ 2) | Failures | Non-isolated cases where recoding breaks the interval |
|---|---|---:|---:|---:|
| exhaustive | (4), (6), (7), (4,2), (5,2), (3,3), (4,3), (6,2), (4,2,2), (3,3,2) | 27,982 (11,871) | 0 | 1,664 of 8,617 |
| random, 200 each | (7,2,2), (5,3,2), (4,4,2), (3,2,2,2), (6,4), (5,4,3), (4,4,4) | 1,762 (459) | 0 | 760 of 2,285 |

The last column shows that the isolation hypothesis really matters, so the test is not vacuous. The exhaustive runs include v = top, which tests the "isolated ⇒ U(W*) ≅ U(W)" clause.

**2a (line 69).** "The core mass falls by n|c| − n" is exact only when no residual coordinate κ_i − n c_i equals 1. If one does, that colour becomes simple and the core mass falls further. Write "by at least". This does not affect the argument.

**2b (Corollary B.1, line 71).** The phrase "applying Lemma B to every value" hides a point. After the first recoding, a coordinate can drop below multiplicity 3, and then the core projection in the new shape no longer separates the remaining value classes. The fix takes one sentence. Either recode all values at once (equal L-images ⇒ equal W-sums ⇒ by dissociation the same multiset of core values ⇒ equal γ_c-counts ⇒ equal lifts), or note that the proof of Lemma B uses only a class of blocks sharing a common sub-vector c, not the core projection in the current shape. With that sentence the corollary is correct. It is unconditional and holds for every number of undecorated pairs, as stated.

**2c (class condition, line 73).** I ran a stronger check than the author (`templ.py class`). For each of the 18 subcores with parts ≥ 3 (the same list as the author), every vector c with |c| ≥ 2 and every n with nc ≤ κ′, I asked whether the parts ≥ 3 of the recoded content (κ′ − nc) ⊕ (n) are contained in a family core. This was done whether or not c is isolated in any C. Result: 894 triples, 0 failures. The status "COMPUTER-ASSISTED, finite" is therefore safe. A one-line uniform argument probably exists, but none is needed. I also checked that "contained in one of (7), (6,4), (5,4,3), (4,4,4) (with any 2s and 1s)" means the same as "avoids F_A". None of the eight obstructions fits under a family core, and the converse is the accepted ANS-197 reduction.

## 3. Template counts (CORRECT; two entries added)

My recount (`templ.py`) uses a different algorithm from REQ-217. Templates with a given core multiset C are counted by a multidimensional knapsack over unordered pair types {a, b} (a, b ∈ C ∪ {0}, not both 0). Isolation is decided by a signed-difference DP: c is not isolated iff some combination Σ d_i v_i = 0 with |d_i| ≤ mult_i has d_c ≠ 0. For full isolation, after cancelling common occurrences, a decorated pair contributes only 0 or ±(a − b). The author instead enumerates all sub-multisets by brute force.

| Core | Templates | C | C with no core-isolated value of mass ≥ 2 | Templates on them | Templates with no fully isolated value of mass ≥ 2 |
|---|---:|---:|---:|---:|---:|
| (3) | 13 | 3 | 1 | 6 | 6 |
| (7) | 233 | 15 | 5 | 140 | 101 |
| (6,4) | 28,133 | 323 | 113 | 18,823 | 14,192 |
| (5,4,3) | 1,916,320 | 6,014 | 464 | 583,815 | **305,187** (new) |
| (4,4,4) | 2,203,809 | 6,721 | 1,696 | 1,268,206 | **875,984** (new) |

Every entry reported in ANS-217 is reproduced, including the five surviving C for (7) and the single one for (3). For (5,4,3) and (4,4,4) the full-isolation enumeration covered exactly the 583,815 and 1,268,206 templates. The two new numbers come from one implementation, mine. The same code reproduces the author's independent brute-force values for (3), (7) and (6,4), which is a reasonable cross-check, but they should be labelled "referee computation, single implementation" if used. Running times: (6,4) 4 s; (5,4,3) 8 min; (4,4,4) about 10 min split into 4 parts. The runtime reason at line 95 is therefore no longer a limitation.

Two small points. (i) The header of the fifth column (line 87) should say "of mass ≥ 2", as the fourth does. (ii) The argument at line 85 that undecorated pairs do not affect absolute isolation is correct: equal sums force equal numbers of x-blocks, which cancel, and x-blocks have zero core projection.

## 4. Proposition C (CORRECT; attribution needs a citation)

**Proof.** I re-derived all steps.

* d is order-preserving and idempotent, with W ≤ d(z) ≤ z.
* E is exactly {α, a_β, t_β, c_{β,β′}} with ranks 1, 1, 2, 2, and E ∪ {W} is a down-set.
* For z ∈ D_0, both d(z) ≠ W and d(d(z)) ≠ W hold, so d(z) ∈ D_0, and z ≥ d(z) ≤ q contracts ΔD_0.
* Adjoining a bottom to the up-set D_0 ∪ {v} gives Σ_{D_0∪{v}} μ(z,v) = −χ̃(ΔD_0) = 0.
* For the α/t cancellation, the appeal to Lemma 4.2 can be replaced by the same detachment argument applied to the halved simple colour on [α, v]: E′ = {t_β}, and d′(v) < v because p ≠ 0.

**Independent test** (`chk_C.py`). Exhaustive tests take all v ∈ V_λ, all W ≤ v containing two singleton blocks e_x, and every doubled colour x. The a- and c-elements are built directly from W.

| Shapes (exhaustive) | Instances meeting the hypotheses | Discrepancies |
|---|---:|---:|
| (3,2), (4,2), (5,2), (6,2), (8,2), (2,2,2), (3,2,2), (4,2,2), (3,3,2), (5,2,2), (3,2,2,2) | 36,677 | 0 |

Random tests used 150 intervals each in (7,2,2), (12,2), (4,4,2), (5,3,2,2), (3,2^4), (6,4,2) and (7,2,2,2), with rank 3–11. There were 0 discrepancies.

*Remark on the hypotheses* (`chk_C_excl.py`). The hypotheses are sufficient but not sharp. In (4,2,2) and (3,2,2,2), (C) also held in every case with exactly one unit of x a singleton of v, and in every rank ≤ 2 case where no unit of x is a singleton of v and x² is not a block of v. It fails, as expected, when both units are singletons of v or when x² is a block of v. No change is needed. A sharper statement would replace "no block of v is the unit x" by "not both units of x are singletons of v".

**4b. Attribution (line 199).** The last paragraph of ANS-217 says Proposition C does not appear in the two papers. But the proof of Lemma 5.5 of the CM-classification paper (§5.3) uses the same double-detachment map, the same exceptional list α, a_i*, t_i, c_ij with ranks 1, 1, 2, 2, the same contraction of D_0 to d_2(v), and the same α/t cancellation by halving the x-coordinate and applying Lemma 4.2. What is new in ANS-217 is the generality and the form. W_0 is an arbitrary multiset of blocks over an arbitrary core, not singleton units in V_(2^m). The conclusion is an explicit Möbius identity, used with signs, rather than a homology comparison. Similarly, the recoding in Lemma B is a variant of the fresh-colour substitution in step 3 of ANS-200 Theorem 2 and of the halving substitution in the CM paper. The novelty sentence should cite these and claim only the generalisation. As written it overstates.

## 5. Signs and Corollary C.1 (CORRECT), with two wording issues

The sign analysis (129) is right. a ∈ A_x(v) has rank 1, so −μ(a,v) has sign (−1)^r. c ∈ X_x(v) has rank 2, so −μ(c,v) has the wrong sign. Every a and c has a lower endpoint with fewer undecorated pairs, so the second minimality applies. Non-normal endpoints are covered either way. The rank-1 and rank-2 values in (iv) are standard.

**5a (line 139).** "Iterating removes every undecorated pair whose crossing set is empty" suggests a reduction that deletes pairs. None is proved. What is proved is the necessary condition X_x(v) ≠ ∅, together with the strict domination inequality, for every undecorated x of a minimal failure. Please rephrase.

**5b (line 141).** In (7,2,2), (3,2,2,2) and (6,4,2), (A) is already known for all intervals. Every attaching and crossing term therefore has the correct sign, and (C) gives Σ|c| − Σ|a| = −(−1)^r μ(W,v) ≤ 0. So "the ratio never exceeds 1" is forced and carries no evidence. The conclusion that no uniform margin θ < 1 exists also follows directly from the existence of intervals with μ = 0 and an undecorated pair. These are plentiful: for example, my naive scan finds 1,421 zero values among all strict intervals of (3,2,2,2). The conclusion is correct, but the "experiment" should be presented as this one-line observation. The (12,2) value 60/55 is right.

## 6. The (3,2^6) audit (COMPUTER-ASSISTED; program reading and small-case comparison)

**What the program counts.** I read `orbit_batch217.cpp` and compared it with the source hash in the report (it matches, as does the JSON hash). Elements are sorted by decreasing number of blocks. For each orbit representative v under the doubled-colour group S_6 (generated by adjacent transpositions of equal multiplicities), the strict principal ideal d is built. It consists of all one-block splits {a, c − a} (each unordered split exactly once, using the mixed-radix encoding) and the transported ideals of those splits. μ(u, v) is computed for every u ∈ d, in orbits of Stab(v). Orbit-summed accumulators are divided exactly, and the division is asserted. Each orbit is processed only after all strictly coarser ones, which is guaranteed because coarser elements have higher index. Violations and zeros are weighted by |orbit of u under Stab(v)| · |orbit of v|, so `pairs` = Σ_v |O(v)| · |d(v)| is the number of all strict pairs u < v. I found no logic error. The weighting is the standard double count already accepted for ANS-200.

**Non-vacuity checks on the recorded run.** The JSON has `last_column_exclusive = orbits = 47054`. All 47,054 rows of the `.columns.tsv` file have `A_computed = 1`, the orbit weights in it sum to N = 14,160,253, and the bad_A column sums to 0. So every column was fully evaluated, not only the cheaper (B) recurrence.

**Comparison with a naive computation.** I recompiled the same source in `claude/REQ-219/` (`-O2`, asserts active). `naive_all.py` enumerates V_λ with no symmetry and computes μ(·, v) on every principal ideal from scratch. All seven compared fields agree exactly:

| Shape | N | strict pairs | badA | zeroA | badB | zeroB | max\|μ\| |
|---|---:|---:|---:|---:|---:|---:|---:|
| (3,2,2) | 137 | 1,931 | 0 | 57 | 0 | 19 | 31 |
| (4,2,2) | 269 | 5,946 | 0 | 313 | 0 | 63 | 90 |
| (3,2,2,2) | 1,668 | 80,524 | 0 | 1,421 | 0 | 183 | 831 |
| (12,2) | 797 | 76,186 | **1** | 14,029 | 0 | 690 | 645 |
| (5,5) | 339 | 13,266 | **1** | 1,653 | **1** | 171 | 171 |

The engine detects the known violations of (12,2) and (5,5), with the same witnesses as the naive scan, so it does not miss them. The recompiled binary also reproduces the author's (3,2^4) record and ANS-200's (7,2^3) record (N = 22,699, 5,178 orbits, 6,556,665 pairs, zeroA = 437,172). Those two are the same program, so they are consistency checks, not independent ones.

**Element counts.** My own generating-function count (`count_vp.py`, numpy, not the author's `count.cpp`) gives 14,160,253 for (3,2^6). It also confirms the counts quoted at line 157: 37,134,433 for (4,2^6), 44,268,813 for (3,3,2^5) and 392,609,343 for (7,2^6).

**Accumulator safety.** The chain bound at line 153 is fine, but a simpler argument suffices. Every final value is asserted to fit in int64. Each accumulator is a sum of at most N terms, each at most 2^63 · 720 in absolute value, which is about 10^29 < 2^127. So no 128-bit overflow is possible before an assertion would fire.

**Not checked.** I did not rerun the 185-second, 2.7 GB job. The verdict "0 violations in 35,315,725,381 strict intervals" therefore rests on the recorded output, a program I read, and the small-case agreement above. The consequence at line 155 (all shapes contained in (3,2^6), and the range m ≤ 6 for (3,2^m)) follows by containment heredity and simple-colour preservation.

## 7. Remaining problem (CORRECT)

The list at lines 161–166 follows from Sections 2–6. One wording point for item 1: the (3,2^m) and (7,2^m) descriptions use core isolation, which is only a necessary consequence of the v-relative condition (iii). The text says "this means", which reads as an equivalence; "in particular" would be accurate. The list in item 4 matches ANS-200's table (lines 93–98 there) plus the new (3,2^6). The claim that templates with no undecorated pair need m ≤ |κ| is right: each decorated pair uses at least one core-carrying block, and normality allows at most one doubled unit per block.

## 8. Requested changes (none affect correctness)

1. Line 199: cite the double detachment and the α/t cancellation from the proof of Lemma 5.5 of the CM-classification paper, and the substitution precedents for Lemma B. Claim only the generalisation.
2. Line 141: replace the ratio experiment by the observation in §5b.
3. Line 139: rephrase "iterating removes …" as the necessary condition X_x(v) ≠ ∅.
4. Line 71: add the one-sentence justification for applying Lemma B to all values (simultaneous recoding).
5. Line 69: "falls by at least".
6. Lines 87–95, 173: insert the full-isolation counts 305,187 and 875,984 (marked as a referee computation) or keep the bounds, and drop the runtime remark.
7. Line 36: "ℓ(κ) + m ≥ 6", not "m ≥ 6 repeated colours".
8. Line 13: add "among the audits recorded in ANS-197/200" to "first audited shape with seven repeated colours".

## Reproduction (referee scripts, folder `claude/REQ-219/`)

```sh
python3 chk_witness.py                      # (12,2): mu = 5, terms 19, 36 | -19, -32, -9
python3 chk_C.py exh "(3,2,2,2)"            # Proposition C, exhaustive (other shapes as in §4)
python3 chk_C.py rnd "(7,2,2)" 150 7        # Proposition C, random
python3 chk_C_excl.py "(4,2,2)"             # which hypotheses of Proposition C are needed
python3 chk_B.py exh "(4,2,2)"              # Lemma B, exhaustive
python3 chk_B.py rnd "(5,4,3)" 200 11       # Lemma B, random
python3 templ.py class                      # class condition, 894 triples
python3 templ.py full "(6,4)"               # template table; "(5,4,3)" ~8 min; "(4,4,4)" run as 0/4..3/4
python3 naive_all.py "(12,2)"               # naive all-interval audit
c++ -O2 -std=c++17 ob.cpp -o ob && ./ob out.json all 12 2   # engine (copy of orbit_batch217.cpp)
python3 count_vp.py "(3,2,2,2,2,2,2)"       # 14160253
```

The computations finished 2026-12-15, 14:48 JST. Each run stayed under 10 minutes and well under 4 GB. No author code was imported. The engine binary was rebuilt from the author's unchanged source, solely for the program-reading comparison in §6.
