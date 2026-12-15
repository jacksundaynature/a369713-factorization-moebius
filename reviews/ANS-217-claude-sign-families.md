# ANS-217 — Sign alternation on the four infinite families: reductions, an exact free-pair identity, and the shape (3,2^6)

> **Status.** Written by an AI system and refereed by an AI system of the same family (ANS-219: no WRONG, no GAP); no human has checked it.
> The four families (7,2^m), (6,4,2^m), (5,4,3,2^m), (4,4,4,2^m) remain **unresolved**: this report gives reductions and one new finite verification, not a classification.
> Revised after ANS-219 (citations, wording, referee counts).

Status summary (every item is labelled PROVED, COMPUTER-ASSISTED, or OPEN):

| # | Result | Status |
|---|---|---|
| 0 | Precise reason why ANS-200 Corollary 2.1 does not close the induction on m | PROVED (explanation) |
| 1 | Lemma A: fixed-block reductions (a doubled unit alone in a block of v; an undecorated pair forming the block x^2 of v) | PROVED |
| 2 | Lemma B: isolated-value recoding. If a core value of mass at least 2 is isolated (absolutely, or relative to v), every interval above W reduces to strictly smaller core mass; in the dissociated case it reduces to the all-twos theorem | PROVED (the class-membership side condition is a finite check, COMPUTER-ASSISTED) |
| 3 | Template counts after Lemma B: (7): 233 → 101; (6,4): 28,133 → 14,192; (5,4,3): 1,916,320 → 305,187*; (4,4,4): 2,203,809 → 875,984*; (3): 13 → 6 (*referee computation, single implementation) | COMPUTER-ASSISTED (exact enumeration) |
| 4 | Proposition C: an exact double-detachment identity expressing μ(W,v) for an undecorated pair through intervals with one fewer undecorated pair | PROVED; also checked on 1,440 random intervals |
| 5 | Corollary: constraints on a minimal counterexample, including a strict inequality "crossing terms dominate attaching terms" | PROVED |
| 6 | (A) holds for (3,2^6): all 35,315,725,381 strict intervals, no violation. Among the audits recorded in ANS-197/200, this is the first shape with seven repeated colours | COMPUTER-ASSISTED |
| 7 | (A) for the four families for all m | OPEN. No counterexample found; no proof |

The unrestricted classification is **not** completed here. I am an AI system; no human has checked this report.

---

## 1. Setting

Notation follows ANS-200 and the paper on Möbius sign alternation. V_λ is the poset of vector partitions of content λ, ordered by refinement; #u is the number of blocks; r(u,v) = #u − #v; property (A) says (−1)^{r(u,v)} μ(u,v) ≥ 0 for all u ≤ v. For a multiset W of block vectors, U(W) is its coarsening poset; [W,v] ⊆ U(W).

Inherited results that are used (all accepted earlier): containment heredity; preservation of (A) under adjoining simple colours; Theorem 1 of ANS-200 (classification for at most five repeated colours or core mass at most 14); Theorem 2 and Corollary 2.1 of ANS-200 (double-colour reduction); the all-twos theorem (Theorem 5.1 of the CM-classification paper: every interval of V_(2^M,1^F) is CM over Z[1/2], hence has alternating Möbius sign); Lemma 4.2 of that paper (detachment of a simple colour); the reduction of ANS-197 to the four families.

Write λ = (κ, 2^m) where κ collects the colours of multiplicity at least 3 ("core coordinates") and the m doubled colours are distinguished. For a block w, π(w) denotes its core projection. A lower endpoint W is **normal** if every block contains at most one doubled unit (ANS-200 (2)). In a normal W each doubled colour x forms

* an **undecorated pair** {x, x} (I also call it a free pair),
* a **half-decorated pair** {x + a, x} with a ≠ 0 a core vector, or
* a **fully decorated pair** {x + a, x + b}, a, b ≠ 0.

The **core multiset** C(W) is the multiset of nonzero core projections π(w), w ∈ W. It is a vector partition of κ.

### Minimal-counterexample framework

Let Q be the class of shapes whose core avoids the eight obstructions of F_A. Suppose (A) fails somewhere in Q. Choose a failing shape λ of minimal core mass |κ| + 2m. By simple-colour preservation λ has no simple colour, and by ANS-197 and Theorem 1 of ANS-200 it is (κ, 2^m) with κ contained in one of (7), (6,4), (5,4,3), (4,4,4), with ℓ(κ) + m ≥ 6 repeated colours in total and core mass at least 15. Among the failing intervals of V_λ choose [W,v] for which W has the fewest undecorated pairs. Every reduction below either lowers the core mass (then the hypothesis applies) or lowers the number of undecorated pairs of the lower endpoint inside the same V_λ (then the second minimality applies).

## 2. Why Corollary 2.1 of ANS-200 does not close the induction (PROVED)

In the construction of Theorem 2 of ANS-200 each doubled colour gives an edge of a graph on the blocks of W. For a **normal** W every vertex has degree at most one, so every component containing a doubled colour is a loop-free single edge. Step 2 of that construction then replaces each such edge by "one new doubled marker" carrying the same decorations. The source W' is W itself up to renaming, m' = m, and identity (1) of ANS-200 is a tautology. So the double-colour reduction is vacuous exactly on normal endpoints, and those are the only ones left.

The obstruction is not an artefact of the method. The (12,2) witness of ANS-200 has the normal lower endpoint u = a^[6] | (a^2)^[3] | b | b, in which b is an **undecorated** pair, and μ(u, a^5b | a^7b) = 5 at rank 9. So "adding an undecorated pair preserves signs" is false for general cores. Any proof for the four families must use a property of those cores that (12) lacks. Section 5 shows numerically where this enters (the crossing terms of Proposition C).

## 3. Lemma A — fixed blocks (PROVED)

**Lemma A.** Let [W,v] ⊆ V_(κ,2^m).

1. If some block of v is a single unit x of a doubled colour, then [W,v] is isomorphic to an interval of V_(κ,2^(m−1),1).
2. If x is an undecorated pair of W and the block x^2 occurs in v, then [W,v] ≅ [W_0,v_0] × (two-element chain), where W_0 and v_0 delete the x-blocks. Hence μ(W,v) = −μ(W_0,v_0), and this interval lies in V_(κ,2^(m−1)).

In both cases (A) for the smaller content gives the correct sign.

*Proof.* (1) A block of v equal to the unit x can only be the image of one block of W equal to x, so x is a singleton block of W. For W ≤ z ≤ v the block of z mapped onto it is also that singleton. Hence every element contains this block. Deleting it is a bijection onto an interval of the content with one x unit removed, where x is now a simple colour. It preserves and reflects groupings, by the argument of Lemma 4.1 of the CM-classification paper: a target singleton can only come from an identical source singleton. (2) The only blocks of W containing x are the two singletons, so the block x^2 of v is their union. Every z in the interval has either x | x or x^2, and the rest of z is an arbitrary element of [W_0,v_0]. The x-part and the rest group independently. ∎

## 4. Lemma B — isolated-value recoding (PROVED)

**Definition.** Let W be a lower endpoint. A core value c (a vector that occurs in C(W)) is **isolated** if any two sub-multisets S, T of the blocks of W with Σ_S w = Σ_T w (full vectors) contain the same number of blocks w with π(w) = c. It is **v-isolated** if this holds whenever, in addition, Σ_S w ≤ β componentwise for some block β of v.

Isolation with core sums in place of full sums implies isolation. That is the "core-isolated" notion used for the first count in Section 4.2.

**Lemma B.** Let c be a v-isolated core value of W with n = mult_C(W)(c). Let W* be obtained from W by replacing, in each block w with π(w) = c, the core part c by one unit of a fresh colour γ. Let L be the linear map sending γ to c and fixing every other coordinate. Blockwise substitution by L is a poset isomorphism

  [W*, v*] → [W, v],

where v* is the unique lift of v. The content of W* is (κ − n c) ⊕ (n) ⊕ 2^m: the new colour γ has multiplicity n. Its core mass is smaller than that of λ whenever |c| ≥ 2. If c is isolated, the same holds for the whole upper sets: U(W*) ≅ U(W).

*Proof.* Call a vector y* **feasible** if it is the sum of a sub-multiset S* of the blocks of W* whose image L(y*) lies below a block of v. Let y*_1, y*_2 be feasible with sources S_1, S_2 (sub-multisets of W, identified with those of W*) and L(y*_1) = L(y*_2). Then Σ_{S_1} w = Σ_{S_2} w lies below a block of v. By v-isolation, S_1 and S_2 contain the same number k of c-blocks. Hence y*_1 and y*_2 have γ-coordinate k. Their core coordinates are Σ_{S_i} π(w) − k c, which are equal, and their other coordinates are equal because L fixes them. So y*_1 = y*_2: L is injective on feasible vectors.

Let q be blockwise substitution. It is order-preserving and maps U(W*) into U(W). Every z ∈ [W,v] has a lift: transport a grouping W → z. Every block of z lies below a block of v, so all lifted blocks are feasible, and by injectivity the lift is unique. If z ≤ z' in [W,v], transport the grouping blockwise. The sums are feasible and are sent by L to the blocks of z', so by injectivity they are the blocks of the lift of z'. Thus q is an order isomorphism between q^{-1}([W,v]) = [W*, v*] and [W,v]. For an isolated c, drop the condition "below a block of v". The content statement is immediate. The core mass falls by at least n|c| − n when n ≥ 2 and by at least |c| when n = 1 (more if some residual coordinate κ_i − n c_i drops to 1 or 2 and leaves the core). ∎

**Corollary B.1 (dissociated cores).** Suppose all distinct sub-multisets of C(W) have distinct sums and every value has multiplicity at most 2. Recoding all values simultaneously (one fresh colour γ_c per value c) gives U(W) ≅ U(W') with W' of content (2^M, 1^F): if two feasible lifted vectors have equal L-images, the corresponding W-sums are equal, so by dissociation they contain the same multiset of core values, hence have equal γ_c-counts and are equal. (Iterating Lemma B one value at a time needs the same remark, because after one recoding a coordinate may fall below multiplicity 3; the proof of Lemma B only uses the class of blocks sharing the sub-vector c.) Then every interval [W,v] is CM over Z[1/2] by the all-twos theorem, and in particular has the correct sign, **for every number of undecorated pairs**. This contains the "unconditional consequence" remark after ANS-200 Corollary 2.1 as a special case.

**Class condition (COMPUTER-ASSISTED, finite).** To use Lemma B inside the minimal-counterexample framework, the recoded shape must lie in Q. Its parts of size at least 3 are the residual parts κ_i − n c_i ≥ 3, together with n if n ≥ 3. I checked by exhaustive enumeration all 18 cores contained in one of (7), (6,4), (5,4,3), (4,4,4), all their vector partitions C, and every core-isolated value of mass at least 2. In every case the recoded parts of size at least 3 are contained in one of the four family cores, so the recoded shape lies in Q (`templates217.py`, final check: "18 subcores checked; failures 0"). The same parts arise for full and v-relative isolation, because the recoded content depends only on (κ, c, n).

### 4.1 Consequence for a minimal counterexample

In the framework of Section 1, the failing interval [W,v] satisfies:

* (i) W is normal (ANS-200 Corollary 2.1, which lowers m);
* (ii) no doubled unit is a singleton block of v, and no undecorated pair of W forms an x^2 block of v (Lemma A);
* (iii) no core value of W of mass at least 2 is v-isolated (Lemma B).

### 4.2 How many templates survive (COMPUTER-ASSISTED, exact)

ANS-200 §3 calls a normal endpoint, minus its undecorated pairs, a decorated template. Undecorated pairs never alter the counts in the isolation test: their two blocks are equal vectors in a private colour. So the absolute version of (iii) is a property of the template alone, uniform in the number b of undecorated pairs.

| Core κ | Templates (ANS-200 (3)) | Core multisets C | C with no core-isolated value of mass ≥ 2 | Templates with no core-isolated value | Templates with no fully isolated value |
|---|---:|---:|---:|---:|---:|
| (3) | 13 | 3 | 1 | 6 | 6 |
| (7) | 233 | 15 | 5 | 140 | 101 |
| (6,4) | 28,133 | 323 | 113 | 18,823 | 14,192 |
| (5,4,3) | 1,916,320 | 6,014 | 464 | 583,815 | 305,187* |
| (4,4,4) | 2,203,809 | 6,721 | 1,696 | 1,268,206 | 875,984* |

The template totals reproduce ANS-200 exactly, which checks the enumerator. For (7) the five surviving core multisets are 1^7, 2·1^5, 2^2·1^3, 3·1^4 and 3·2·1^2. For (3) the only one is 1^3: the three units of the triple colour lie in three different blocks. The entries marked * for the two largest cores were not computed by me; they were computed by the referee of this report (ANS-219) with a single implementation, which reproduces my values for (3), (7) and (6,4).

So for every template outside the surviving list, (A) holds above it for **all** b, given (A) for smaller core mass. The free pairs are harmless there.

## 5. Proposition C — the double-detachment identity for an undecorated pair (PROVED)

Let x be an undecorated pair of W, W = W_0 ⊔ {x, x}. Inside [W,v] define

* attaching elements a_β: W_0 with x added to one block β of W_0, together with the singleton x (one element for each distinct vector β);
* crossing elements c_{β,β'}: x added to two different block occurrences β, β' of W_0, with equal results identified.

Let A_x(v) and X_x(v) be the sets of these elements that lie below v.

**Proposition C.** Assume that r(W,v) ≥ 3, that no block of v is the unit x, and that x^2 is not a block of v (these excluded cases are Lemma A). Then

  μ(W,v) = − Σ_{a ∈ A_x(v)} μ(a,v) − Σ_{c ∈ X_x(v)} μ(c,v).   (C)

*Proof.* (The construction is that of the proof of Lemma 5.5 of the CM-classification paper, there for W = 0̂ in V_(2^m) and used for homology; here W_0 is arbitrary and only the Euler characteristic is needed.) Let d(z) detach both units of x: delete them from their blocks, keep the nonzero residuals, and add two singleton blocks x. As in (11) of the CM-classification paper, composing grouping witnesses shows that d is order-preserving, idempotent, d(z) ≤ z, and W ≤ d(z) for z ∈ [W,v]. The set E = {z ∈ (W,v] : d(z) = W} consists exactly of the elements in which W_0 is unchanged and only the x units have been attached. These are

* α (block x^2), of rank 1;
* the attaching elements a_β, of rank 1;
* t_β (block x^2 + β), of rank 2;
* the crossing elements c_{β,β'}, of rank 2.

E ∪ {W} is a down-set. Let D_0 = (W,v) \ E. Since r ≥ 3, v ∉ E, so q := d(v) ≠ W; and q < v because x is not a singleton block of v. For z ∈ D_0 we have d(z) ∈ D_0 and d(z) ≤ q. So the comparisons z ≥ d(z) ≤ q contract ΔD_0. Because D_0 ∪ {v} is an up-set of [W,v], adjoining a bottom to it shows Σ_{z ∈ D_0 ∪ {v}} μ(z,v) = −χ̃(ΔD_0) = 0. The dual Möbius recurrence then gives μ(W,v) = −Σ_{e ∈ E} μ(e,v).

If x is separated in v, then α and t_β are not below v, and this is (C). If x is together in v, its block is x^2 + p with p ≠ 0. In [α,v] halve the x-coordinate: x^2 becomes a uniquely marked singleton, and its block grows from α to v. Since r(α,v) ≥ 2, Lemma 4.2 gives Δ(α,v) ≃ ∨_β ΣΔ(t_β,v), hence μ(α,v) = −Σ_β μ(t_β,v). So the α- and t-terms cancel, giving (C). ∎

*Check.* Identity (C) was compared with direct Möbius computation on 1,440 random intervals in (7,2,2), (5,2,2,2), (12,2), (4,4,2), (5,3,2,2), (8,2,2) and (7,2,2,2), with no discrepancy (`t5.py`). For the (12,2) witness (C) reads

  5 = −(19 + 36) − (−19 − 32 − 9).

The attaching terms have the right sign. They are outweighed by three crossing terms (`t6.py`).

**Signs in (C).** Each a ∈ A_x(v) has rank 1 above W. Its lower endpoint has one undecorated pair fewer, or is non-normal when β contains a doubled unit. So −μ(a,v) has the correct sign (−1)^r. Each c ∈ X_x(v) has rank 2, so −μ(c,v) has the **wrong** sign. The whole difficulty is concentrated in the crossing terms.

**Corollary C.1 (PROVED).** In the framework of Section 1, the failing interval [W,v] also satisfies:

* (iv) r(W,v) ≥ 3 (ranks 1 and 2 always have μ = −1 and μ = (#atoms − 1) ≥ 0);
* (v) for every undecorated pair x of W, X_x(v) ≠ ∅, and
  Σ_{c ∈ X_x(v)} |μ(c,v)| > Σ_{a ∈ A_x(v)} |μ(a,v)|.

*Proof.* Every a and c has a lower endpoint with fewer undecorated pairs in the same V_λ, or a non-normal one (smaller core mass after ANS-200 Theorem 2). By minimality all of them have the correct sign. Then (C) gives (−1)^r μ(W,v) = Σ_a |μ(a,v)| − Σ_c |μ(c,v)|, and this is negative. ∎

In particular, if W has an undecorated pair x for which no two block occurrences of W_0 can be placed in the x-block(s) of v simultaneously, then [W,v] is not a minimal failure. No pair is deleted by this; what is proved is only the necessary condition X_x(v) ≠ ∅ (with the strict inequality above) for every undecorated pair x of a minimal failure.

*No uniform margin.* In shapes where (A) is already known, all attaching and crossing terms have the correct sign, so (C) gives Σ|crossing| − Σ|attaching| = −(−1)^r μ(W,v) ≤ 0 automatically; sampled ratios (`t7.py`) are therefore not evidence. The useful observation is simply that intervals with μ(W,v) = 0 and an undecorated pair exist (they are plentiful, e.g. in (3,2,2,2)), so the ratio equals 1 there and no bound Σ|crossing| ≤ θ Σ|attaching| with θ < 1 can hold. In (12,2) the ratio reaches 60/55.

## 6. Computation: (A) for (3,2^6) (COMPUTER-ASSISTED)

(3,2^6) has core mass 15 and seven repeated colours, so neither part of Theorem 1 of ANS-200 covers it. It is contained in (7,2^6) and is not contained in (7,2^5). I ran the ANS-200 batch engine `orbit_batch.cpp` unchanged, except for an alarm of 850 s instead of 1100 s and renamed environment variables (file `orbit_batch217.cpp`), on all intervals:

| Shape | Elements | Colour orbits of upper endpoints | Strict intervals | Violations of (A) | Zero values | max abs μ | Time | Peak RSS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| (3,2^6) | 14,160,253 | 47,054 | 35,315,725,381 | 0 | 222,066,862 | 227,032,200 | 185.6 s | 2.71 GB |

The lower-interval part, (B), also has 0 violations. The element count agrees with an independent count from the generating function ∏_b (1 − x^b)^{-1} (`count.cpp`: 14,160,253). Regression runs of the same binary on (7,2^3), (3,2^4) and (3,2^5) give 0 violations, and (7,2^3) reproduces the ANS-200 record exactly: N = 22,699, 5,178 orbits, 6,556,665 pairs.

Accumulator safety. The colour group has order 720 and the mass is 15. The labelled-chain bound 2·720·15!·14! ≈ 1.6·10^26 < 2^127 bounds the 128-bit accumulators, as in ANS-200 §5. The program asserts every 64-bit conversion and every orbit division.

**Consequence.** (A) holds for every shape whose core is contained in (3,2^6). For the sub-family (3,2^m) of (7,2^m) the verified range rises from m ≤ 5 to m ≤ 6.

Larger new shapes do not fit the memory limit with this engine. The engine needs about 190 bytes per element. The next candidates have (4,2^6): 37,134,433, (3,3,2^5): 44,268,813 and (7,2^6): 392,609,343 elements.

## 7. What remains (OPEN)

Combining Sections 2–5, a minimal failure of (A) in the union of the four families is an interval [W,v] in V_(κ,2^m) with κ ⊆ (7), (6,4), (5,4,3) or (4,4,4), core mass at least 15 and m + ℓ(κ) ≥ 6, such that:

1. W is normal, and its template is one of the surviving templates of Section 4.2. Even relative to v, no core value of mass ≥ 2 is v-isolated. For (3,2^m) in particular the three units of the triple colour lie in three different blocks (6 templates). For (7,2^m) the core multiset is one of 1^7, 2·1^5, 2^2·1^3, 3·1^4, 3·2·1^2.
2. v has no doubled-unit singleton block and no x^2 block for an undecorated pair x.
3. r(W,v) ≥ 3, and for every undecorated pair x the crossing terms strictly dominate the attaching terms in (C).
4. The shape is not contained in (3,2^6), (7,2^5), (6,4,2^3), (5,4,3,2^2) or (4,4,4,2^2).

What is missing is a mechanism bounding the crossing terms. Within the scope of this report (the ANS-200 materials and my own computations) I found no injection, sign-reversing involution or generating function that does it. Templates with **no** undecorated pair still occur for m ≤ |κ|, for example (7,2^6) and (7,2^7). They form a finite but unverified set: verifying them needs intervals of V_(7,2^7), which is beyond the engine's memory.

### Holes and limitations

* Lemma B's class condition was checked by a finite enumeration (Section 4), not by a uniform argument.
* The fully isolated template counts for (5,4,3) and (4,4,4) come from the referee's single implementation (ANS-219), not from mine.
* Proposition C is exact, but it does not imply sign preservation. Corollary C.1 is a necessary condition for a minimal failure, not a proof.
* No new obstruction was found. The only new positive data are (3,2^6) and the identity checks.
* I did not attempt a homology-level version (a Lemma 5.5 analogue with a core). Because (3,2,2,2) is not CM over Q, such a statement would at best give Euler characteristics.

## 8. Reproduction

All programs are in `claude/REQ-217/`. Run them from that folder.

```sh
c++ -O3 -std=c++17 orbit_batch217.cpp -o orbit_batch217
./orbit_batch217 a_3_2x6.json all 3 2 2 2 2 2 2      # ~190 s, ~2.7 GB; writes .columns.tsv and a scratch .ideals.bin
c++ -O2 -std=c++17 count.cpp -o count && ./count 3 2 2 2 2 2 2   # 14160253
python3 templates217.py "(7,)" list                  # also "(6,4)", "(5,4,3)", "(4,4,4)", "(3,)"
python3 templates_full217.py "(7,)"                  # full-vector isolation; "(6,4)" takes ~2 min
python3 t1.py                                         # reproduces the (5,4,4,2) and (12,2) witnesses
python3 t2.py; python3 t8.py                          # Lemma B / Corollary B.1 consistency checks (upper-set sizes)
python3 t5.py 1 "(7,2,2)" 300                         # identity (C) on random intervals; other seeds/shapes as in §5
python3 t6.py                                         # identity (C) on the (12,2) witness
python3 t7.py 1 "(7,2,2)" 400                         # crossing/attaching ratio experiment
```

`vp.py` is a small exact Python engine for intervals [W,v] (refinement test, interval generation, μ from below and from above). The scratch file `a_3_2x6.json.ideals.bin` was deleted after the run.

SHA-256: `a_3_2x6.json` c68fab6c33451f5feb5e0f95ac98fa779de73aa4e5789dfb3c9b8033f10eacdc; `orbit_batch217.cpp` edc7ec5ac10987d5e7f4328a69f9792fd9caa4e304ba9d3025e18e8f6316874b.

Computations finished 2026-12-15 14:19 JST. No Lean, no `pgrep`, no MathOverflow or Stack Exchange pages, and no outside writes were used. Attribution: the double detachment, the exceptional list α, a, t, c and the α/t cancellation by halving the x-coordinate and applying Lemma 4.2 are the construction in the proof of Lemma 5.5 of the CM-classification paper; Lemma B is a variant of the fresh-colour substitution in step 3 of ANS-200 Theorem 2 and of the halving substitution in that paper. What I have not seen in the ANS-197/199/200/212 materials or the two papers is only the generalisation: an arbitrary multiset W_0 over an arbitrary core, the explicit Möbius identity (C) used with signs, Corollary C.1, and the isolation criterion of Lemma B. I make no claim beyond that scope.
