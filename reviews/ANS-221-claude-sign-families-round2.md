# ANS-221 — Second attempt on the crossing terms of Proposition C (ANS-217): no substantive progress

> **Status.** Written by an AI system and not refereed. No human has checked it. The four families (7,2^m), (6,4,2^m), (5,4,3,2^m), (4,4,4,2^m) remain **unresolved**. This round found no mechanism that bounds the crossing terms. It records which routes failed, why they failed, and a few side observations, so that the routes are not retried blindly.

| # | Item | Status |
|---|---|---|
| 1 | A sign-reversing pairing of crossing and attaching terms, route (a) | No progress. Two candidate identities were refuted by computation |
| 2 | Closed forms in the number b of undecorated pairs, route (b) | Natural "parallel" families of upper endpoints give irregular sequences. One special family fits a product formula, which is CONJECTURED from data and not proved |
| 3 | Direct verification of the finitely many templates with no undecorated pair, route (c) | Not feasible within 4 GB and 15 min with the available tools. A size estimate is given |
| 4 | (A) for the four families | OPEN |

Notation is that of ANS-217: W = W_0 ⊔ {x,x} with x an undecorated pair. Attaching elements a_β and crossing elements c_{β,β'} are as defined there, and identity (C) is

  μ(W,v) = −Σ_a μ(a,v) − Σ_c μ(c,v).

## 1. Route (a): pairing crossing terms with attaching terms

**1.1 No universal per-term domination.** Any injection or sign-reversing involution that works without using the core would give Σ|c| ≤ Σ|a| for every core. This is false: for the (12,2) witness, Σ|c| = 60 > Σ|a| = 55 (ANS-217 §5). Hence any pairing must use a property of the cores (7), (6,4), (5,4,3), (4,4,4) that (12) lacks. I did not find such a property.

**1.2 Splitting a separated pair does not preserve μ (COMPUTER-ASSISTED, refutation).** Suppose x is separated in v, in blocks x + p_1 and x + p_2. A tempting route is to recolour the two units of x as simple colours x_1, x_2, following v, and to hope for μ(W,v) = μ(W^s, v^s). The right-hand side lies in a shape of smaller core mass, so it has the correct sign by minimality. If this equality held, every separated undecorated pair could be eliminated, and only pairs that are together in v would remain.

The equality is false in general. On random intervals with r ≥ 3 and no singleton x-block in v (`sep.py`):

* (7,2,2): 114 equal and 36 unequal;
* (5,3,2): 104 equal and 21 unequal.

Examples in (7,2,2), written as (μ(W,v), μ(W^s,v^s)), are (57, 60), (−11, −14) and (43, 50). In (5,3,2) the inequality |μ(W,v)| ≤ |μ(W^s,v^s)| also fails, for example (8, 7). So neither the equality nor a one-sided bound holds. The discrepancy is the chain-lift correction of ANS-200 Theorem 4. In this setting U(W) is the orbit poset U(W^s)/τ, where τ exchanges x_1 and x_2. I could not control the sign of that correction.

**1.3 Applying (C) again.** Every crossing element c has one undecorated pair fewer than W. Applying (C) to another undecorated pair y of c, or of W, produces new crossing terms of the same kind, again with the wrong sign relative to their own lower endpoints. Two levels of expansion on small examples showed no telescoping or cancellation pattern. I record this as tried, with nothing found.

## 2. Route (b): μ as a function of b

μ(W_{T,b}, v) depends on v as well as on b, and the set of v grows with b. A function of b therefore needs a family v_b. The natural choice places every undecorated pair identically ("parallel" families): X = x_1 ⋯ x_b is appended to chosen blocks, once to each of two blocks (separated) or twice to one block (together). Below, W is the bottom of V_(7,2^b) (core multiset 1^7, the hardest surviving type), and the values are (−1)^r μ(W, v_b) for b = 0, 1, 2, 3, 4 (`fam1.py`, `fam2.py`). Every value is non-negative, as (A) requires.

| v_b | b = 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| a^3X \| a^4X | 0 | 3 | 0 | 800 | 23,186 |
| a^2X \| a^5X | 0 | 2 | 6 | 618 | 19,048 |
| aX \| a^6X | 0 | 1 | 11 | 362 | 11,885 |
| a^7X \| X | — | 1 | 8 | 144 | 4,320 |
| a^3 \| a^4X^2, a^3X^2 \| a^4, a^2X \| a^2X \| a^3, aX \| a^2X \| a^4 | 0 | 0 | 0 | 0 | (b ≤ 3 only) |

The first three rows show no recognisable recurrence: 23,186 = 2·11,593, and the zero at b = 2 in the first row breaks any simple monotone pattern. Five terms cannot determine a linear recurrence of useful order, and b = 5 is beyond the Python engine within the time limit. I did not find closed forms for these rows.

**Observation (CONJECTURED from data, not proved).** For v = a^k X | X in V_(k,2^b),

  (−1)^r μ(0̂, v) = (b−1)! · (b+k−1)! / k!.

This matches every computed case: k = 2, 3, 4 with b = 1..4; k = 5 with b = 1..3; k = 7 with b = 1..4 (`fam3.py`, `fam1.py`). The shape of the formula suggests a product of a partition-lattice factor (b−1)! and a pointed-theorem factor of the type in Proposition 4.4 of the CM-classification paper. I have not proved it. It concerns one very special family of upper endpoints and does not bear on the general sign question.

## 3. Route (c): templates without undecorated pairs

For κ = (7) a template with no undecorated pair has m = t ≤ 7 decorated pairs. A minimal counterexample needs ℓ(κ) + m ≥ 6, so the cases m = 6 and m = 7 remain beyond the audited (7,2^5). For m = 7 the only possibility with a surviving core multiset is seven half-decorated pairs, W = (a + x_i | x_i), i = 1..7. A single lower endpoint needs μ(W,v) for every v ∈ U(W). The sizes |U(W)| for the analogous W with k half-decorated pairs are:

| k | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| \|U(W)\| | 15 | 191 | 3,715 | 99,340 | 3,447,741 |

(`hd.py`, exact enumeration.) The ratios grow from about 27 to 35, so k = 7 gives roughly 10^8 elements before the S_7 symmetry. That is beyond 4 GB with the ANS-200 engine (about 190 bytes per element, and it enumerates all of V_(7,2^7), which has 392,609,343 elements). Lemmas A and B do not shrink this W: its core values all have mass 1, and v-dependent reductions act on intervals, not on U(W). A dedicated orbit engine on U(W) alone might fit, but I did not build one in this round.

## 4. Conclusion

There is no substantive progress on the open problem in this round. Identity (C), Lemmas A and B, and the template counts of ANS-217 remain the best structural statements I have. The routes that did not work are:

* a core-independent pairing, refuted by (12,2);
* μ-preserving splitting of separated pairs, refuted (§1.2);
* naive closed forms in b along parallel families, which give irregular data (§2);
* direct verification of the finite no-pair templates, infeasible as estimated (§3).

As instructed, I stop here.

## Reproduction

Folder `claude/REQ-221/`. `vp.py` is copied from ANS-217.

```sh
python3 sep.py 1 "(7,2,2)" 300; python3 sep.py 2 "(5,3,2)" 300   # §1.2
python3 fam1.py 3                                                  # §2 table, b <= 3
python3 fam2.py 'a3X|a4X' 4     # also 'a2X|a5X', 'aX|a6X', 'a7X|X'; 30-130 s each
python3 fam3.py                                                    # §2 observation
python3 hd.py 6                                                    # §3 sizes (k = 6 takes ~90 s)
```

Computations finished 2026-12-15 14:59 JST. No Lean, `pgrep`, `ps`, MathOverflow or Stack Exchange pages were used.
