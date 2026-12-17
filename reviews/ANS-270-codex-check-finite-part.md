# REQ-270: Finite-part referee report

**Verdict: CORRECT — Theorem 4.1(iv).** The supplied enumeration is complete within the stated reduction and shortcut. Independent exact computation reproduces every row, including **all cases in both \((2,2)\) and \((2,1,1)\)**. Items 1–5 of ANS-269 are resolved.

## Enumeration audit

**Proved/code-reviewed:**

- **Relation spaces — CORRECT.** `reltypes.py:101–125` enumerates mixed-sign box vectors up to sign and builds their spans by breadth-first search. Every admissible space has a basis drawn from these vectors. Every intermediate span is admissible: containing a nonzero nonnegative vector or an \(e_i-e_j\) persists in superspaces. Consequently, pruning cannot remove a path to an admissible space. RREF identifies spaces exactly; each layer has fixed dimension, so layer-local deduplication suffices.
- **Positivity — CORRECT.** `reltypes.py:57–79` tests whether \(x=tR\ge0\) and \(\sum x_i=1\) are feasible, using exact rational Fourier–Motzkin elimination. Normalization captures every nonzero nonnegative vector in the span.
- **Representative values — CORRECT for the completed enumeration.** `reltypes.py:40–55,81–99` constructs integral nullspace basis vectors and a positive integral vector \(p\). The rows \(p,b_j+M_jp\) span exactly \(V^\perp\), so their columns realize exactly the kernel \(V\); the distinct-letter test ensures distinct values. **Implementation limitation:** the coefficient search stops at radius 39 and asserts if unsuccessful. This is not a universally terminating construction, but it caused no failure or omission in the completed run.
- **Patterns and shortcut — CORRECT.** `one_vs_many.py:36–59` covers the type-A and type-B constructions, including new letters, and applies the necessary atom bound. The shortcut in `paper_v1b.md:127` is valid: without additional atoms, every top realization uses the listed pairs; the content test makes that realization unique. Any collision between subfamilies would, by sum-freeness and replacement inside the top family, produce another top realization.
- **Caching and comparisons — CORRECT.** `one_vs_many.py:61–74` keys relation spaces by the ordered multiplicities and interval types by **`(fam, generic)`**. Thus a shortcut result cannot replace a full enumeration. Each sum-free relation space remains a separate entry. Lines 89–96 compare every retained source/target type pair. The interval construction, sum-free test, and exact isomorphism search in `posets.py:14–70,93–113` implement the required definitions.

## Independent numerical recomputation

`independent_check.py` imports none of the supplied programs. It uses primitive integer row elimination, positivity feasibility in nullspace coordinates, restricted-growth enumeration of letter patterns, multiset partitions, quotient-valued sums, and an exact rank-by-rank matching of lower-cover sets.

Here **R/SF** means admissible relation-space instances / sum-free instances. Target totals sum over patterns; each shortcut pattern contributes **one generic instance**, rather than all its relation spaces.

| \(n\) | Shape of \(T\) | Patterns / shortcuts | \(T\): R/SF | All \(Z\): R/SF | Isomorphic pairs |
|---:|---|---:|---:|---:|---:|
| 4 | \((3,1)\) | 15 / 7 | 3 / 1 | 64 / 38 | 7 |
| 4 | \((2,2)\) | 32 / 13 | 3 / 1 | 3,505 / 2,732 | 0 |
| 4 | \((2,1,1)\) | 5 / 0 | 15 / 2 | 15,958 / 7,879 | 0 |
| 5 | \((4,1)\) | 16 / 0 | 4 / 1 | 200 / 118 | 3 |
| 5 | \((3,2)\) | 2 / 0 | 5 / 2 | 13 / 9 | 0 |
| 5 | \((3,1,1)\) | 3 / 0 | 30 / 3 | 232 / 127 | 0 |
| 6 | \((5,1)\) | 4 / 0 | 5 / 1 | 91 / 27 | 0 |
| 6 | \((4,2)\) | 3 / 0 | 6 / 2 | 26 / 17 | 0 |
| 6 | \((4,1,1)\) | 3 / 0 | 51 / 4 | 430 / 216 | 0 |

The seven matches for \((3,1)\) split as three for \(\langle uu,uuv\rangle\) and four for \(\langle uuv,uv\rangle\). The three matches for \((4,1)\) all have pattern \(\langle uu,uuuv\rangle\). **Every matching instance is value-injective on both sides.**

Commands, run sequentially in the assigned working folder:

```sh
python3 -u bounded_run.py one_vs_many.py > author_run.log 2>&1
python3 -u bounded_run.py independent_check.py 3,1 4,1 3,2 3,1,1 5,1 4,2 4,1,1 > independent_small.log 2>&1
python3 -u bounded_run.py independent_check.py 2,2 2,1,1 > independent_large.log 2>&1
python3 compare_results.py > comparison.log
```

All exited successfully. The author run took **317.235 seconds**; the independent batches took **0.358** and **14.889 seconds**, respectively. Both difficult rows were completed, with every required comparison performed. Peak resident memory was below **118 MiB** in every run. The comparison script confirmed all counts, matching patterns, and value-injectivity results.

## Status of ANS-269 items 1–5

1. **Resolved:** the previously unavailable finite computation is supplied, reviewed, successfully executed, and independently reproduced.
2. **Resolved:** Example 6.2 now fixes \(a=3,b=5,c=4\) (`paper_v1b.md:177`). Its admissible merged sums are \(7,8,9,12\), none an original value.
3. **Resolved:** Proposition 2.6 removes the redundant assumption (`paper_v1b.md:51–58`).
4. **Resolved:** Definition 5.1 explicitly omits all \(uv\) terms and sets \(m=0\) when \(\varepsilon=0\) (`paper_v1b.md:151`).
5. **Resolved:** the construction explicitly uses integral \(q\), integral basis vectors, and integral \(N\) (`paper_v1b.md:127`). Rational density in the rational nullspace, followed by clearing denominators, justifies the positive integral choice.

## Limits and environment

I did not enumerate the types legitimately bypassed by the shortcut, re-audit unrelated proofs, run Lean, or assess novelty. This was an independent implementation, **not a blind review**: the supplied text and code were read before the checker was written.

`nice` was denied, and setting `RLIMIT_AS` failed. The authorized ordinary execution used a 1,190-second watchdog and a resident-memory monitor with a 3,500 MiB cutoff; measured usage remained far below both requested limits.