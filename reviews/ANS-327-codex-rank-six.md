> Note added on publication (2026-12-22): this report refers to the first version of the rank-six package (not published; corrected and replaced by `scripts/general-intervals/rank6/`). The published text is `papers/general-intervals/moves.md` for Sections 18–23 and `scripts/general-intervals/rank6/` for rank six; the corrections asked for here are included there.

**Overall verdict: GAP, repairable.** The computations strongly support the reported result, and I found no counterexample to Conjecture 9.39. However, the central invariant is **WRONG as written**, one hash-collision handling path has an out-of-bounds defect, and the enumeration monitor contains a data race. I would require the corrections below before accepting the package as a completed computer-assisted proof.

All line references below refer to the supplied files.

**The completeness invariant needs a base-compatibility hypothesis.**

`PROOF.md:13–14` states:

> “If a retained state … has V contained in V′_T and its type is not the type of T…”

This is insufficient. It must additionally require that the current base \(E\) is a realization of \(T\).

Here is a counterexample to the literal invariant:
\[
W=\{a^8\},\qquad
S=((8),0,\{a^2,a^6\}),\qquad
T=(W,\{3a,5a\}).
\]
Both pairs are reduced and sum-free of rank six. For one positive colour, \(V'_T=0\). The state \(S\) is retained, its type differs from that of \(T\), and no strictly larger space can be contained in \(V'_T\).

The independent program confirms that their intervals have respectively **17 and 15 elements**. The supplied `probe/s6-8-d1.txt` contains both initial states. Thus this disproves (*), while leaving the enumeration’s inclusion of these types intact.

A sufficient replacement is:

\[
\begin{gathered}
V\subseteq V'_T,\qquad E\in R(T),\qquad
\operatorname{type}(m,V,E)\ne\operatorname{type}(T)\\
\Longrightarrow
\text{there is a retained }(m,V_2,E_2)\text{ and a renaming }\gamma
\text{ with}\\
\dim V_2>\dim V,\qquad
V_2\subseteq V'_{\gamma T},\qquad E_2\in R(\gamma T).
\end{gathered}
\]

With this correction, the target-continuation proof works. Relations forced by \(V\), together with \(E\in R(T)\), ensure that every current realization and coincidence occurs in \(T\). A missing realization can be matched to the **current** base; after all realizations are present, a missing proper coincidence can be added. Minimal-child replacement preserves containment in the target relation space. Canonical identification transports both the space and the compatibility of the retained base. Dimension increases, so the argument terminates.

The sentence at `PROOF.md:22–24` needs the same additional hypothesis.

**The individual reductions have the following verdicts.**

In this table, **CORRECT** refers to the corrected invariant above and assumes exact comparisons or the explicitly identified collision assumptions.

| Step | Verdict | Finding |
|---|---|---|
| Reduction to \(7\le |W|\le12\); scalar representatives | **CORRECT** | A singleton realization class contradicts reducedness and sum-freeness. A positive integer linear functional can preserve all relevant equalities and inequalities between vector sums. |
| Type determines the diagram | **CORRECT** | Multiplicities and realizations determine \(D\); proper fibres and the top fibre determine the quotient map and order. |
| Invariant (*), `PROOF.md:13–24` | **WRONG as written** | The one-colour counterexample above applies. Adding base compatibility repairs it. |
| Exact-cover realizations, `PROOF.md:37–44`, `core.h:106–122` | **CORRECT** | Every partition is reached by choosing a class through the lowest remaining colour. Ordering classes with the same lowest colour by their packed codes removes duplicates safely. |
| Class-by-class step (a), `PROOF.md:48–53`, `enum6.cpp:31–41` | **CORRECT** | A target matching supplies an eligible choice at every level. The final relation follows from conservation of content. |
| `badvec`, `PROOF.md:55–59`, `enum6.cpp:35–37,46` | **CORRECT** | Rejected target equations contradict positivity, distinct colours, or sum-freeness. |
| `quick`, `core.h:49–54` | **CORRECT** | The detected one-sign rows and equal-colour relations are genuine obstructions. This is a necessary filter, followed by the fuller admissibility tests. |
| Merging partial states, `PROOF.md:63–64`, `enum6.cpp:38–39` | **GAP in wording; repairable** | The assertion about identical children must concern **raw transitions**. Actual processing also uses the stored subgroup and `mixed` information. The retained subgroup remains valid, and the bookkeeping preserves the target-continuation argument. |
| `mixed` propagation, `enum6.cpp:37–41` | **CORRECT subject to the 64-bit test assumption** | Once mixed, a node stays mixed; merging unequal prefix signatures marks it mixed. |
| Skipping present realizations, `PROOF.md:66–70` | **CORRECT subject to that assumption** | A genuinely missing completion survives unless its signature is mistaken for the base signature. |
| Orbit reduction, `PROOF.md:74–85`, `enum6.cpp:23–39` | **CORRECT** | Equal exact leaf keys give genuine automorphisms. Stabilizers preserve the current space and remainder; transporting the target preserves the corrected invariant. The group cap only reduces pruning. |
| Representatives in step (b), `PROOF.md:89–96`, `enum6.cpp:43–50` | **CORRECT** | Replacing a family by a representative of its current value preserves its target value. Required target matchings remain available. |
| Minimal children, `PROOF.md:100–106`, `enum6.cpp:52–63` | **CORRECT** | A discarded target-contained child contains a retained smaller child, still target-contained and admissible. A drop requires exact containment confirmation. |
| Splitting by colour count, `PROOF.md:110–111` | **CORRECT for coverage** | Multiplicities do not change. All 57 required \((n,d)\) combinations are present. |
| Clean checkpoint/resume, `enum6.cpp:65–88` | **CORRECT algorithmically** | Workers transfer their children before returning on the stop flag. Resume restores seen keys and queues only unfinished states. |
| Kernel packing and arithmetic, `PROOF.md:128–135`, `core.h:77–84` | **CORRECT in the stated range** | The digit bounds give injective packed sum comparisons. The guarded LCM products fit the stated integer range. The completed sanitizer run supplies additional numerical evidence. |
| Monitoring thread, `enum6.cpp:84–85` | **GAP: data race** | The diagnostic `stk.size()` read occurs outside `qmu` while workers modify the vector. Snapshot its size under the mutex. UBSan does not establish absence of data races. |

For partial-state merging, the proof should explicitly combine three facts: raw transitions depend on \((Z,\mathrm{rem},i)\); the retained permutations are genuine stabilizers; and `mixed` prevents an unsafe present-realization skip. Claiming that all stored node data have identical successors is unnecessary.

**The hashes have different correctness consequences.**

| Use | Width | Consequence of a collision |
|---|---:|---|
| Retained-state key, `core.h:150`, `enum6.cpp:15–16` | 128 bits | **Dangerous:** a distinct state can be discarded. |
| Present-realization signature, `enum6.cpp:30,38,41` | 64 bits | **Dangerous:** a necessary extension can be skipped. |
| Final type key, `tdiag.cpp:120–122` | 128 bits | **Dangerous:** aggregation can discard a distinct type, potentially hiding a counterexample. |
| Interval invariant \(h_I\) | 64 bits | Harmless for correctness: collisions enlarge comparison buckets. |
| Diagram invariant \(h_D\) | 64 bits | Harmless here: stage two compares diagrams even when \(h_D\) agrees. |
| Partial-space lookup hashes | 64 bits | Harmless: space and remainder are compared exactly. |
| Family lookup hash | 64 bits | Harmless: candidate families are compared exactly. |
| Interval-class lookup hash, `tdiag.cpp:100–105` | 64 bits | **Currently unsafe because of the allocation defect below.** |
| Internal refinement hashes | 64 bits | Exact leaf data and arc verification prevent false identifications in terminating executions. |

`PROOF.md:126–127` lists only the first two assumptions. It must also discuss final type hashing and the interval-class lookup defect.

The defect is at `tdiag.cpp:105`:

```cpp
vector<vector<int>> fib(cl.size());
```

Here `cl.size()` counts **hash buckets**, whereas `q[i]` indexes the exact classes recorded in `ck`. If two distinct exact class keys share a hash, `ck.size() > cl.size()`, and the subsequent indexing goes out of bounds.

The required allocation is:

```cpp
vector<vector<int>> fib(ck.size());
```

I reproduced the failure by shortening this lookup hash to eight bits and replacing the indexing with bounds-checked indexing: the program terminated with `std::out_of_range`. After correcting the allocation, the shortened-hash program produced **byte-identical records on all 3,832 sampled states**. This is a forced-collision regression test; it is not evidence of a naturally occurring collision in the supplied run.

For the dangerous enumeration hashes, I reran six ranges with:

- the original implementation;
- full canonical-key comparison for retained states and exact multiset comparison for present realizations;
- different mixing constants for the present-realization signatures.

The **sets of complete output records**, not just their counts, agreed:

| \(|W|\) | Colours tested | States in each variant |
|---:|:---|---:|
| 7 | 1–6 | 163,764 |
| 8 | 1–6 | 140,241 |
| 9 | 1–6 | 99,643 |
| 10 | 1–6 | 101,611 |
| 11 | 1–6 | 52,258 |
| 12 | 1–8 | 69,222 |
| **Total** | | **626,739** |

These tests found no effect from the dangerous hashes in those ranges. They do not certify collision absence in the remaining ranges.

**The two-stage comparison is mathematically sufficient.**

The construction of \(h_I\) at `tdiag.cpp:53–61,117` is isomorphism-invariant. Starting from equal colours, every update depends only on the previous colour and the multiset of labelled incoming and outgoing neighbour colours. An isomorphism preserves these data at every round. It also preserves the number of distinct colours, hence the stopping round and final sorted colour list.

This argument does **not** require hash injectivity.

The diagram graph at `tdiag.cpp:118` correctly encodes the diagram. Label-2 arcs distinguish source vertices from quotient vertices and encode \(q\). Label-1 arcs encode covers in \(D\). The quotient order is recovered from images of source covers, so separate interval-cover arcs are unnecessary.

The isomorphism routine at `tdiag.cpp:124–135` explores every compatible image of its selected vertex. At a discrete leaf it verifies the proposed bijection arc by arc. Refinement collisions cannot eliminate a compatible isomorphism in a terminating search.

Finally:

- `prep2.py:4–19` groups by \(h_I\) across **all sizes**;
- it does not filter by \(h_D\);
- `tdiag.cpp:165–167` classifies diagrams and compares intervals between every pair of diagram-class representatives.

If a counterexample existed among the retained types, its members would enter the same \(h_I\) bucket. Diagram isomorphism implies interval isomorphism within each diagram class, so testing representatives of different diagram classes suffices.

**The supplied counts and stage handoffs were checked in full.**

I independently reaggregated the supplied records:

| \(|W|\) | Supplied states | Types after stored type-hash deduplication |
|---:|---:|---:|
| 7 | 2,395,702 | 2,395,702 |
| 8 | 7,209,171 | 7,209,171 |
| 9 | 2,925,644 | 2,921,606 |
| 10 | 1,050,636 | 1,032,655 |
| 11 | 1,185,313 | 1,079,318 |
| 12 | 340,787 | 253,780 |
| **Total** | **15,107,253** | **14,892,232** |

This is full reaggregation of the supplied records, rather than independent reconstruction of every type.

The manifest audit confirmed:

- all **84 stage-one chunks**, containing 15,107,253 rows, have the correct source-line numbering;
- all **1,611,920 selected representative state lines** equal their source lines exactly;
- all **322,303 multi-type buckets** are represented exactly once;
- every selected representative is used exactly once;
- the supplied stage-two summaries report **322,605 diagram classes** in those buckets;
- the 295 split buckets comprise 289 with two classes, five with three, and one with four.

Consequently the reported class count is correctly calculated as
\[
13,602,615-322,303+322,605
=\boxed{13,602,917}.
\]

**The independent recomputations found no discrepancy.**

The definition-based construction in `independent.py` was written before reading the author’s programs. It enumerates multiset partitions, realization refinements, fibres, and covers using exact unpacked coordinate vectors.

It was compared with instrumented `tdiag` on **3,832 states**, covering all 57 \((n,d)\) strata:

| \(|W|\) | States checked |
|---:|---:|
| 7 | 389 |
| 8 | 530 |
| 9 | 640 |
| 10 | 710 |
| 11 | 750 |
| 12 | 813 |

For every state, the complete realization set, proper fibres, family set \(D\), quotient fibres, source covers, and interval covers agreed. All 3,832 recomputed records also matched the saved stage-one records. Random permutations of colours, rows, and base classes preserved all output fields.

The independent numerical search used exhaustive scalar values \(1,\ldots,3\) for \(n=7,8,9\), together with random scalar and two-dimensional vector values having coordinates \(1,\ldots,15\) for every \(n=7,\ldots,12\). It produced **1,149 reduced sum-free pairs**, representing **780 types**. All 780 were present in the catalogue, with equality of full canonical type keys. Membership relabelling reused the author’s canonicalizer; the realizations and fibres supplied to it came from the independent construction.

The independent exact isomorphism routine uses tuple signatures and integer colour identifiers, with exact comparisons. It confirmed:

- **all 310 representative pairs from all 295 split buckets** have non-isomorphic intervals and non-isomorphic diagrams;
- **30 positive diagram-isomorphism comparisons in 17 other buckets** succeed.

There is one procedural limitation: the semantic construction was written before the author’s code, but the later test drivers and fallback isomorphism routine were written after reading the C++ implementation. Thus the entire exercise does not satisfy the strongest interpretation of “all independent programs written before reading the author’s.”

I also completed a full \(n=12\), all-colour enumeration using exact retained-state and present-realization comparisons, with undefined-behaviour sanitization. It finished without sanitizer errors, producing **340,789 states**. Its full canonical type-key set equals that reconstructed from the supplied 340,787 states: **253,780 types, with zero set difference**. Reconstructing fibres through an exact ordered map gave identical results. The different state counts therefore introduce no new type.

A two-stop checkpoint test at \(n=10,\ d\le4\) produced the same **5,562 exact canonical state keys** as an uninterrupted run, with an empty final stack. Raw records differed by 25 lines on each side because representatives differed.

**The following corrections are required.**

1. **Repair (*) and `PROOF.md:22–24`.** Add \(E\in R(T)\), and preserve the corresponding condition after every renaming and retained-state identification. Include the corrected continuation argument above.

2. **Clarify partial-state merging at `PROOF.md:63–70`.** Separate raw transitions from subgroup pruning and present-realization bookkeeping. Explain how these jointly preserve a compatible target continuation.

3. **Complete the hash discussion in Section 8.** State that final type keys are 128-bit hashes, while \(h_I,h_D\) are 64-bit invariants. Identify which collision assumptions remain after the tests.

4. **Fix `tdiag.cpp:105` to allocate `fib(ck.size())`.** Add a forced-collision regression test. Until fixed, the claimed exact collision handling is false.

5. **Fix the monitor’s unlocked stack-size read at `enum6.cpp:85`.** Capture the diagnostic size while holding `qmu`.

6. **Describe checkpoints as preserving the logical unfinished computation.** Do not suggest that raw representatives or state counts are intrinsically independent of scheduling and base choices. Type completeness is the needed conclusion.

7. **Document the comparison argument explicitly.** Include invariance of \(h_I\), global bucket coverage, the diagram encoding, and why comparing interval representatives of distinct diagram classes suffices.

**The remaining assumptions are material.**

I did not perform a complete independent unbounded-value rank-six enumeration. Outside the exact-comparison rerun ranges, retained-state and present-realization hash collisions remain unexcluded. Global final type-hash collision absence is also not certified. The full positive classification of 322,303 buckets was audited through its data coverage, implementation, summaries, and sampled independent comparisons, rather than independently rerun in its entirety.

The independent verification artifacts include `final-verification.json`, `manifest.result.json`, `reruns.result.json`, `numeric-membership.result.json`, and `all-splits.result.json`. The final verification script passed, including confirmation that the audited source copies still match the supplied sources.

No network or forbidden folders were accessed. Scratch files remained in the designated working folder. Priority lowering and process inspection were blocked by the environment; no alternative mechanism was used. The longest independent checking invocation took approximately 541 seconds. The largest recorded per-process RSS was approximately 2.59 GB; aggregate RSS was not independently measured.

**Final claim verdict: GAP in the submitted proof package.** The repaired mathematical reductions and comparison method are sound, and the completed checks support the reported **14,892,232 types and 13,602,917 interval/diagram classes**. Acceptance still requires the specified corrections and an explicit statement—or removal by exact computation—of the remaining collision and execution assumptions.