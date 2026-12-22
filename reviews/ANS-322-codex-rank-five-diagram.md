# REQ-322: Independent computation and referee report

**The counts and Conjecture 9.39 in rank five are CORRECT as computer-assisted results.** The completeness argument is repairable without changing the algorithm. However, the assertion that changing the base realization leaves the successor states unchanged is **WRONG** literally; an explicit counterexample is given below.

No additional stale-state defect was found.

## 1. Part A: blind computation

I completed and recorded Part A before opening any file in `R5DIAG`. I did not read `RESUME.md`, use the `REQ-279` catalogues, or access the network.

My independent program enumerates rational relation spaces without bounding the values. It tests positivity by exact Fourier–Motzkin elimination and identifies types under arbitrary renaming of colors, ignoring numerical order.

### Numerical results

For rank five, the entries count the collected subset; they are lower bounds for the complete enumeration.

| Rank | \(|W|\) | Types collected | Interval classes | Diagram classes | Enumeration complete? |
|---:|---:|---:|---:|---:|:---|
| 3 | 4 | 5 | 5 | 5 | Yes |
| 3 | 5 | 21 | 10 | 10 | Yes |
| 3 | 6 | 26 | 4 | 4 | Yes |
| 4 | 5 | 15 | 15 | 15 | Yes |
| 4 | 6 | 111 | 83 | 83 | Yes |
| 4 | 7 | 208 | 64 | 64 | Yes |
| 4 | 8 | 139 | 13 | 13 | Yes |
| 5 | 6 | 776 | 776 | 776 | No: 570-second limit |
| 5 | 7 | 954 | 877 | 877 | No: 570-second limit |
| 5 | 8 | 2388 | 1526 | 1526 | No: 570-second limit |
| 5 | 9 | 1877 | 550 | 550 | No: 570-second limit |
| 5 | 10 | 808 | 69 | 69 | No: 570-second limit |

Taking unions across sizes gives:

| Rank | Types collected | Interval classes | Diagram classes |
|---:|---:|---:|---:|
| 3 | 52 | 15 | 15 |
| 4 | 473 | 163 | 163 |
| 5, incomplete | 6803 | 3751 | 3751 |

Class counts in different rows overlap and must not be added.

Every interval class in the collected set had one diagram class, including comparisons across different sizes. All **7328 collected types** were given exact positive integer witnesses, checked against all submultiset sums of their respective \(W\).

Thus Part A independently settles ranks three and four, but **does not by itself decide rank five**.

The frozen record and hashes are in `part-a-frozen.md` and `part-a-counts-frozen.json`.

## 2. Part B: reproduced results and set comparisons

### Complete rank-five results

I recompiled `enum.cpp` with undefined-behavior sanitization and nonrecovering diagnostics. All five enumerations completed without sanitizer errors or fatal arithmetic guards.

I then reconstructed every output state using independent code: exact generic positive scalar values, multiset partitions, realizations, downward closures, and fibres.

| \(|W|\) | Enumerated states | Distinct types | Interval classes | Diagram classes |
|---:|---:|---:|---:|---:|
| 6 | 1216 | 1216 | 1216 | 1216 |
| 7 | 2499 | 2499 | 2395 | 2395 |
| 8 | 3968 | 3968 | 2650 | 2650 |
| 9 | 6061 | 5913 | 1786 | 1786 |
| 10 | 2606 | 2330 | 231 | 231 |
| **Union** | **16350** | **15926** | **8231** | **8231** |

The reconstructed type sets equal the supplied type sets, not merely their cardinalities. The diagram construction was also compared with the independent construction for every distinct type.

The full diagram test reproduced:

- 14777 types that are not value-injective;
- 8229 interval-invariant buckets;
- two buckets containing two diagram classes each;
- 8231 interval classes and 8231 diagram classes;
- zero counterexamples.

I independently checked the two exceptional buckets with my own exhaustive isomorphism routine. Their interval graphs have respectively 195 and 166 vertices. Each pair has the same refinement invariant but is **non-isomorphic**.

### Comparison with blind Part A

| Rank and size | Blind types absent from supplied set | Supplied types absent from blind set |
|:---|---:|---:|
| Rank 3, every size | 0 | 0 |
| Rank 4, every size | 0 | 0 |
| Rank 5, \(n=6\) | 0 | 440 |
| Rank 5, \(n=7\) | 0 | 1545 |
| Rank 5, \(n=8\) | 0 | 1580 |
| Rank 5, \(n=9\) | 0 | 4036 |
| Rank 5, \(n=10\) | 0 | 1522 |

The rank-five differences reflect the explicitly incomplete blind enumeration.

## 3. Verdicts on the proof and implementation

| Claim or step | Verdict | Reason |
|:---|:---|:---|
| The type determines the diagram, `PROOF.md:5–8` | **CORRECT** | Multiplicities and realizations determine \(D\); the listed fibres and top fibre determine the quotient map and order. |
| Generic admissible relation spaces, `PROOF.md:10–14` | **CORRECT** | A positive rational point can avoid finitely many proper hyperplanes. |
| Reduction from vector values, `PROOF.md:21–24` | **CORRECT** | See the argument below. |
| Cancellation of common groups, `PROOF.md:18–19`, `enum.cpp:157–159` | **CORRECT** | Multiset cancellation preserves equality of the remaining multisets of sums. |
| Pruning by `badvec`, `enum.cpp:147,161` | **CORRECT** | The rejected equations contradict positivity, distinct colors, or sum-freeness. |
| Step (b) only for families currently in \(D\), `enum.cpp:168–170` | **CORRECT** | Missing realizations can be added first; then all target families are present. |
| “Same successors, whichever member of \(R\) is the base,” `PROOF.md:29–30` | **WRONG** literally | Counterexample in Section 4. |
| Deduplication by canonical \((V,\min R)\), `enum.cpp:131–151` | **CORRECT for type completeness** | The weaker target-continuation argument below suffices. |
| Completeness theorem | **CORRECT with the replacement justification below** | Exact equality of successor-state sets is unnecessary. |
| Reported type counts | **CORRECT** | Reproduced and independently reconstructed as sets. |
| Conjecture 9.39 in rank five | **CORRECT, computer-assisted** | Complete type coverage and the verified diagram comparisons give the conclusion. |

### Proved: reduction and completeness

A reduced sum-free pair has no singleton class in any realization. Otherwise its value belongs to \(W\), while reduction expresses that same value as a non-singleton group sum, contradicting sum-freeness. Consequently,
\[
r+1\le |W|\le 2r.
\]
Thus sizes \(6,\ldots,10\) cover rank five.

For vector values \(x_i\), let
\[
K=\{\delta\in\mathbb Q^d:\ \sum_i\delta_i x_i=0\}.
\]
Summing the coordinates of each nonzero \(x_i\) gives a strictly positive vector in \(K^\perp\). Every relevant unequal pair of sums defines a proper hyperplane in \(K^\perp\). A positive rational point avoiding these finitely many hyperplanes, scaled to integers, preserves the type. This proves the scalar reduction without a value bound.

For completeness after deduplication, fix a target type and its relation space \(K\). Maintain a retained state with \(V\subseteq K\), transporting the target by a color renaming when necessary.

- Every realization and coincidence forced by \(V\) occurs in the target.
- If a target realization is missing, match it to the **current** base realization using target-equal sums. Cancellation leaves equations in \(K\), and at least one is new.
- Once all target realizations are present, their downward closure is present. Any missing target proper coincidence can therefore be added by step (b).
- These extensions remain admissible and strictly increase dimension.

If a state is deduplicated, the retained representative has an isomorphic relation space and realization set. The same argument restarts from whichever realization it stores as base.

This proves target-type reachability. It does **not** require identical one-step successor sets.

### Proved: `badvec`

For a matched pair of distinct groups, cancel their common colors and write the equation as
\[
\sigma(P)=\sigma(Q)
\]
with disjoint residual contents.

If either side is empty, positivity is impossible. If both sides are singletons, two colors coincide. If one side is a singleton and the other has at least two entries, the latter is a subgroup of a class that is present—or becomes present in step (a)—and violates sum-freeness.

Hence rejecting positive or negative coefficient sum below two is sound. After common-group cancellation, a one-group residual family cannot occur between distinct families of equal content, which also justifies `a.size()<2`.

## 4. Counterexample to the successor-state assertion

`PROOF.md:29–30` says:

> “States with the same V and the same set R have the same successors, whichever member of R is the base.”

Here is a rank-five counterexample, with nine distinct colors \(a,\ldots,i\). Let \(V\) be defined by
\[
\begin{aligned}
a&=-e-f+2g+2h+i,\\
b&=2e+f-2g-h-i,\\
c&=e+f-g-h,\\
d&=-e+g+h+i.
\end{aligned}
\]
Its generic realization set is
\[
\begin{aligned}
E_0&=\{ab,cd,ef,ghi\},\\
E_1&=\{ab,de,cgh,fi\},\\
E_2&=\{ac,bdg,eh,fi\}.
\end{aligned}
\]

Put
\[
Y=e+h-f-i,\qquad
Z=2e+2f-3g-2h-2i,
\]
and
\[
U=V+\langle Y,Z\rangle.
\]
The new realization is
\[
H=\{agi,bf,cd,eh\}.
\]

From base \(E_1\), the matching
\[
ab\leftrightarrow cd,\quad
fi\leftrightarrow eh,\quad
de\leftrightarrow bf,\quad
cgh\leftrightarrow agi
\]
adjoins \(Y\) and \(Z\), producing \(U\) in one step.

From base \(E_0\), the common group \(cd\) is cancelled. The matching consistent with \(U\) then adjoins only \(Z\), producing the smaller space \(V+\langle Z\rangle\).

Exact enumeration of all eligible steps, including proper-family steps, gives **9 versus 10 successor classes even after color renaming**. The independent Python check also finds no direct proper-family extension from \(V\) to \(U\).

These are admissible spaces. For example, \(U\) has the positive distinct scalar witness
\[
(a,b,c,d,e,f,g,h,i)
=(102,10001,10002,101,10003,103,4,100,10000).
\]

Crucially, \(U\) and \(V+\langle Z\rangle\) give the **same type**. The additional successor state is redundant for the type search. Thus this disproves the sentence, not the reported counts or the repaired completeness theorem.

Reproducers are `dedup_witness.py` and `dedup_canonical_probe.cpp`.

## 5. Arithmetic, state management, canonical forms, and isomorphism

### Arithmetic and kernel packing — CORRECT in the audited range

In `enum.cpp:79–86`, each packed coordinate has
\[
n|v_j|<500000<B/2 \quad(B=2^{20}),
\]
or
\[
n|v_j|<500<B/2 \quad(B=1024).
\]
Differences between submultisets of \(W\) have coordinatewise bounds given by the multiplicities and total absolute coefficient sum at most \(n\). The highest nonzero packed digit therefore dominates all lower digits. Packing introduces no false equality.

For \(n\le10\), the corresponding packed magnitudes fit signed 128-bit arithmetic. The completed sanitizer runs also covered unchecked intermediate arithmetic, including the kernel LCM calculations; no overflow was reported.

### Simplex — CORRECT

`enum.cpp:47–78` implements Phase I for \(x=\mathbf1+y\), \(y\ge0\). Its row scales remain positive, reduced costs and ratio comparisons are exact, and the entering/leaving choices follow Bland’s rule. Deleting an artificial variable after it leaves does not remove any desired solution, since all artificials are zero in such a solution.

As an additional numerical check, I compared every 97th simplex call in the \(n=9,10\) runs against independent exact Fourier–Motzkin elimination:

- 7979 sampled calls;
- 7794 distinct systems;
- 5705 feasible and 2274 infeasible answers;
- zero disagreements.

This was a sample, not an independent comparison of every simplex call.

### Shared state — no additional defect found

The save/restore of `C.val` in `enum.cpp:151` protects the caller’s subsequent sum comparisons. The other relevant mutable structures belong to their local context or state.

A sanitized rank-five \(n=9\) run with four threads produced exactly the same set of 6061 output records as the single-thread run.

### Canonical forms and `iso` — CORRECT for the completed computations

The canonical keys contain exact data at their leaves. Hash collisions cannot merge different types or different encoded states merely by giving equal refinement hashes.

For `diag.py:53–75`, an isomorphism compatible with the current colors always has its corresponding branch explored. At a discrete leaf, the returned bijection is checked against the labeled arcs. Equal vertex and arc counts make this an exact graph-isomorphism check.

The diagram graph correctly encodes \(D\) and \(q\). Quotient vertices and source vertices are distinguished by the directed label-2 edges, and the interval order is recovered from images of source covers. Omitting separate interval-cover edges is therefore sound.

The two negative decisions needed in the ambiguous buckets were independently reproduced.

## 6. Required changes

1. **Replace `PROOF.md:29–31`.** Remove the false assertion of identical successor states. Use the target-continuation proof in Section 3. No enumeration change is required.

2. **Add the implementation-pruning arguments to `PROOF.md`.** Explicitly justify `badvec`, the `a.size()<2` return, the absence of singleton top classes, and why step (b) needs only families currently present.

3. **Document the arithmetic range and packing argument.** Include the digit bounds and successful sanitizer checks. Add explicit checked arithmetic to kernel LCM intermediates, or state clearly that the arithmetic audit concerns \(r\le5,\ n\le10\).

4. **Replace `Pool(12)` at `diag.py:89` with a configurable bounded worker count.** Its default exceeds this request’s process limit. My diagram reruns used four workers.

## 7. What was not checked

- A complete **blind** rank-five enumeration: all five Part A jobs reached their time limits.
- The historical ordered-catalogue comparisons in `RESULTS.md:5`; I reviewed `compare.py` but did not read those catalogues.
- Ranks above five, or arbitrary larger inputs to `enum.cpp`.
- Every simplex call by a second feasibility algorithm.
- Lean formalization or a purely hand-derived count.
- Peak RSS independently: priority changes, process inspection, and memory-limit setup were unavailable in this environment. I did not work around those restrictions.

The final artifact checks passed in `final_verify.py`. No requested answer file was written manually.