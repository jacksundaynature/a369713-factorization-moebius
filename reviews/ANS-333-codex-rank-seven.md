> Note added on publication (2026-12-23): `frozen333/` is a frozen copy of the package; it is published, with the correction asked for in Section 5, as `scripts/general-intervals/rank7/` (`PROOF7.md` there is `PROOF.md`; the working folder `r7/` is not published).

**Verdict: ACCEPT WITH LISTED CORRECTIONS.**

The package establishes Conjecture 9.39 in rank seven as a computer-assisted theorem, subject to the dependencies stated below. I found no error affecting rank seven. One correction is required: the unrestricted rank parameter in the implementation claim must be limited to the ranks supported by this program.

**1. Referee findings**

References to `PROOF7.md`, `enumD.cpp` and `core.h` concern `frozen333/`.

| Statement | Verdict | Findings |
|---|---|---|
| Lemma A | **CORRECT** | `PROOF7.md:18–26`. Both protection witnesses are intrinsic to the interval. An interval isomorphism transports protected and unprotected Δ elements. If every Δ element were protected, Theorems 9.51 and 9.49 would give a diagram isomorphism. |
| Lemma B | **CORRECT, computer-assisted** | `PROOF7.md:30–48`. The stated criterion agrees with ANS-332’s exact local classification. I reran that independent symbolic certificate successfully. |
| Lemma C | **CORRECT** | `PROOF7.md:50–55`. Any merger involving either distinguished output would provide a forbidden attachment below \(y\). Thus these outputs remain singleton parts in every partition of \(t\) producing \(y\). |
| Lemma E | **CORRECT** | `PROOF7.md:69–88`. Compatibility transfers every family and sum equality to the target. A violation of U1, U2 or U3 would therefore violate the corresponding condition at the chosen target point. |
| Lemma F | **CORRECT** | `PROOF7.md:90–95`. Lemma C supplies the required residual partition. Sorting multiplicities and ordering \(x,e\) lose no presentation. |
| Lemma G | **CORRECT** | `PROOF7.md:97–102`. Exact key equality transports the relation space and complete realization set. Orbit reductions transport the target and its distinguished Δ element together. |
| Theorem D | **CORRECT for ranks 5–7; scope correction required** | `PROOF7.md:104–112`. The completeness argument works for rank seven. The actual implementation does not support arbitrary \(r\ge5\); see Section 5 below. |

For Lemma C, writing \(N=|W_0|\) and \(h=|y_0|\) gives
\[
N-h=r-3,\qquad 1\le h\le N/2.
\]
Consequently
\[
r-2\le N\le2r-6,
\qquad
\boxed{r+3\le |W|\le2r-1}.
\]
This establishes the four relevant input sizes \(10,11,12,13\) in rank seven.

The pruning argument requires the distinction already made at `PROOF7.md:65–67`: **absence of a free Δ element is not a globally monotone pruning condition.** A discarded state can have wanted descendants.

Nevertheless, no target type is lost. Fix one unprotected element \(t\) in the target. The start state contains its relation and both representatives. Along the compatible path, these persist, while any forbidden group or merger would also occur at the target. Thus every state on this path passes both pruning stages.

Three details are essential and are handled correctly:

- **Key identification:** a representative already entered into `seen` cannot eliminate a good state through subsequent rejection. Lemma G transports goodness to that representative, and Lemma E makes rejection impossible.
- **Minimal children:** replacing \(Z\) by \(V<Z_1\subseteq Z\) preserves compatibility. The original relation and representatives remain present because \(V\subseteq Z_1\).
- **Several Δ elements:** the proof follows one chosen element, transported under each renaming. Other Δ elements need not remain free. The program’s existential test is sufficient.

**2. Inspection of `cands` and `hasfree`**

**CORRECT for the stated rank-seven use.**

At `enumD.cpp:18–20`, `cands` checks:

1. three occurrences of \(c\);
2. distinct colours \(c,x,e\), with each unordered pair \(x,e\) considered once;
3. \(x+e=2c\);
4. \(2c,3c\in y\);
5. absence of \(c^2xe\) from \(M\);
6. presence in \(M\) of the four groups needed by the two core representatives.

This is an early necessary-condition screen. Membership of the complete representatives in \(D\) is subsequently checked at lines 23–24.

The rank-four scan at lines 26–29 implements the remaining exclusions:

| Residual content beyond \(c^3xe\) | Test |
|---|---|
| Empty | The joint merger into one group |
| One entry \(w\) | Attachments with output sums \(\{2c+w,3c\}\) or \(\{3c+w,2c\}\) |
| Two entries \(u,v\) | The forbidden residual merger with \(u+v=2c\) and \(uv\ne cc\) |

Content uniqueness and the cover classification make these tests exhaustive. The comparisons sort both lists of sums; the previously reported F3 ordering defect is absent.

The frozen `enumD.cpp` and `core.h` are byte-identical to their counterparts used in `r7/`. Comparison with the reviewed rank-six release confirms that the changes are the starts, the two pruning stages and their diagnostics; the transition machinery is unchanged.

**3. Independent computations — numerical evidence**

All checks below were performed locally on 23 December 2026 JST. No network was used.

**Local classification.** Rerunning the ANS-332 symbolic certificate produced:

- 18 feasible cases;
- 1,737 excluded additional-realization systems;
- 4 excluded additional-fibre systems;
- all exact checks passed.

This supports Lemma B through the independent symbolic route. I did not separately reconstruct the entire catalogue of 473 rank-four types.

**Rank-five/six reproduction.** I reproduced the substantive commands of `check56.sh`, adjusting paths so that all outputs stayed in the designated working folder.

| Rank | Recomputed types | Reference types | Missing | Extra |
|---|---:|---:|---:|---:|
| 5 | 224 | 224 | 0 | 0 |
| 6 | 16,663 | 16,663 | 0 | 0 |

State counts are not the comparison criterion: processing order can change them while preserving the type set.

**Rank-seven stratified sample.** Using seed `333`, I selected five states from every nonempty \((|W|,d)\) stratum, taking all four states in \((10,3)\).

| \(|W|\) | Nonempty \(d\) values | States checked |
|---|---|---:|
| 10 | 3–8 | 29 |
| 11 | 3–9 | 35 |
| 12 | 3–10 | 40 |
| 13 | 3–11 | 45 |
| Total | 30 strata | 149 |

The definition-based ANS-327 routines recomputed realizations, families, fibres, source covers and interval covers using exact rational kernel coordinates. All agreed with the C++ reconstruction. All seven saved record fields also agreed with `records.txt`.

The sample contained **160 Δ elements**, including **159 unprotected elements**, in intervals with **35–1,912 elements**. Eleven sampled states had two Δ elements. Actual protection, determined by the group witness and comparison of every rank-four cover with \(C_1,\ldots,C_5\), agreed with U1–U3 throughout.

A separate test generated 200 reduced sum-free presentations across all five residual class-size patterns. These included **157 presentations having only protected Δ elements** and **43 having an unprotected element**. Every `cands` list and every `hasfree` decision agreed with the independent computation.

**Exhaustive bounded search.** I independently enumerated all possible core presentations with input values in \(\{1,\ldots,6\}\), using every residual partition shape allowed by Lemma C. The search did not use `enumD`.

| Quantity | Result |
|---|---:|
| Reduced sum-free pointed presentations | 7,360 |
| Unprotected pointed presentations | 3,792 |
| Distinct pairs \((W,y)\) with an unprotected point | 3,783 |
| Distinct types | 1,830 |
| Rank-four covers checked by the definition | 11,797 |
| Types missing from `out7/types.txt` | **0** |

The distinct-pair counts for \(|W|=10,11,12,13\) were respectively **19, 295, 1,170, 2,299**.

Accepted pairs were checked against the definition of protection. Their types were constructed independently; the supplied canonical serialization was used to express those types in the catalogue’s hash format. This is a bounded completeness check, not a replacement for Theorem D.

**4. Output audit and the eleven split buckets**

**NUMERICAL — `summary.md` follows from the supplied outputs.**

I recounted all states and type records, checked every reported \((|W|,d)\) type count, and obtained:

| \(|W|\) | States | Types |
|---|---:|---:|
| 10 | 26,114 | 26,114 |
| 11 | 755,295 | 755,133 |
| 12 | 2,945,206 | 2,913,347 |
| 13 | 3,259,597 | 3,053,174 |
| Total | **6,986,212** | **6,747,768** |

The remaining totals agree:

| Quantity | Recount |
|---|---:|
| Distinct \(h_I\) values | 4,013,265 |
| Buckets containing at least two types | 821,612 |
| Types in those buckets | 3,556,115 |
| Diagram classes within those buckets | 821,623 |
| Buckets splitting into two diagram classes | 11 |
| Reported counterexamples | 0 |

I reconstructed every comparison bucket’s membership from `types.txt`. All **3,556,115** comparison representatives occurred exactly once, in the expected groups. Their source-line SHA-256 digests agreed with the reconstructed references. All final enumeration stacks were empty.

Both published summary digests agree:

```text
Sorted type hashes:
7912ef6e3f5d81cd4b1710355512882f459da4b954be59c6fec7c76e7d26532d

Sorted distinct hI values:
76fdf3fd06941fb7058911b082406b46e524abec6c9cadf08be0a5fc414cdc6e
```

For all eleven split buckets, I rebuilt both representatives with the independent definition-based implementation and ran exact graph-isomorphism tests.

| Lines in `cmp/reps.txt` | \(|I|\), both representatives | \(|D|\), both representatives | Intervals isomorphic? |
|---|---:|---:|---|
| 1888528, 1888529 | 736 | 866 | No |
| 1891172, 1891173 | 926 | 1,036 | No |
| 1891364, 1891365 | 916 | 1,076 | No |
| 1898952, 1898953 | 966 | 1,160 | No |
| 2679980, 2679981 | 856 | 1,016 | No |
| 2698026, 2698027 | 986 | 1,096 | No |
| 2698716, 2698717 | 781 | 836 | No |
| 2698718, 2698719 | 1,081 | 1,224 | No |
| 2703750, 2703751 | 930 | 988 | No |
| 2704320, 2704321 | 916 | 1,076 | No |
| 2787134, 2787135 | 804 | 928 | No |

The diagrams were also non-isomorphic in every row. Thus none of the eleven splits is a counterexample.

The class count is therefore
\[
4,013,265-821,612+821,623
=\boxed{4,013,276}.
\]
This counts the interval and diagram classes **among the enumerated types with an unprotected Δ element**, not among all rank-seven types.

**5. Required correction: scope of the implementation claim**

`PROOF7.md:4` permits arbitrary \(r\ge5\), while Theorem D at line 104 refers to the actual program’s output. That unrestricted implementation assertion exceeds the program’s capacity.

For example, let
\[
W=\{1,3,3,3,5\}\uplus\{20^j:1\le j\le10\},
\]
\[
y=\{6,9\}\uplus
\{20^{2j-1}+20^{2j}:1\le j\le5\}.
\]
Base-20 digit separation freezes the five residual pairs. The interval is
\(\Delta\times B_5\), and its distinguished Δ element is unprotected. This pair has rank eight, \(n=15\), and \(d=13\). The program defaults to \(d\le12\), uses twelve-coordinate rows, and has additional fixed-size limits.

An independent calculation confirmed the example’s 352 interval elements, two realizations and five \(C_1\) covers. This affects only the unrestricted scope, not rank seven.

Replace the rank clause at `PROOF7.md:4` with:

> “For claims about the supplied implementation and its output, \(r\in\{5,6,7\}\). The rank-seven conclusion uses \(r=7\).”

Replace Theorem D at `PROOF7.md:104` with:

> **Theorem D.** For \(r\in\{5,6,7\}\), suppose the supplied program is run to completion for every \(r+3\le n\le2r-1\) and every \(3\le d\le n-2\). Then every type of rank \(r\) with a free element of type Delta occurs in the combined output.

No algorithmic change or further computation is needed for the rank-seven conclusion.

**6. Exact dependencies and limits of acceptance**

**PROVED, conditional on the established mathematical prerequisites and the computational executions:** Lemmas A–C and the corrected Theorem D reduce rank-seven Conjecture 9.39 to the comparisons performed.

Acceptance depends on:

1. The structural description of Δ presentations, content uniqueness and reduction of lower intervals.
2. The intrinsic protection witnesses of Theorem 9.51 and the lifting theorem, Theorem 9.49, including their existing computer-assisted prerequisites.
3. The rank-four exceptional-class classification used in the protection criterion.
4. The reviewed enumeration argument: compatibility, exact key identification, orbit reduction, minimal-child replacement and complete processing.
5. Correct execution of enumeration and postprocessing, including full canonical-form checks for equal type hashes and the supplied diagram comparisons.
6. The compiler, runtime, arithmetic checks, hardware and faithful preservation of the output files.

I did **not** rerun the complete rank-seven enumeration, every duplicate canonical-form comparison, or every diagram-isomorphism comparison. Those executions remain supported by source inspection, completion evidence, the complete bookkeeping audit and the independent checks above.

The conclusion requires **no bound on numerical values**, **no assumption that lookup hashes are collision-free**, and **no additional mathematical conjecture**. Rank-five/six reproduction and the bounded rank-seven search are regression evidence rather than logical substitutes for completeness.

With the scope correction, the package establishes **Conjecture 9.39 in rank seven as a computer-assisted theorem**. The general conjecture remains unresolved by this work.