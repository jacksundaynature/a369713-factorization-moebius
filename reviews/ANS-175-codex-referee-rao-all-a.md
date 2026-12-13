> **Editorial note (2026-12-13).** First referee report (OpenAI Codex) on the all-a claim of ANS-171 §7, published as written. Verdict at that time: NOT ESTABLISHED (no counterexample); the gaps it lists were addressed in the revised ANS-171 and re-examined in ANS-176 and ANS-181. No human has checked the author's work or this report; no novelty is claimed and no systematic literature search was made. File links inside the report point to the working folders of the session; the programs are in `scripts/rao-all-a/` (author) and `scripts/rao-all-a-referee/` (referee), the type table in `data/rao_types/`.

# Referee report: REQ-175

All references to `NOTES.md` below refer to `research/claude/REQ-171/NOTES.md`. Programs and logs produced for this review are in `research/codex/REQ-175`.

**Overall verdict: NOT ESTABLISHED for every \(a\).** The entire supplied type table passes my independent checker, and the requested tests beyond \(a=32\) found no counterexample. The remaining issue is the universal connection between the mathematical posets and the supplied symbolic signatures and transitions. This review does not certify that connection.

## 1. Paper proofs, line by line

The mathematical arguments below are distinguished from finite computational checks. The paper-reading phase was not strictly blind: initial extracts of definitions and statements also exposed portions of the author's proofs. The implementation in Section 2 was nevertheless written without reading or importing the prohibited programs.

### Lemma M — CORRECT

**Reference:** lines 222–233.

The rank argument at line 224 is correct after making the flag bookkeeping explicit. Write
\[
e=\sum r(y)-\sum r(x),\qquad b=\#B(x)-\#B(y).
\]
A witness surjection gives \(e,b\ge0\), and
\[
\operatorname{rk}(y)-\operatorname{rk}(x)=e+b+f_y-f_x.
\]
If the flag disappears, \(e\ge2\), so the difference is positive. In the other cases it is nonnegative, with equality possible only when the flags agree, the grouping is bijective, and every red inequality is an equality. Then \(x=y\).

The move argument is also sound:

- **Line 228:** merging blocks with the same target preserves the witness. The only new forbidden block is \((0,3)\). Adding a red to the pair block repairs this, except when the disappearing flag must be absorbed there; absorption repairs that case.
- **Lines 229–230:** forming or absorbing the flag preserves comparability with \(y\) and satisfies the support restrictions.
- **Line 231:** with equal flags, increasing a zero singleton block can fail only by creating a second \((1,1)\). Under the sorted matching, the existing singleton of red count \(1\) must then have positive spare and can be increased instead.
- **Line 233:** once \(z\le y\), weight monotonicity supplies the required inventory bound.

Each move raises rank by one. Thus rank strictness and the existence of an intervening move prove both gradedness and the asserted description of covers.

### Lemma U — CORRECT, with two wording clarifications

**Reference:** lines 239–264.

The candidate family is cofinal among common upper bounds, including arbitrarily distant role-swap bounds. Its construction must include **every permitted choice** of the retained \(1\) in line 249.

Here is a complete version of the argument.

Given \(u,v\le y\), label the target blocks by those of \(y\), and choose witness surjections for both inequalities. Retain a source flag when the target flag is present; otherwise choose a target block with spare at least two. The resulting coordinatewise lower bound \(l\) satisfies \(l_j\le r_j(y)\).

For target shape \(U\), raising zero to one remains below \(y\). For shape \(J\), no correction is needed. For shape \(D\), let
\[
I=\{j:l_j=1\}.
\]
If \(|I|\le1\), \(l\) is already valid. Otherwise:

- if some \(j\in I\) satisfies \(r_j(y)=1\), retain that index;
- if no such index exists, retain any index in \(I\).

All other indices in \(I\) have target value at least two, so raising them to two remains below \(y\). The resulting candidate has \(y\)'s shape and flag, is valid, and has weight at most \(w(y)\le a\).

Two textual corrections are appropriate:

1. At **line 259**, comparability from \(u\) and \(v\) uses the selected surjections, not generally an “identity grouping.”
2. At **line 262**, the retained index should be chosen as above. The unique coordinate where \(y\) equals one might have \(l_j=0\), so it need not belong to the set of entries being corrected.

These corrections complete the stated proof. No bound on rank distance is needed: all blue-count-preserving surjections, including role swaps, are included.

### Corollary U′ — ERROR as printed; completely repairable

**Reference:** lines 266–268.

The printed definition is
\[
F_j=\{z\mathrel{\lessdot}a_j:z>a_i\text{ for some }i<j\}.
\]
The covering relation is reversed. It must be
\[
\boxed{F_j=\{z:a_j\mathrel{\lessdot}z,\ a_i<z
                   \text{ for some }i<j\}.}
\]

The literal statement is false. In \(S_{1,3}\), take
\[
x=J(0,0),\quad a_1=J(1,0),\quad a_2=J(0,1).
\]
The interval \([x,U(1)]\) has length two. Its top covers both atoms, so axiom (ii) holds. But the printed \(F_2\) is empty: an element below \(a_2\) cannot be strictly above the equal-rank atom \(a_1\). The candidate \(U(1)\) therefore has no witness in that printed set.

With the corrected definition, the proof at line 268 is valid. By Lemma M, any cover of \(a_j\) lying above another atom also covers that atom, because their ranks differ by one.

### Lemma B — GAP in the quantifier wording; intended box statement is CORRECT

**Reference:** lines 306–324.

The representative must be allowed to have a **different inventory parameter \(a\)**. A fixed-\(a\) reading of line 306 is false.

For example, \(U(100)\in S_{100,3}\) has coarse type \(r_0=4\), \(s=0\), \(f=0\). No representative of that type in the stated \(U\)-box can remain in the same inventory \(a=100\): \(s=0\) would require \(r_0=100\), whereas the box requires \(r_0\le4\).

The needed statement is:

> Every type arising for some \(a\ge1\) has a representative in the stated box, possibly with a different value of \(a\).

For this interpretation, the reduction works:

- **Line 313:** reducing \(r_0>C_d\) preserves saturation of all three red-count forms.
- **Lines 314–316:** reducing \(s\) and the specified gaps preserves their individual truncated forms.
- **Lines 318–321:** the three cases preserve the truncated value of \(g+h-s\). When neither gap initially moves, decreasing the larger gap when necessary preserves the sum form and the individual saturated forms.
- **Line 323:** every affected red-count form remains saturated.
- **Line 324:** reducing a gap larger than \(s+C_s\) preserves all relevant saturated forms.

At line 319, the strict inequality claimed “before and after” can become equality after the decrement. The sufficient bound is that the resulting value remains at least \(C_s\); this does not affect the argument.

Membership is preserved because no affected red count crosses \(1\). The reductions terminate and give the stated box.

**Important distinction:** Lemma B proves completeness of a finite list of types. It does **not** prove that truncation preserves everything visible to the RAO axioms. That separate assertion is Lemma O.

### Lemma S — CORRECT for the specified oracle scheme

**Reference:** lines 342–346.

A truncated value determines a sound interval for its underlying form:
\[
[v,v],\qquad [C,\infty),\qquad\text{or}\qquad(-\infty,-C].
\]
Every exact linear identity expressing the queried form gives a containing interval by interval arithmetic. Intersecting such intervals remains sound. Nonnegativity forms supply additional sound constraints.

Consequently, an answer obtained only when the final interval determines the comparison is correct for every realization of the type.

This proves the mathematical oracle principle. It does not independently establish that `sym.py` implements the identities, constants, interval endpoints, and comparisons correctly.

### Lemma O — GAP: the universal implementation bridge remains unchecked

**Reference:** lines 338–350.

The symbolic-execution argument is valid **conditionally**: if every relevant branch is decided soundly, the concrete executions take the same branches, and the descriptor/Boolean signature is constant.

The unresolved steps are the assertions that:

- `gen.py` correctly implements the mathematical moves, order, candidate family, and signature;
- `sym.py` implements the sound oracle;
- all value-dependent operations affecting the output are covered by those comparisons;
- the stored signatures are the outputs of those sound executions.

Line 338 asserts the first connection; line 350 reports the completed computations. Neither is established merely by Lemma S or by inspecting the resulting data files.

The independent tests in Section 2 support the claim but do not prove constancy over every integer realization of every type. This is a repairable verification gap, requiring an audit or independent implementation of the universal symbolic step.

### Lemma T — GAP in the stated justification and universal transition bridge

**Reference:** lines 356–365.

The sentence at line 363,

> “Fine level suffices because every move changes every form by at most 2,”

does not cover shape-changing moves as written. For instance,
\[
D(0,0,10)\longrightarrow J(10,0)
\]
is a merge move. The first slot's red count changes from \(0\) to \(10\), not by at most two.

This does **not** refute Lemma T. It means that a correct justification needs separate cases:

- moves preserving the \(D\)-shape, with re-sorting and bounded changes;
- merges, where child red counts are nonnegative sums of parent counts;
- the correspondence between parent-relative cover descriptors and canonical child descriptors.

For sums, sufficiently large summands force saturation, while small summands are known exactly. Thus the merge issue looks repairable.

Section 3 independently checks child coarse types and target descriptor sets at all stored fine representatives. It does not establish the correctness of each translation for every realization of its fine type. The universal symbolic bridge therefore remains unchecked.

### Theorem 7.2 — CORRECT conditionally, after correcting Corollary U′

**Reference:** lines 375–387.

The induction is on the concrete nonnegative integer
\[
\ell(x)=s+f+\#B(x)-1.
\]
Every child is a cover, so Lemma M gives
\[
\ell(a_j)=\ell(x)-1.
\]
Cycles in the abstract table cause no circularity.

The base case at line 379 is correct. For length two, the top covers every atom and witnesses axiom (ii); any prescribed subset may be placed first.

For the inductive step:

- **Line 381:** (T1) supplies a permutation with precisely the required forced prefix.
- **Line 382:** (T2), interpreted through correct signatures, and corrected Corollary U′ give axiom (ii).
- **Line 383:** p3 computes the **entire** set
  \[
  F_j=\{z:a_j\lessdot z,\ \exists i<j,\ a_i<z\}.
  \]
  A correct descriptor translation transfers this exact set. (T3) supplies the child entry, and its (T1) places exactly \(F_j\) in its first \(|F_j|\) positions.

Thus the construction supplies the required prefix, not merely a subset of eligible atoms.

The lifting theorem is sound assuming the universal signature and transition claims and the certificate conditions.

### (T4): constancy of the root type — CORRECT

**Reference:** line 373.

At the root \(D(0,0,0)\), the flag is zero, all red counts and gaps vanish, and \(s=a\). Its coarse type is therefore
\[
\left(3,0,
(0,0,0,0,0,0,t,-t,-t,-t)\right),
\qquad t=\min(a,6).
\]
It is constant for \(a\ge6\). There are exactly six root types for \(a\ge1\). Checking \(a=1,\ldots,18\) is redundant but sufficient; all six root entries passed my checker.

## 2. Independent tests beyond \(a=32\)

**Program:** `independent_local.py`  
**Successful-run log:** `local_checks_cached.log`

I did not read or import `gen.py`, `sym.py`, `phaseA.py`, `phaseC.py`, or `phaseV.py`. I read part of the previous independent verifier from REQ-174, as permitted, but the new local implementation imports none of it.

The program independently implements:

- the order by enumerating blue-count-preserving surjections and testing red capacities and flag absorption;
- rank-one upper elements by enumerating target shapes and all red allocations of the required rank;
- the four moves, checked against that direct rank-one enumeration;
- Lemma U's candidates, including all flag destinations and support corrections;
- atom descriptors, p3, and both orientations of p4.

For the small exhaustive check, covers are additionally computed by transitive reduction of the complete order, without assuming rank adjacency.

### Descriptor specification limitation

Line 220 mentions a “fixed enumeration order” but does not specify it. The notes also do not fully specify the ordering of blocks in parent-relative elements.

For the independent test I explicitly chose:

- move order \(F,R,A,M\), with increasing slot indices;
- canonical slots at each child.

Thus the comparison is in a documented independent coordinate convention. It is not a byte-for-byte reconstruction of the author's parent-relative encoding from the notes alone. Section 3 separately checks the data encoding against concrete signatures using the stored translations.

### Exact command and results

Run from the working folder:

```sh
nice -n 15 python3 -u independent_local.py --small 8 --pairs 6000 --seed 175 > local_checks_cached.log 2>&1
```

**Outcome: exit code 0.**

| Check | Range or count | Outcome |
|---|---:|---|
| Exhaustive states | All states for \(1\le a\le8\): 461 | Covers agree |
| Exhaustive atom pairs | 2,650 | Candidate checks pass |
| Common upper bounds examined | 26,682 | Every one lies above a candidate |
| Same-coarse-type pairs with different \(a\) | 6,000 | No signature disagreement |
| Pairs whose type does not occur for \(a\le32\) | 3,000 | No disagreement |
| Distinct coarse types sampled | 3,396 | No disagreement |
| Distinct concrete states sampled | 9,714 | No disagreement |
| Largest inventory | \(a=120\) | Reached |
| Shape distribution of pairs | D: 5,833; J: 151; U: 16 | All pass |

The set of types occurring for \(a\le32\) was computed by independent enumeration. The random test excluded near-top states, whose specified signature is simply the terminal marker.

The successful run took **246.783 seconds** and reported maximum resident memory of **610,041,856 bytes**.

These are **finite numerical checks**, using exact integer and Boolean computations. They do not prove Lemma O universally.

An earlier uncached run, logged in `local_checks.log`, was interrupted with exit code 130 and is not counted as the completed test.

**Environment restrictions:** `nice` reported `setpriority: Operation not permitted`; the Python processes nevertheless ran and completed. A process-list command, `ps -Ao pid,etime,command`, was also denied and abandoned. No permission workaround or Lean run was used.

## 3. Independent re-check of the type table

**Programs:** `inspect_data.py`, `independent_table.py`  
**Logs:** `data_format.log`, `table_checks.log`

After completing Section 2, I read `type_export.py` for the file interface. I did not execute it or import any author module. The pickle reader permits only ordinary data and the necessary builtin set types.

### Commands

```sh
python3 inspect_data.py > data_format.log
```

```sh
nice -n 15 python3 -u independent_table.py --sample 0 --seed 175 --semantics 256 > table_checks.log 2>&1
```

Both completed with **exit code 0**. Here `--sample 0` means **check every entry**, which exceeds the requested sample of at least 5,000 entries.

### What the checker establishes

For every certificate entry, it independently checks:

- **(T1):** the order is a permutation of all supplied atom descriptors, and its first \(|F|\) entries are exactly \(F\);
- **(T2):** it constructs each complete forced child set from p3 and the preceding atoms, then checks every corresponding p4 vector for a witness;
- **(T3):** for every fine refinement, it translates that forced set and checks that the resulting child is terminal or is an entry of the table;
- **(T4):** all roots for \(a=1,\ldots,18\), representing all six possible root types.

It also independently enumerates both boxes, checks the supplied representatives, checks signature dimensions, and verifies the fine-to-coarse refinement assignments.

### Results

| Check | Count | Failures |
|---|---:|---:|
| Certificate entries: (T1), (T2), (T3) | **142,664** | **0** |
| Ordered atom-pair checks | 3,883,706 | 0 |
| p4 vectors checked | 40,954,571 | 0 |
| Entry/fine-refinement combinations | 491,036 | 0 |
| Child links, counting fine-refinement multiplicity | 3,849,918 | 0 |
| Distinct child links per entry and atom | **1,322,401** | **0** |
| Root inventories checked | 18 | 0 |
| Distinct root entries | 6 | 0 |

The distinct-child-link count agrees exactly with `NOTES.md`, line 394.

The run took **38.829 seconds** and reported maximum resident memory of **1,767,800,832 bytes**.

### Coverage and concrete checks

The independently enumerated boxes agree with the supplied type sets:

- **12,450** coarse types;
- **39,642** fine types.

At each level, two listed types arise only at \(a=0\): the zero-slack, unflagged states \(D(0,0,0)\) and \(J(0,0)\). Thus “realizable types” includes two extra types relative to the stated range \(a\ge1\). Both are terminal under the length test. This harmless over-inclusion does not compromise coverage for \(a\ge1\).

For all **38,908 nonterminal fine-type representatives**, the checker additionally recomputes the concrete parent atoms, child coarse types, and child descriptor sets. All **297,606 transition rows** pass these checks.

It also compares complete stored signatures against my independently computed concrete signatures for **261 distinct coarse types**: 256 randomly selected nonterminal types, together with every root type, removing overlap. These comparisons validate p3 and p4 after descriptor translation, including the ordered-pair indexing used by the checker.

These concrete checks concern the selected representatives. They do not certify the translations or signatures over every realization of a type.

### Artifact identification

The checked `cert_types.pkl` has SHA-256:

```text
4a3028d6d133629e6b331a3861d86a591b8dd6f5273edf5024341c7c9c1871f1
```

`table_checks.log` records SHA-256 hashes of all consumed type, signature, and transition files.

**Conclusion of this item:** the entire certificate satisfies (T1)–(T4) **relative to the supplied signatures and transitions**. This is stronger than the requested sampled table check.

## 4. Verdict and remaining obligations

**Theorem 7.1: NOT ESTABLISHED for every \(a\) by this review. No counterexample was found.**

The combinatorial lifting argument is sound, the printed covering-direction error has a complete repair, and the entire finite table passes an independent checker. What remains is a universal verification obligation: the stored signatures and transitions must describe every concrete realization of their types.

### Verified independently in this review

- Lemmas M and U, with the proof wording clarified above.
- The intended box-representative statement of Lemma B, allowing \(a\) to change.
- The abstract interval-oracle soundness argument of Lemma S.
- Corrected Corollary U′.
- The conditional lifting theorem, including strict decrease of concrete length and the exact forced-prefix requirement.
- Constancy of the root type for \(a\ge6\).
- The exhaustive and random finite tests reported in Section 2.
- All 142,664 table entries and all root types.
- Independent box coverage, representative transition checks, and the 261 concrete signature comparisons.

### Read or accepted as reported, but not reproduced

- The claim that Computation A finishes soundly on every coarse type.
- The analogous universal claim for Computation C.
- The author's end-to-end certificate checks for \(a=1,\ldots,32\).

The earlier REQ-174 result for \(a\le30\) was not rerun here.

### Remaining gaps

1. **Universal signatures:** audit or independently reproduce the symbolic computation establishing Lemma O for every realization of every coarse type.
2. **Universal transitions:** establish the corresponding assertion for Lemma T, including descriptor translation, with shape-changing merges treated explicitly.
3. **Textual corrections:** reverse the covering relation in Corollary U′ and state that Lemma B may change the inventory parameter. The mathematical repairs are supplied above.

The successful finite tests cannot replace obligations 1 and 2. Conversely, this review found no failure in the supplied table and no counterexample to the type abstraction or to Theorem 7.1.

This report is by **Codex, a different model from the Claude author**. **No human has checked either the author's proof or this report.** No assessment of novelty was made.