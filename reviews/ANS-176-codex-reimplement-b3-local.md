> **Editorial note (2026-12-13).** Second referee report (OpenAI Codex), published as written: independent re-implementation of the local step and check of all 142,664 table entries. Verdict at that time: NOT ESTABLISHED, with one remaining universal gap, addressed in ANS-181. No human has checked the author's work or this report; no novelty is claimed and no systematic literature search was made. File links inside the report point to the working folders of the session; the programs are in `scripts/rao-all-a/` (author) and `scripts/rao-all-a-referee/` (referee), the type table in `data/rao_types/`.

# REQ-176 — Independent reimplementation of the \(b=3\) local step

**Result:** All **142,664 certificate entries** were checked. There were **zero signature mismatches, zero transition mismatches, zero axiom (ii) failures, and zero child-closure failures** in the concrete checks described below.

**Verdict on Theorem 7.1: NOT ESTABLISHED for all \(a\).** The remaining universal gap is the coarse-type invariance of \(p3,p4\) in Lemma O. The revised Lemma T can be repaired completely; the necessary corrections and a complete argument appear in Section 4.

All programs and output files are in `research/codex/REQ-176`. References to `NOTES.md` mean the current `research/claude/REQ-171/NOTES.md`. Verification finished at **2026-12-13 12:37:41 JST**, read using `TZ=Asia/Tokyo date`.

## 1. Independent implementation and specification readings

I wrote the implementation without reading or importing any of the prohibited programs:

`gen.py`, `sym.py`, `local.py`, `phaseA.py`, `phaseC.py`, `phaseV.py`, `indep.py`, or `test_indep.py`.

No author Python source was used. The implementation used §7 and the supplied data files. Pickles were loaded through an unpickler that rejects class/global loading. No Lean or outward writes were performed.

The implementation was source-code independent. The paper rereading was not fully blind: the initial §7 extract exposed the author's arguments before I completed my own case derivation.

The principal programs are:

| Program | Purpose |
|---|---|
| `local_math.py` | Elements, support, moves, order, Lemma-U candidates, types, signatures, and child translations |
| `audit.py` | Independent box enumeration, realization construction, data comparisons, and certificate checks |
| `classify_realizations.py` | Exact rational certificates explaining which types cannot have far realizations |
| `test_local_math.py` | Small-poset and targeted behavioral tests |
| `mutation_checks.py` | Deliberately omit flag-absorption destinations and verify detection |
| `coverage_counts.py` | Count distinct selected states without double-counting singleton realizations |
| `run_fine_batches.py` | Run four bounded fine-type batches |
| `summarize.py` | Verify exhaustive batch coverage, aggregate results, and check input hashes |

The mathematical operations were implemented directly:

- The order enumerates all blue-count-preserving surjections and checks red inequalities and the disappearing-flag condition.
- Moves follow the specified generation order, retaining the first valid occurrence of each concrete element.
- Candidates enumerate all target shapes, surjections, target flags, and permitted flag destinations, followed by the prescribed support repairs.
- Child translations match concrete covers against independently generated child-own atoms.

The conventions requiring an explicit reading were:

1. **“Own-coordinate descriptor.”** A certificate entry's descriptors refer to moves from that entry's state in its canonical slots. In contrast, `p2` describes moves on the retained parent-relative representation. Translation to child-own descriptors is a separate operation.
2. **Candidate ordering.** No candidate enumeration order is required: `p4` is a set of Boolean vectors, serialized as a sorted tuple of distinct vectors. Duplicate concrete candidates were therefore removed.
3. **Flags when the target also has a flag.** I included both retention and every block-absorption destination allowed by §7.2.
4. **Near-top data.** I compared the prescribed `near_top` sentinel. Stored near-top records do not supply full signatures or transition tuples.

There is no unresolved specification ambiguity affecting these computations.

**NUMERICAL validation.** The final seven tests passed. The exhaustive test covers every element for \(a=1,\ldots,5\), compares generated moves with covers obtained from the order, and checks candidate validity and cofinality against every common upper bound of every distinct atom pair.

The intentional candidate mutation was detected at
\[
a=2,\quad x=J(0,0),\quad
u=J(0,0)^+,\quad v=J(1,0),\quad y=U(2).
\]
Omitting absorption destinations loses the required candidate coverage. Restoring the implementation makes the control test pass.

A separate code review found no remaining implementation defect after data-integrity guards were added.

## 2. Exhaustive type coverage, realizations, and signature comparisons

### Inventories and realizations

**NUMERICAL result.** Independent enumeration of the Lemma-B boxes produced exactly the supplied key sets:

| Level | Valid box points enumerated | Types | Non-near-top types |
|---|---:|---:|---:|
| Coarse \((4,6)\) | 84,172 | 12,450 | 12,118 |
| Fine \((6,8)\) | 284,144 | 39,642 | 38,908 |

The coarse certificate contains entries for all 12,118 non-near-top coarse types.

Both supplied inventories include two additional near-top types whose only inventory is \(a=0\): \(D(0,0,0)\) and \(J(0,0)\), both without a flag and with zero slack. I checked these too. They are irrelevant to the theorem's \(a\ge1\) assertion.

The requested pair of realizations does **not** exist for every type. The complete classification is:

| Realization class | All coarse types | Non-near-top coarse types | All fine types | Non-near-top fine types |
|---|---:|---:|---:|---:|
| Unique realization | 5,964 | 5,764 | 23,164 | 22,656 |
| Unbounded element weight | 6,330 | 6,198 | 15,978 | 15,752 |
| Fixed weight, unbounded slack | 156 | 156 | 500 | 500 |
| **Total** | **12,450** | **12,118** | **39,642** | **38,908** |

For each type, I selected a smallest-inventory representative in its respective Lemma-B box. For every non-singleton type, I constructed a second realization with different \(a\), using an explicit nonnegative integer direction that preserves all type observations.

For types with unbounded element weight, the second realization has
\[
400\le w(x)\le410.
\]
For fixed-weight types with unbounded slack, the second realization instead has \(a\ge400\). Across all selected realizations, the largest inventory is \(a=1202\).

The small representatives have \(a\le68\) at coarse level and \(a\le92\) at fine level.

### Why the missing far realizations are genuinely impossible

**PROVED, with exact finite linear-algebra checks.** Each unsaturated observation supplies an exact linear equation in the parameters.

For every type classified as unique, these equations have full rank over \(\mathbb Q\). An existing representative therefore is the only real solution, hence the only integer realization. This establishes uniqueness globally; it does not rely on searching a finite box unsuccessfully.

For every fixed-weight, unbounded-slack type, the weight functional lies in the rational row span of those exact equations. Thus weight is constant throughout the type. Its maximum among these types is 20 at coarse level and 32 at fine level.

For every remaining type, the stored direction preserves exact observations and points into the appropriate half-space for each saturated observation. It supplies an unbounded family of realizations.

Consequently, the certificate entries divide as follows:

| Entry class | Entries | Second realization |
|---|---:|---|
| Unique realization | 63,782 | Impossible |
| Unbounded element weight | 77,875 | Constructed with \(w(x)\ge400\) |
| Fixed weight, unbounded slack | 1,007 | Constructed with \(a\ge400\); large weight impossible |
| **Total** | **142,664** | |

Thus **78,882 entries** received genuinely different-\(a\) far checks. The other **63,782 entries** have no second realization.

Every selected element, inventory, and direction is recorded in:

- `realizations_4_6.json.gz`
- `realizations_6_8.json.gz`

The exact classification results are in `realization_classification.json`.

### Signature and transition comparisons

**NUMERICAL result.**

| Check | Coverage | Mismatches |
|---|---:|---:|
| Coarse signatures against stored signatures | All 12,450 coarse types | **0** |
| Signatures at fine realizations against their stored coarse signatures | All 39,642 fine types | **0** |
| Small/second-realization signature comparisons | Every type; distinct realizations whenever possible | **0** |
| Fine transitions against stored transitions | All 39,642 fine types | **0** |
| Small/second-realization fine transition comparisons | Every fine type | **0** |

There were **18,936 distinct selected coarse realizations** and **56,120 distinct selected fine realizations**. The two-pass loops repeat the unique realization for singleton types; those repetitions are not counted as additional distinct realizations here.

The 332 coarse and 734 fine near-top types were checked against their sentinel records.

**Every mismatch in full: none.**

The inventory, shard-disjointness, certificate-format, declared-level, duplicate-entry, and entry-admissibility checks also passed. All **14 hashed specification/data inputs** remained unchanged during the audit.

These are checks of selected local realizations. They are **not** exhaustive verification of every poset \(S_{a,3}\) for \(a\le1202\).

## 3. Every certificate entry: axiom (ii), child closure, and commands

### Direct local checks

**NUMERICAL result.** Every one of the **142,664 entries** was checked at its small realization. All **78,882 entries admitting a different-\(a\) realization** were also checked at that realization.

For each order, the checker independently computed
\[
F_j=\{z:a_j\lessdot z,\ a_i\le z\text{ for some earlier }i\}
\]
and verified that every independently generated candidate for each earlier/later atom pair lies above a member of \(F_j\).

**Stored `p4` was not used to discharge axiom (ii).** The checker formed cover downsets from its own concrete candidates. Identical downsets were checked once; this is equivalent to checking every candidate separately.

It also checked:

- the order is a permutation of the independently generated atoms;
- \(F\) occurs first;
- every child state, using independently computed child types and descriptor translations, is a table entry or near top;
- the same closure condition for **every fine refinement**, rather than just one realization of each coarse type;
- root membership for \(a=1,\ldots,18\), with saturation covering all larger \(a\).

The distinct selected-state counts are:

| Audit | Rooted-state evaluations | Child links checked | Failures |
|---|---:|---:|---:|
| Coarse realizations | 221,546 | 1,725,897 | **0** |
| Fine realizations, all refinements | 704,318 | 5,529,833 | **0** |

These rows are separate audit families and should not be added as a count of globally distinct states.

For reproducibility, the raw coarse loops—including repeated singleton realizations—performed **7,767,412 ordered-pair checks** and **81,909,142 candidate-downset checks**, with zero failures.

### Exact commands and outcomes

All commands below were run from `research/codex/REQ-176`, using **Python 3.9.6** and the standard library.

```sh
nice -n 15 python3 audit.py prepare > prepare.log 2>&1

python3 classify_realizations.py > classify_realizations.log 2>&1

python3 audit.py coarse --start 0 --stop 1000 > coarse_00000_01000.log 2>&1
python3 audit.py coarse --start 1000 --stop 12450 > coarse_01000_12450.log 2>&1

python3 run_fine_batches.py > fine_batches.log 2>&1

python3 coverage_counts.py > coverage_counts.log 2>&1
python3 -m unittest -v > tests_final.log 2>&1
python3 mutation_checks.py > mutation_checks.log 2>&1
python3 summarize.py > summary.log 2>&1
```

`nice` reported `setpriority: Operation not permitted`; preparation nevertheless completed successfully. Subsequent runs used plain `python3`, as requested.

The fine runner executed these four batches:

```sh
python3 audit.py fine --start 0 --stop 10000
python3 audit.py fine --start 10000 --stop 20000
python3 audit.py fine --start 20000 --stop 30000
python3 audit.py fine --start 30000 --stop 39642
```

All commands and numerical batches exited with status **0**.

| Numerical batch | Elapsed seconds | Mismatches |
|---|---:|---:|
| Coarse indices `[0,1000)` | 7.61 | 0 |
| Coarse indices `[1000,12450)` | 378.80 | 0 |
| Fine indices `[0,10000)` | 97.14 | 0 |
| Fine indices `[10000,20000)` | 117.86 | 0 |
| Fine indices `[20000,30000)` | 408.49 | 0 |
| Fine indices `[30000,39642)` | 423.99 | 0 |

Each numerical batch stayed below 15 minutes. The four fine batches took **1,047.48 seconds in aggregate**. Maximum recorded process RSS was **2,143,043,584 bytes**, below 6 GB.

`tests_final.log` records **7 tests passed**. `mutation_checks.log` records the expected detection of the deliberately corrupted candidate routine and a passing restored control.

`summary.json` verifies contiguous, disjoint coverage of both complete type inventories, all aggregate counts, and unchanged input hashes. Individual results are retained in the six `result_*.json` files.

## 4. Paper review: Lemma T, Corollary U′, and Lemma B

### Lemma T — correct after the following explicit repairs

The current proof is at **`NOTES.md:453–490`**, in §7.4.

| Step | Verdict | Finding and repair |
|---|---|---|
| Step 1, line 461 | **CORRECT** | Coarse truncation is obtained by truncating the fine observations again. |
| Step 2(a), line 464 | **CORRECT** | The weight test compares slack with a fixed small integer. The stated interval is a sufficient bound. |
| Step 2(b), line 465 | **CORRECT** | The support restrictions are determined by the relevant small red values. |
| Step 2(c), line 467 | **ERROR in the literal sentence; repaired** | “This is 0 if \(T=T'\)” omits the increment difference. The total difference is \(e-e'\), not necessarily zero. It is still a known constant. |
| Step 3, sorting, lines 479–483 | **GAP; repaired** | One raised slot can overtake both other slots. For example, \(D(2,2,3)^+\) under \(A_0\) becomes \(D(2,3,4)\), with parent-slot order \((1,2,0)\). The pairwise argument below covers this case. |
| Step 3, merging, lines 486–487 | **ERROR in the literal formula; repaired** | If both summands are known and below \(C_d\), their sum must still be truncated. With \(C_d=4\), \(3+3\) gives truncation \(4\), not \(6\). |
| Step 4, line 490 | **ERROR in the bound; repaired** | A child cover can have offset \(3\) in parent variables: \(A_i\) followed by \(R_i\). Replace “constants \(\le2\)” by the two-move bound \(\le3\). Step 2 already accommodates this. The matching and uniqueness argument is correct. |

These are repairs to the proof, not counterexamples to Lemma T.

Here is a complete argument covering the affected steps.

**PROVED.** An element at most two moves above the parent has total added red count at most three. For two equal-blue blocks in shape \(D\), their relative slot sets have equal cardinality. Their red-value difference is either

\[
e-e'
\]
when the slot sets agree, or
\[
\pm(r_p-r_q)+(e-e'),\qquad |e-e'|\le3.
\]

For shapes \(J,U\), equal blue counts force the same parent slot set. Fine observations therefore determine all equality tests needed for duplicate suppression. They also determine support and weight tests. This proves the invariance of the relative move lists.

For a shape-preserving child, write its red values as \(r_i+\epsilon_i\), and its slack as \(s-\delta\), where:

- \(R\): one \(\epsilon_i=1\), \(\delta=1\);
- \(A\): one \(\epsilon_i=2\), \(\delta=0\);
- \(F\): all \(\epsilon_i=0\), \(\delta=2\).

Consider **any pair** of slots in the sorted child.

If their parent order is preserved, their difference is an old difference form plus a constant of absolute value at most two. Their difference-minus-slack is an old difference-minus-slack form plus a constant of absolute value at most two.

If their parent order reverses, the old nonnegative gap \(d\) is at most two and is known exactly. The new gap is an exact number
\[
K=\epsilon_p-\epsilon_q-d\ge0.
\]
For each permitted move,
\[
K+\delta\le2.
\]
Thus the new difference-minus-slack is
\[
K+\delta-s.
\]
Fine slack is exact below eight; if \(s\ge8\), this expression is at most \(-6\). Its coarse truncation is therefore determined. This pairwise argument covers overtaking either one or both other slots, including ties.

For a merge, the new red count is a sum of nonnegative parent red counts. If either summand is at least \(C_d\), the result saturates. Otherwise both summands are known exactly, and the correct result is
\[
\min(C_d,r_p+r_q).
\]
The lone-block count, flag, and unchanged slack are also determined.

Finally, canonically order the child slots and generate its own moves. Every resulting cover, expressed in parent variables, is a relative element within two moves of the parent. The preceding support, weight, and equality decisions apply. Both cover lists describe the same set by Lemma M and are duplicate-free, so matching concrete elements gives a unique translation.

This proves Lemma T, with “atoms and covers” understood as their relative descriptor data. The exhaustive fine-type computations independently match the stored transition data at a representative of every fine type.

**Further proved consequence.** The move-list argument already works at coarse level \((4,6)\): duplicate tests have offsets at most three, and weight tests have thresholds at most four. Hence **\(p1,p2\) are coarse-type invariants**. The remaining part of Lemma O needing universal verification is \(p3,p4\).

### Corollary U′ — CORRECT

**Reference:** `NOTES.md:325–327`.

The cover direction is now correct:
\[
F_j=\{z:a_j\lessdot z,\ a_i<z\text{ for some }i<j\}.
\]

Lemma U supplies a candidate below any common upper bound. Conversely, every candidate is itself a common upper bound. If a cover of \(a_j\) lies above another atom, rank considerations show that it also covers that atom. These observations prove the stated equivalence with axiom (ii).

The earlier reversed-cover error is repaired.

### Lemma B — CORRECT

**Reference:** `NOTES.md:367–394`.

The revised statement explicitly allows the inventory to change to
\[
a'=w(x')+s'.
\]
This repairs the previous quantifier problem.

The reductions preserve the truncated forms and support conditions, decrease nonnegative integer parameters, and terminate in the stated box. The corrected bound after simultaneously decreasing both gaps is sufficient.

The two extra \(a=0\) near-top types in the supplied inventories are harmless over-enumeration. They do not invalidate the box theorem for \(a\ge1\).

Lemma B establishes completeness of the type inventory. It does **not** establish invariance of \(p3,p4\).

The lifting argument in **`NOTES.md:506–518`** remains **CORRECT conditional on the type-invariance and certificate hypotheses**. Its induction decreases the concrete interval length, so abstract type cycles cause no circularity.

## 5. Verdict on Theorem 7.1 and remaining dependencies

**Verdict: NOT ESTABLISHED for all \(a\).**

The independent checks substantially strengthen the finite evidence:

- every certificate entry was checked;
- every coarse and fine type was covered;
- every possible far-realization class received a far check;
- every impossible second-realization case was explained by exact linear algebra;
- all stored signatures and transitions matched;
- all direct axiom (ii) and child-closure checks passed;
- Lemma T now has a complete repaired paper argument.

The remaining universal gap is:

> **For every realization of each non-near-top coarse type, the comparison data \(p3,p4\) equal the stored data.**

This remains relevant for **6,354 non-near-top coarse types with unbounded families of realizations**. For singleton types, uniqueness removes this issue. Near-top signatures are determined directly by the length test.

Checking two realizations—and additional realizations from every fine refinement—does not prove this universal statement. An independent universal symbolic computation, or a complete mathematical proof of the required comparison invariance, is still needed.

The author's proposed route through Lemmas S and E and Computation A may supply that step, but this review did not audit the prohibited implementation or independently reproduce its universal symbolic execution. The concrete checks cannot certify that route.

Conditional on this remaining invariance statement, the finite certificate conditions have been independently checked, and the repaired paper lemmas and lifting theorem give the claimed RAOs. The usual computer-assisted trust assumptions remain: correctness of the independent programs, exact integer/rational arithmetic, and faithful execution on the recorded inputs.

**No counterexample to Theorem 7.1 was found.**

This review was produced by a **different AI model from the author**. **No human has checked either the author's work or this review.**