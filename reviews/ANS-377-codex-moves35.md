# Referee report for REQ-377: `moves35.md`

**Verdict: accept the mathematical results and the bounded census conclusion.** The repairs requested in ANS-374, ANS-375 and ANS-376 have been incorporated correctly. The supplements in 35.7 and 35.11 are sound. Example 35.13, including its smallest units, is **CORRECT**, independently recomputed.

Three small wording or attribution corrections are needed below. None changes a theorem or the census conclusion.

Line references refer to frozen `moves35.md` (now Section 35 of [`moves.md`](../papers/general-intervals/moves.md), with the corrections required below), except where another filename is specified. **PROVED** identifies mathematical arguments; **NUMERICAL** identifies finite computations with their scope stated. This was not a blind review.

## 1. Mathematical statements and prior repairs

| Item | Lines | Verdict |
|---|---:|---|
| Conventions and distinction between the given map and existence of some joining map | 16 | **CORRECT** |
| Lemma 35.2 | 18–20 | **CORRECT — PROVED**; “nonempty” repairs P.3 |
| Pair graph, overlap observation and bad components | 24–28 | **CORRECT** |
| Theorem 35.4: restrictions | 37–41 | **CORRECT — PROVED** |
| Theorem 35.4: sufficiency | 43 | **CORRECT — PROVED** |
| Theorem 35.4: necessity and smallest units | 45 | **CORRECT — PROVED** |
| Theorem 35.5: application to rewritten systems | 47–49 | **CORRECT — PROVED** |
| Consequences 35.6 | 51–55 | **CORRECT**, with the wording clarification below |
| Theorem 35.7: preparation (i)–(iv) | 75–81 | **CORRECT — PROVED** |
| Theorem 35.7: preparation (v)–(vi) | 83–85 | **CORRECT — PROVED**, including the inserted supplements |
| Theorem 35.7: sufficiency | 87 | **CORRECT — PROVED** |
| Theorem 35.7: necessity and containment in every unit presentation | 89–91 | **CORRECT — PROVED** |
| Components without edges and graph classification | 93–95 | **CORRECT — PROVED** |
| Example 35.9, both parts | 97–101 | **CORRECT**; faithful to ANS-375 |
| Condition \((Q_U)\) | 105–110 | **CORRECT** |
| Theorem 35.11: Step 1 | 120–122 | **CORRECT — PROVED** |
| Theorem 35.11: Step 2, including cancelled exchange and one-sided units | 124–140 | **CORRECT — PROVED** |
| Theorem 35.11: Step 3 | 142–149 | **CORRECT — PROVED**, including both inserted supplements |
| Theorem 35.11: Step 4 | 151 | **CORRECT — PROVED** |
| Example 35.12 and interpretation of indispensability of (ii) | 153–155 | **CORRECT** |
| Example 35.13 | 157–159 | **CORRECT — NUMERICAL**, independently reconstructed |
| Example 35.14 | 163–169 | **CORRECT**; faithfully incorporates ANS-376 |
| Theorem 35.15: component identification and T2/T3a | 171–173 | **CORRECT — PROVED** |
| Theorem 35.15: T4a local structure, exchange and counting | 175–181 | **CORRECT — PROVED** |
| Theorem 35.15: cases (i)–(iv) | 183–189 | **CORRECT — PROVED** |
| Theorem 35.15: cases (v)–(vi) | 191–193 | **CORRECT — PROVED**; the exchanged realization is now explicit |
| Exhaustiveness and limitation concerning units | 195–197 | **CORRECT** |
| Open questions | 248–252 | **CORRECT**; the proposed graph extension remains explicitly heuristic |

The `[refereed]` labels are supported by the cited reports. In particular, 35.6 fixes both \(\alpha\) and \(X,X'\); 35.12 does not confuse indispensability of (ii) in the sufficient criterion with necessity in every presentation of a particular map.

### Supplements in 35.7

**CORRECT — PROVED, lines 77 and 83.**

The occurrence implication \(g'\in S'\) is established before multiplicities are compared. Unique sources and (A) then identify the multiplicities on both sides.

The supplement in (v) correctly handles an unmatched pair of multiplicity two. Every copy of \(p'\) has source \(g'\), and (A) permits one occurrence of that source. Consequently all copies of its preimage belong to the closure. This supplies the multiplicity part of (U1).

The restriction argument at line 85 correctly identifies the component contribution by its pair support. Injectivity of \(e_{X'}\) then gives the stated restriction identity.

### Supplements in 35.11

**CORRECT — PROVED, line 147.**

The old target units used in Lemma 33.17 really are units of the ordinary target system. Their members are unexpanded realization classes, and (*) separates them from every expanded class. Thus
\[
e_{X'}(f')|_{U'_j}=f'|_{U'_j},
\]
which transfers both unit conditions.

The decoding argument is also valid. A member inside a class \(P\) of the new unit cannot participate in decoding an expansion of a distinct \(g'\): their common pair would make \(P\) overlap \(g'\), contradicting (*). Decoding cannot introduce such a \(g'\) inside \(P\) either. Hence the required restriction identity survives decoding.

## 2. Small corrections

### Attribution at line 3 — WRONG as written

The phrase

> “the examples in 35.6 and 35.9”

attributes both parts of 35.9 to the referee. Example 35.9(1) was already Example P.4 in frozen `moveP.md`, lines 59–61. ANS-375 checked it; that report supplied the contrasting positive example now numbered 35.9(2).

Replace the phrase by:

> “the example in 35.6 and Example 35.9(2)”

The other listed attributions are supported.

### “There are no units” at line 53 — GAP in wording

The intended assertion about the **canonical smallest system** is correct. Literally, however,

> “there are no units if \(X=\{1\cdot1\cdot3\}\), \(X'=\varnothing\)”

is false.

The rewritten systems have the four families
\[
\varnothing,\quad \{11\},\quad \{13\},\quad \{11,13\},
\]
and each of
\[
\{11\},\qquad \{13\},\qquad \{11,13\}
\]
is a unit. The rewritten map is the identity and needs no units.

**Repair:**

> “the canonical smallest unit system is empty if \(X=\{1\cdot1\cdot3\}\), \(X'=\varnothing\), whereas for \(X=X'=\varnothing\) it consists of the whole realizations.”

This distinction was independently checked by `check35_6.py`.

### Column reference at line 218 — WRONG

The sentence

> “The third column counts maps…”

describes the column headed “then (R), recognized,” which is the fifth displayed column.

Replace “The third column” by:

> “The column ‘then (R), recognized’”

## 3. Example 35.13: independent recomputation

**CORRECT — NUMERICAL, lines 157–159.**

`check80.py` imports no author modules. It reconstructs the presentations from their contents and target sums using earlier independent referee primitives.

The results are:

| Quantity | Result |
|---|---:|
| Realizations on each side | 1 |
| Families on each side | 80 |
| Ordered family pairs checked for order and equivalence | 6,400 |
| Ordinary units on each side | 15 |
| Smallest matched unit pairs | 3 |
| Compatible ordinary unit systems satisfying the map formula | 5 |

The prescribed map is bijective and preserves and reflects order and equivalence. The old rewritten units and both parts of \((Q_U)\) hold.

The pair graph has exactly the following components:
\[
\{g\}\leftrightarrow\{P,V\},\qquad
\{L\}\leftrightarrow\{L\},\qquad
\{S,T\}\leftrightarrow\{h\}.
\]

All three are bad:

- \(g\) has the nonsimple image \(\{P,V\}\);
- \(100^3\subset L\) has image \(\{100^2,100^2\}\);
- \(h\) has the nonsimple inverse image \(\{S,T\}\).

Thus Theorem 35.4 gives exactly the three smallest unit pairs claimed at line 159. Their unit conditions, image correspondence, restriction identities and complete map formula were checked directly. Exhausting compatible ordinary unit systems also confirmed that every valid system contains each of these component units in a unit. The five systems are their possible coarsenings.

The non-\((N^*)\) assertion is correct: \(100^3\) belongs to the canonical expansion set but is properly contained in the realization class \(L=100^4\), violating the required admissibility condition.

## 4. New census audit: 35.16(6)

### Method — CORRECT

The implementation matches the stated criteria.

- `testAA.py:8–13` constructs the eligible comparison list and partitions work by its index. Resumption uses `(record, key)`.
- `testAA.py:15–19` enumerates at most 200 isomorphisms and applies the canonical \((N^*)\) test and the ordinary pair-graph criterion.
- `testAA.py:20–23` tests every pair of admissible* sets when both earlier tests fail.
- `testP.py:10–12` includes the empty set and all subsets of shaped groups, with all four shapes allowed. This search has no admissible-set-count skip.
- `crit.py:13–21` constructs the pair graph through the atom correspondence and marks precisely the components containing bad groups.
- `crit.py:24–30` retains class multiplicities in occurrence and tests exactly (U2) on equivalence classes of non-realizations.
- `testAB.py:15–18` repeats the capped enumeration and checks the full \((N^*)\) formula for every canonical positive classification.

Consequently, item 6 uses the proved criterion rather than failure of the older greedy `bprime` recognizer. Its negative classifications have the stronger stated meaning.

### Coverage and saved counts — CORRECT, NUMERICAL

`audit_logs.py` independently checked the JSON records against [`stage2.pkl`](../scripts/general-intervals/v27/census/stage2.pkl).

| Check | Result |
|---|---:|
| Eligible input identifiers | 482 |
| AA records / distinct identifiers | 482 / 482 |
| AB records / distinct identifiers | 482 / 482 |
| Distinct ordered presentation pairs | 482 |
| Missing or extra identifiers | 0 |
| Presentation-data mismatches against input | 0 |
| Lists below the cap | 380 |
| Lists reaching 200 | 102 |
| Logged maps | 34,823 |

The classifications sum correctly:

| Classification | Count |
|---|---:|
| \((N^*)\) and single \((B′)\) | 29,958 |
| \((N^*)\), not single \((B′)\) | 4,837 |
| Single \((B′)\), not \((N^*)\) | 18 |
| \((R)\), neither of those | 0 |
| Not \((R)\) | 10 |
| **Total** | **34,823** |

For every identifier, the AB count of successful formula checks equals the corresponding AA count in the first two rows. There are **34,795 successful checks**, **28 other maps**, and **no recorded formula failure**.

`sumAA.py` itself only summarizes records; it does not enforce identifier completeness. That missing safeguard in the summarizer is supplied by this audit of the actual files.

### Independent reconstruction of all ten negative maps

**CORRECT — NUMERICAL.**

`check_outliers.py` imports no author modules. It independently reconstructs all five comparisons containing a negative map, enumerates their diagram isomorphisms, enumerates all admissible* sets, and exhausts individual units of every rewritten system.

| Record | Key | Families | All isomorphisms | Not \((R)\) | Admissible-set counts |
|---:|---|---:|---:|---:|---:|
| 223 | `(546187, 546195)` | 208 | 8 | 4 | \(4\times8\) |
| 370 | `(1130150, 1130151)` | 156 | 2 | 1 | \(8\times4\) |
| 188 | `(442314, 442331)` | 208 | 4 | 2 | \(4\times8\) |
| 315 | `(2648902, 2648903)` | 138 | 1 | 1 | \(2\times2\) |
| 417 | `(1338248, 1338249)` | 156 | 4 | 2 | \(8\times4\) |

For every negative map and every admissible pair \(X,X'\), a group or family forced into one unit is contained in no possible unit. These give **292 conclusive unit obstructions**.

The four comparisons other than record 315 are exactly those of 34.22, contributing nine maps. Record 315 is Example 32.6 in the reverse orientation. Its independently reconstructed diagram has exactly one isomorphism.

### Limits and the conclusion — CORRECT

The distinction between maps and comparisons is essential.

**Map statement:** no \((R)\)-only map occurs among the **34,823 listed maps**. The 102 capped comparisons may have unlisted isomorphisms, including potentially \((R)\)-only maps.

**Comparison statement:** the logs provide an \((N^*)\) or single-\((B′)\) witness for **481 comparisons**. The remaining comparison is Example 32.6, whose unique isomorphism is not \((R)\). Therefore no comparison in this supplied census is joined exclusively by \((R)\)-only maps. This conclusion does not require enumerating beyond the cap.

Lines 233–244 state these claims within their limits. For additional clarity, append the explicit qualification already present in frozen `moveR.md:41`:

> “The cap still matters for statements about individual maps: unlisted isomorphisms may include moves (R) that are neither (N*) nor single moves (B′).”

The audit concerns the supplied 482 comparisons. It does not independently establish completeness of the underlying mathematical rank-seven census.

## 5. Computational wording and verification scope

**35.16(1)–(3), lines 201–227: CORRECT**, subject to the column-reference repair above. The text incorporates the previous requirements concerning conditional closure tests, joint unit tests, directed comparison instances, recognition-based classifications, random-sample restrictions, and the distinction between (Q) and \((Q_U)\).

**35.16(4)–(5), lines 229–231:** their status as author-reported computations remains appropriate. Their full searches were not independently repeated in this review.

For item 6, replace “the programs and counts have not been audited” at line 233 with a reference to this report, preserving the distinction between log auditing and independent recomputation.

Fresh verification comprised:

- complete identifier, input-data and aggregate-count auditing;
- independent reconstruction of Example 35.13 and its smallest units;
- independent reconstruction of all five exceptional comparisons and all ten negative maps;
- a bounded replay using the author’s libraries of **36 comparisons**, reproducing **5,209 capped-list map counts** and directly checking an \((N^*)\) witness for each.

The entire 34,823-map classification was **not** independently rerun. AA and AB retain aggregates rather than individual map certificates.

The verification files are `audit_logs.py`, `check80.py`, `check_outliers.py`, `check35_6.py`, `replay_census.py`, and their result files in the assigned working folder (now [`v30/referee/ans377/`](../scripts/general-intervals/v30/referee/ans377/)). All completed checks passed. No network access, Lean run, subagent, external write, or answer-file write was used.