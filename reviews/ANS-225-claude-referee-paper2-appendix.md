# ANS-225: Referee report on the appendix of paper 2 (multiset-partition Möbius order)

**Reviewer.** An AI system, Anthropic Claude (Opus 5.5). The appendix and the five `extension_*` checks were also written by Claude, so this reviewer belongs to the **same model family as the author of the appendix**. Earlier I refereed the main text twice (ANS-214, ANS-216). This report is not independent review and not human review. **No human has checked the appendix, this report, or the computations below.**

**Scope.** Once only: the Appendix (A.1–A.8, paper lines 973–1248 of `claude/REQ-223/moebius-order/paper.md`), plus the main-text changes made with it, found by diffing against the public version. Line numbers refer to the revised `paper.md`. I did **not** run the bundled verifier, in either mode. Everything recomputed below uses my own standard-library code (`claude/REQ-225/*.py`, plus my helper `core.py` from REQ-214), which imports nothing from the author's verifier. Every run stayed under 10 minutes and 4 GB.

**Recommendation: ACCEPT AFTER LISTED TRIVIAL EDITS** (Section 6). I found no false statement, no wrong number and no gap in a proof. Every number I recomputed agrees exactly with the paper.

---

## 1. Statements and proofs

| Item (lines) | Verdict | Notes |
|---|---|---|
| Theorem A.1 (981–1002) | **CORRECT** (computer-assisted, relative to Proposition A.2 and to Proposition 7.3/7.4, Theorems 7.1/7.5 and [P1, Thm 5.1]) | See 1.1. |
| Proposition A.2 (1004–1020) | Not replayable here; **labels accurate** | I recomputed only the element counts (all 5 agree). The strict-interval total 82,484,764,794 is the correct sum of the column. |
| Consequences (1022) | **CORRECT** | The "largest core part seven ⇒ at least seven repeated colours" step uses the fact that (7,2^5) is audited. That is correct and is implicit in the text. |
| Theorem A.3 (1026–1053) | **CORRECT** | See 1.2. |
| Corollary A.4 (1055–1059) | **CORRECT** | m′ = m iff every block has ≤ 1 doubled unit. I checked the claim directly: two units in a block always give either a loop, or a two-vertex component with parallel edges, or a component with ≥ 3 vertices. |
| Normal form (A.2), Proposition A.5, (A.3) (1063–1100) | **CORRECT** | h(c) counts unordered decompositions correctly. The four totals, T_(7), and the direct counts were recomputed (Section 3). |
| Theorem A.6 (1102–1127) | **CORRECT** | Rank preservation gives setwise-fixed ⇒ pointwise-fixed and length-preserving images. With Burnside per length, the identity follows. The table and the (5,4,4,2) chain counts were recomputed. |
| Lemma A.7 (1137–1144) | **CORRECT** | In (2) the block x² of v carries no core, so every element has x∣x or x². This gives the product with a 2-chain. |
| Lemma A.8 (1146–1150) | **CORRECT** | The argument that L is injective on feasible vectors is complete. "Falls by at least" is now written (it fixes the [R219] item). |
| Corollary A.9 (1152–1154) | **CORRECT** | All core units lie in core values, so the recoded content is (2^M,1^F). Injectivity holds by dissociation. |
| Class condition (1156) | **CORRECT** | The count 894 counts c as a vector over labelled coordinates; equal parts of κ are not identified (610 triples up to that symmetry). This matches "each vector c". |
| (i)–(iii) and the isolation table (1158–1168) | **CORRECT BUT INCOMPLETELY WRITTEN** | The column headers use "core-isolated" and "fully isolated", and neither is defined. Edit E2 defines them. All entries I recomputed agree. |
| Proposition A.10 (1170–1183) | **CORRECT** | See 1.3. |
| Corollary A.11 (1187–1195) | **CORRECT** | The sign bookkeeping is right. In "μ = m−1", m clashes with the number of doubled colours (edit E3). |
| Proposition A.12 (1197–1199) | Not replayable; **labels accurate** | I recomputed the element count 14,160,253. "not rerun by the referee and not replayed here" is stated honestly. |
| Summary of a minimal failure (1201–1208) | **CORRECT** | Item 1's "in particular" is valid: an isolated value is v-isolated, so a template with no v-isolated value also has no isolated value. |
| A.6 (1210–1218) | Unrefereed, **marked as such** | Not used anywhere. As a spot check, the conjectured formula (b−1)!(b+k−1)!/k! agrees for k ≤ 5 and b ≤ 3. The (12,2) values 60 > 55 agree. |

### 1.1 Theorem A.1

- **Five-part case.** I checked the case distinction line by line.
  - (8,2,2) caps the largest part at 7 when there are ≥ 3 parts.
  - (3,3,3,3) allows at most three parts ≥ 3.
  - Largest part 7: (7,3,2) forces every other part to be 2.
  - Largest part 6: (6,3,3) and (5,5) leave only (6,4,2,…).
  - Largest part 5: (5,5) caps the other parts at 4. (5,4,4,2) leaves (5,4,4) exactly, or a shape below (5,4,3,2,…).
  - Largest part ≤ 4: the shape is below (4,4,4,2,…).
- **Independent recomputation.** I enumerated all 33,649 cores (≤ 5 parts, each between 2 and 19); 104 avoid F_A. Their maximal elements are exactly the seven shapes of (A.0), and avoidance coincides with lying below a member of (A.0).
- **Mass ≤ 14 case.** The five cores with ≥ 6 parts are exactly the displayed list, and all of them avoid F_A.
- **Unrestricted reduction, bounded check.** As a separate check of Prop 7.7, I took all 180 avoiding cores with ≤ 9 parts and parts ≤ 20. Each lies below (19), (11,4), (5,4,4) or a family member.
- **Finite inputs.** The dependence is stated accurately: in the theorem header, in the status box, and in the A.7 table.

### 1.2 Theorem A.3

The contraction argument is valid. Two points are implicit but harmless:

- A pure-core block (an isolated vertex) can change its target freely. The sentence "every ambiguity is therefore such a switch" covers this only as a trivial one-vertex switch. Case 1 still works, because pure-core blocks are unchanged in W′ and the core totals are recovered after subtracting the fixed simple-colour contributions.
- In Case 2, the property that "x and y share a target in every assignment" uses the fact that every assignment either agrees with f on the switching component or is its switch.

No edit is required.

### 1.3 Proposition A.10

- d is an idempotent closure-type map with W ≤ d(z) ≤ z.
- E ∪ {W} is a down-set, and E has rank ≤ 2. So for r ≥ 3, v ∉ E and q0 = d(v) ∈ D0.
- q0 < v because no unit of x is a singleton block of v.
- D0 is contractible via z ≥ d(z) ≤ q0. The up-set identity then gives μ(W,v) = −Σ_E μ(e,v).
- In the same-block case, halving the x-coordinate on [α,v] gives an isomorphism to an interval with a simple marked unit and r(α,v) ≥ 2. The atoms of (27) are exactly the t_β ≤ v, so the α and t_β terms cancel.

The proof is complete.

---

## 2. The A.7 status table

The table (1222–1234) and the paragraph after it (1236) are **accurate**:

- Theorem A.1 is labelled computer-assisted, resting on the unreplayed Proposition A.2.
- Propositions A.2 and A.12 are explicitly not replayed; only their element counts are recomputed by the verifier.
- The template counts after Lemma A.8 are marked "not replayed".
- The tests of (A.1) and (A.5) are labelled "evidence only", which is correct, since both identities are proved.
- "(A) for the four families for all m" is **OPEN**.
- A.6 is marked unrefereed.

Every claim that depends on the large audits carries that label: Theorem A.1, the Consequences paragraph, the A.5 framework (through Theorem A.1), item 4 of the summary, and Proposition A.12.

One accurate fine point: the last column of the isolation table for (5,4,3) and (4,4,4) is said to come from one implementation. I did not recompute those two entries either (2.2 million templates is too many for my budget).

---

## 3. Independent recomputations (own code, all agree)

| Quantity | Paper | Mine |
|---|---|---|
| Cores ≤ 5 parts / avoiders; maximal avoiders | 33,649 / 104; (A.0) | 33,649 / 104; exactly (A.0) |
| Mass ≤ 14, ≥ 6 parts | 5 listed cores | same 5 |
| Subcores / class triples | 18 / 894 | 18 / 894 (labelled), no failure |
| T_(7)(z) | 15,58,74,50,23,9,3,1 | same (generating-function recursion **and** direct enumeration of pure/pair multisets) |
| Template totals (7), (6,4), (5,4,3), (4,4,4) | 233; 28,133; 1,916,320; 2,203,809 | same (memoized item recursion, not the author's power-series loop) |
| Normal endpoints (3), m = 1,2,3; (4), m = 2 | 9, 12, 13; 26 | 9, 12, 13; 26 (from T_(3) = 3+6z+3z²+z³, T_(4) = 5+12z+9z²+3z³+z⁴) |
| Elements of (7,2^5), (6,4,2^3), (5,4,3,2^2), (4,4,4,2^2), (3,3,2^4), (3,2^6) | 12,466,025; 1,862,725; 2,721,664; 3,074,371; 1,622,191; 14,160,253 | same (independent multiset DP) |
| Isolation table, rows (3), (7), (6,4), all four columns | 13/3/1/6; 233/15/5/101; 28,133/323/113/14,192 | same |
| Isolation table, (5,4,3) and (4,4,4), core columns | 6,014/464; 6,721/1,696 | same |
| (A.1) on the six shapes: lower endpoints / strict intervals in U(W) / in U(W′) | 6,071 / 279,368 / 282,858 | same; identity, surjectivity and block-number preservation hold at every v (own construction of W′) |
| (A.5) on the eleven shapes: triples / zero values | 36,677 / 1,970 | same; identity holds at every triple |
| (12,2) decomposition | 5; attaching 19, 36; crossing −32, −19, −9 | same |
| Theorem A.6 table: χ̃(ΔP), χ̃(ΔP^τ), μ for (12,2), (8,2,2), (5,4,4,2) | −102, −4, 5; −6, 0, 1; −1, −1, 1 | same; all chain counts also agree (e.g. (5,4,4,2): 38,180,264,120 / 76,364,528,240 / P^τ empty) |

My work folder holds the scripts (`comb.py`, `isol.py`, `ident.py`, `small.py`) and their outputs (`out_*.txt`).

---

## 4. The five `extension_*` checks (code read; not run)

- **`extension_boundary`**: genuine, not vacuous.
  - It enumerates the ≤ 5-part cores and asserts, core by core, that avoidance equals domination by (A.0). It also asserts the counts.
  - It lists the mass-14 cores by enumeration.
  - It recomputes the class condition with an assertion per triple. That assertion could fail if a family core were wrong.
  - Two minor points:
    - (a) The assertion at verify.py line 771 is essentially tautological, given the list just asserted.
    - (b) The check also corroborates Proposition 7.7 on 2,220,075 cores with ≤ 8 parts. The paper never mentions this (harmless; optional to add at line 1002).
- **`extension_templates`**: genuine.
  - The power-series loop is correct: cells in lexicographic order make each in-place update a geometric series.
  - `normal_source_orbits` is a truly independent direct enumeration, so comparing it with (A.3) is a real test.
  - The element counts test only the poset sizes, not the audits. The paper says exactly this ("recomputes only the element counts").
- **`extension_fibre`**: genuine. It builds W′ and L, checks surjectivity, block numbers and (A.1) at every v, and asserts m′ ≤ m−1 (Corollary A.4's key inequality).
- **`extension_double_detachment`**: genuine. It tests (A.5) exactly under the hypotheses of Prop A.10, and the (12,2) decomposition.
- **`extension_burnside`**: the recorded numbers are recomputed genuinely, but **its consistency assertion `E+correction==mu` is an algebraic identity.**
  - The orbit counts are computed from cP and cF by Burnside's formula. E + correction then equals −1 + Σ(−1)^{ℓ−1} c^I_ℓ = χ̃(ΔI) for *any* chain counts.
  - The substantive assertions are:
    - the recorded table values;
    - `chi(cI)==mu`, which compares chain counting with the incidence recurrence;
    - integrality of the orbit counts;
    - the (5,4,4,2) chain counts.
  - The paper claims only that the check "recomputes every entry", which is accurate. It should not be read as a test of Theorem A.6 (which is proved), and the paper does not present it as one.

Not a defect in the paper: the code comment at verify.py lines 741–743 says "six large all-interval audits". That presumably counts the (B)-only audit of (5,4,4,2^2), whereas the paper speaks of five (A) audits.

---

## 5. Main-text changes

- **Status box (7–10).** Consistent with the appendix.
  - The run counts are consistent: 18 + 5 = 23 checks, 19 in fast mode.
  - It says plainly that full mode predates the appendix checks, and that those checks are all fast.
  - "The appendix itself has not been separately refereed" is present, and OPEN is stated.
- **Abstract (16).** One overstatement of attribution (edit E1). The reduction of the remaining problem to four infinite families is Proposition 7.7 of the main text. The appendix narrows those families (ranges, normal forms, necessary conditions on a minimal failure), and the abstract should say that.
- **§1.1 item 7 (74).** Accurate ("inputs not replayed here"; "do not settle them").
- **After Proposition 7.7 (703).** Accurate. It gives m ≤ 5, 3, 2, 2, matching the Consequences paragraph at line 1022, and is labelled "not replayed".
- **§9 (804, 806, 838–841, 850–854).** Accurate. The appendix audits are "in neither mode", and the appendix checks are labelled evidence/premises correctly.
- **§10 (895–896).** "everything in the Appendix" is correctly not formalized.
- **§11 (902, 908).** OPEN is prominent. "Removing the Appendix … leaves all main-text statements and proofs unchanged" is true: no main-text proof cites an A-numbered result.
- **§12 (920).** The provenance is accurate and names the families correctly.

**Prominence of OPEN.** The unrestricted classification is called open in the status box, the abstract, §1.1 item 7, the OPEN paragraph after Prop 7.7, §11 item 1, A.5 and A.7. That is sufficient.

**ANS-221.** It is marked unrefereed at line 975, in the A.6 heading and its first sentence (1210–1212), in the A.7 row (1234), in A.8 (1240), and in the [R221] entry (1248). That is sufficient.

---

## 6. Rendering (source level only; no hosted preview)

I found no rendering defect in lines 973–1248:

- the math fences are well formed;
- braces in inline math use `\lbrace`/`\rbrace`;
- no `|` appears inside inline math in table rows;
- the relative links `../../reviews/ANS-2xx-*.md` and the cited folders `scripts/moebius-sign/followup-200/` and `families-217/` exist in the public repository.

Notational point, optional and not an edit: the letter b denotes three things at once:

- the number of undecorated pairs in (A.2), Prop A.5 and A.6;
- the core vectors b_i in (A.2);
- the block count b(u).

Context disambiguates it.

---

## 7. Trivial edits (each old string confirmed to occur exactly once in `paper.md`)

**E1 (abstract, line 16).**
- Old: `are not replayed by our verifier, and reduces the remaining problem to four infinite families.`
- New: `are not replayed by our verifier, and narrows, without settling, the four remaining infinite families.`

**E2 (line 1158; defines the table headers).**
- Old: `Undecorated pairs do not affect absolute isolation, so the absolute form of (iii) depends on the template only.`
- New: `Undecorated pairs do not affect absolute isolation, so the absolute form of (iii) depends on the template only. In the table, *fully isolated* means isolated in this absolute sense, and a core value is *core-isolated* if the isolation condition already holds for sub-multisets of the multiset of core values; a core-isolated value is isolated, since equal block sums have equal sums of core projections.`

**E3 (line 1193; symbol clash with the number of doubled colours).**
- Old: `Ranks one and two have $\mu=-1$ and $\mu=m-1\ge0$, by Theorem 5.1 of this paper.`
- New: `Ranks one and two have $\mu=-1$ and $\mu=j-1\ge0$, where $j\ge1$ is the number of middle elements, by Theorem 5.1 of this paper.`

**E4 (line 1125; clarity, optional).**
- Old: `The $(5,4,4,2)$ example also shows that bounding the multiplicities of repeated lower blocks by two does not preserve signs.`
- New: `The $(5,4,4,2)$ example also shows that a failure can occur even when every block value of the lower endpoint occurs at most twice.`

With E1–E3 applied (E4 optional), I recommend **ACCEPT**.

---

*This report was produced by an AI system (Anthropic Claude), of the same model family as the author of the appendix. No human has verified it.*
