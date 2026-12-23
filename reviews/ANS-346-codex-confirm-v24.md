# REQ-346 — Confirmation review of revised version 24

**Verdict: ACCEPT.** No further correction is required in the frozen draft. The separately scheduled correction to Remark 9.59 remains necessary at integration.

Line references below refer to `frozen346/v24.md` unless another file is named.

**1. Previous corrections and clarifications — CORRECT.**

- ANS-343 §8, correction 1: the overbroad inferences are narrowed at lines 162 and 172.
- Correction 2: line 24 distinguishes written proofs using computer-assisted results from finite numerical evidence and the conditional reduction from (TW). The status table separates Definition 9.65 from the observations.
- Correction 3: review provenance is updated at lines 7–16, `branch.md:3`, and `squarefree.md:3`. The outstanding review task now concerns the newly written material.
- Both ANS-343 §1 clarifications are supplied: the selection rule at `branch.md:85` and the residual-bottom case at `branch.md:144`.

**2. New statements and proofs.**

| Location | Verdict | Reason |
|---|---|---|
| 9.68, lines 68–92 | **CORRECT** | Lemma 1 exposes the marked pair without losing side status. Lemma 2 preserves side status and the required distinct-entry pairs while strictly decreasing the number of pure-triple classes. Lemma 3 supplies the repeated-pair argument missing from the earlier L1 draft. Part (b) correctly uses the inverse principal lift and part (a). |
| 9.69, lines 96–100 | **CORRECT** | Every displayed class contains at most one \(c\), so neither representative of \(t\) packs into the realization. Repetitions within the arms cause no problem. |
| 9.71, lines 113–124 | **CORRECT** | The three signature increments prove precisely the fibre condition (M). Under (M), the twist is an involution. Covers witnessed in core realizations factor through the product coordinates; (T) handles the remaining moving-endpoint covers. Condition (N) makes that remaining obligation vacuous. |
| 9.72 and (TW′), lines 126–139 | **CORRECT, with the stated numerical/open status** | The table is consistent with the earlier reviewed results. Only \((\mathrm{TW}')\Rightarrow(\mathrm{TW})\) is asserted; necessity of (N) is explicitly left unproved. |
| 9.73, lines 141–158 | **CORRECT** | Signature cancellation and (U2)–(U3) exclude the listed coincidences. The rank-two cases exhaust the possibilities; equivariance supplies the nonmarked counterpart under the stated isomorphism hypothesis. The rank-three collision example is valid. |
| 9.75, line 172 | **CORRECT** | The remaining obligations are stated conservatively, and both global assertions remain open. |

**Numerical verification.** A fresh definition-based checker, `verify346.py`, passed on seven presentations and fourteen exchange twists, including a repeated-arm example. It reproduced the rank-seven example’s **432 elements, 540 families and six realizations**, verified both displayed families and the side realization, and found minimum marked mixed evaluation rank three. Results are in `verification346.json`.

I did **not** rerun the complete rank-five or rank-six censuses; their tables retain their cited computational provenance.

**3. Compatibility with ANS-344 §§4–5.**

**No contradiction found.** Those sections establish additional side-avoidance and mixed-fibre exclusions. Their omission here leaves weaker valid conclusions. In particular, the 432-element example is explicitly mark-rigid, and the seventeen rank-five cases satisfying (N) alone remain correctly represented in Observation 9.72.

No network or Lean process was used.