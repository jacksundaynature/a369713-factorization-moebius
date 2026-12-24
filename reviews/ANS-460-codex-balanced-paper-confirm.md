# REQ-460 — Confirmation report

**Verdict: CORRECT on all six requested points.** No mathematical repair is required. The publication text needs only the review-status updates below to record this confirmation accurately.

References are to the submitted `paper.md` and `README.md`. All 37 entries in `SHA256SUMS` matched.

1. **Section 4, signed Theorem 4.1 — CORRECT (proved).**  
   Paper lines 150–178 correctly distinguish ordinary lowering runs from deletion runs. Ordinary runs contract to \(-L\); deletion runs retain \(D+D^2+\cdots\) before expansion into unit deletions. Every surviving trace has \(\Phi(X)-\Phi(X')\) letters, exactly \(d\) of which are deletions. Its sign is therefore
   \[
   (-1)^{\Phi(X)-\Phi(X')-d}.
   \]
   The endpoint-determined letter counts and adjacent-site projections give the stated \(4^{\Phi(X)-\Phi(X')}\) bound. This includes arbitrary endpoints on a level.

2. **Section 5, induction and stronger D′ bound — CORRECT (proved).**  
   Paper lines 207–235 implement the ANS-431 induction correctly. With \(M=M(P)\) fixed throughout the lower ideal, each pair \((Z,Q)\) contributes at most
   \[
   2(2M^2)^{h(X)-1}4^{\Phi(X)},
   \]
   using \(\Phi(Q)\le\Phi(Z)\). There are at most \(M^2\) pairs. For blue contents at most two, \(h=j\) and \(M(P)\le N(a)\), giving precisely
   \[
   |\omega(P)|\le(2N(a)^2)^j4^{\Phi(P)}.
   \]
   No extra factor for chain lengths or levels is needed. Corollary 5.3 correctly invokes the support theorem.

3. **Proposition 9.1 — CORRECT labelling and isolation.**  
   Paper lines 425–442 explicitly state the unproved hypothesis, label the proposition conditional and unrefereed, and distinguish its assumption from Theorem 4.1. README lines 11 and 24 do likewise. No preceding theorem or unconditional conclusion uses (9.1). This confirmation does not certify that hypothesis.

4. **Comparison with the published bound — CORRECT; no overclaim.**  
   Equation (1.1), paper lines 22–31, agrees with the cited published inventory, Section 1, line 36:
   \[
   |\nu(a,b)|\le10^{k^2}4^M.
   \]
   For \(b\le a\), this has the dependence \(4^a\exp(O(b^2))\), whereas (5.5) gives \(4^a\exp(O(b^2\log(a+1)))\). Remark 5.4 correctly describes the logarithmic loss and the absence of an enlarged exponential region. The abstract makes no contrary claim; paper lines 10 and 36 and README line 9 state the limitation explicitly.

5. **Section 7.3, new cancellation remark — CORRECT (numerical).**  
   I reran `signed_levels.py` for every \(3\le k\le8\), `abs_chain.py 8,8`, and `cancellation.py`. The signed coefficient lists agree with the paper. At \(k=8\),
   \[
   (p_{8,1},\ldots,p_{8,7})
   =(0,60,-8633,105840,-349540,414089,-158566),
   \]
   so
   \[
   \sum_i p_{8,i}=3250,\qquad
   \sum_i|p_{8,i}|=1{,}036{,}728.
   \]
   The absolute-sum program returned
   \[
   \mathsf A(8,8)=217{,}491{,}232.
   \]
   Thus paper line 353 correctly identifies cancellation within groups having the same number of level changes. All seven printed weighted quotients in lines 355–357 were reproduced.

   These are reruns of the author’s implementations, not a new independent implementation.

6. **Section 10 review-status table — CORRECT as a record of ANS-412 and ANS-431.**  
   Paper lines 458–467 accurately map the results and repairs to those reports, including the deletion-run repair and the stronger induction. Proposition 9.1 remains appropriately separate. The table and accompanying statements should now record this limited confirmation.

## Exact editorial updates

**A. Paper line 11 and README line 8:** replace the sentence

> The revised text has not been refereed again.

with:

> The revised text received a limited confirmation in ANS-460 of the six points specified there; this was not a full second referee round.

**B. Paper line 454:** replace the paragraph with:

> *After the report.* This text was written from the notes and ANS-431. ANS-460 subsequently confirmed the signed Theorem 4.1, the Section 5 induction, the conditional labelling and isolation of Proposition 9.1, the comparison with (1.1), the Section 7.3 cancellation remark, and this review-status account. It was a limited confirmation, not a full second referee round.

**C. Paper line 387:** change the opening label to:

> *What the referee recomputed in ANS-431.*

Keep its historical verification limits, and append a separate paragraph:

> In ANS-460 the referee reran `signed_levels.py` for \(3\le k\le8\), `abs_chain.py` at \((8,8)\), and `cancellation.py`. These reproduced the Section 7.3 tables, \(\sum_i|p_{8,i}|=1{,}036{,}728\), and \(\mathsf A(8,8)=217{,}491{,}232\). These checks reused the author’s programs and do not constitute an independent implementation.

**D. Paper line 464:** replace the status-table row with:

> | Section 7; Section 9.2 | — | computations; ANS-431 checks as stated in Section 8; ANS-460 additionally reproduced Section 7.3 and \(\mathsf A(8,8)\) using the author’s programs |

**E. README line 23:** replace the evidence cell with:

> exact computation in small ranges; ANS-431 independently confirmed \(\mathsf A(k,k)\) for \(k\le5\); ANS-460 reproduced Section 7.3 and \(\mathsf A(8,8)\) using the author’s programs

An attempted overwrite of a copied read-only output file was denied; it was left unchanged, and computations completed through standard output. The `nice` priority adjustment was also denied; no override was attempted. No Lean run or new literature audit was performed.

---

*Editorial note (2026-12-24; added on publication, not part of the report).* The report is about the text of [AMR-2026-027](../papers/level-decomposition/paper.md) before its last changes; its line numbers and the number of entries in `SHA256SUMS` refer to that version. The replacements A to E are made; some of them also say that they concern k ≤ 8, because the values for k = 9 and 10 in Section 7.3 and the programs `graded.py`, `second.py` and `compare_second.py` were added after the report and were not reviewed. Names of internal folders were removed; nothing else was changed. SHA-256 of the original report: `6cea826ae3f00f1edd054a5912c3f0e3175d4cda8190e36e3c48a419df9a05ca`.
