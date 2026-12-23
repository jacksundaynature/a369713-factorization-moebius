**Verdict: ACCEPT WITH LISTED CORRECTIONS.**

The all-rank mathematical claims are **CORRECT relative to the cited dependencies**. No change to Theorem 9.84 is needed.

References below are to the frozen files.

| Text | Verdict |
|---|---|
| `v25.md:40–58`, Lemma 9.76 and Theorem 9.77 | **CORRECT.** The direct use of (U2) works. In the shortened cube exclusion, every inserted \(cc\) replaces a whole sum-\(2c\) member, so it cannot acquire a leftover \(c\). |
| `v25.md:62–89`, results 9.78–9.80 | **CORRECT.** Faithful to the source arguments. |
| Lemma 9.81; `tw.md:31–79` | **CORRECT**, with the normalization-map clarification below. The reverse-normalization cases cover all possibilities. |
| `v25.md:97–139`, Theorems 9.82–9.84 | **CORRECT.** In 9.83(1), Proposition 9.40 preserves the actual marks in the reduced presentations; the restricted isomorphism moves the mark, so Theorem 9.51 implies unprotectedness. |
| `v25.md:163–169`, Corollary 9.85 | **CORRECT, all three parts.** Successive corrections give the displayed factor order and distinct twist locations. Part (3) follows from Proposition 9.40 **and Theorem 9.84**, applied to the reduced presentations of corresponding lower intervals. It does not require the original isomorphism to lift. |
| Proposition 9.86 and `tw.md:85–105` | **CORRECT.** P3–P5 are supplied. E1–E4 are also supplied: respectively `tw.md:36–42`, `69–79`, `v25.md:121–133`, and `139`. |
| Examples 9.87 and the formal-family computation descriptions | Faithfully reproduce the cited reports; the large computations were not rerun here. |

The dependency/status distinction is otherwise accurate: the new proofs are not in Lean, their dependencies include finite computations, and no human verification is claimed. Keep “second review pending.”

Required corrections:

1. **Make the normalization maps explicit.** In `tw.md:24`, replace the final sentence by:

   > When the common atom \(s\) exists, choose \(\Phi_0:\downarrow\{T_0\}\to\downarrow Y\) to be \(s\)-equivariant in both directions, as in the proof of [P5, Theorem 5.2]; [P5, Lemma 5.1] then gives the displayed extension. When there is no common atom, use the product extension.

   An arbitrary local isomorphism is insufficient. Also, in `tw.md:38`, replace “the group T₀ has at least three elements, so it is not contained in a member of G” by:

   > in Stage 1, \(T_0\) has \(u\)-degree at least three whereas every member of \(G\) has \(u\)-degree at most one; in Stage 2, \(T_0\) is isolated. Thus \(T_0\) is not contained in a member of \(G\).

2. **Correct the rank-four dependency entry.** Replace the status cell at `v25.md:149` by:

   > **computer-assisted** (8,144 rank-four enriched types; five exceptional classes in rank four, together with \(\Delta\) in rank three)

   The six exceptional classes are not all rank four. At line 252, replace “independent enumerations in ranks five to seven” by “earlier computer-assisted results in ranks five to seven”.

3. **Correct the rank-seven element and pair counts.** The frozen counts include three duplicate element records. An independent recount of the existing logs gives **47,492 elements and 94,984 pairs**, with unchanged zero exceptions.

   Replace `v25.md:209` by:

   > (b) *Rank seven, three samples.* The equivalence of Observation 9.72 was tested for 47,492 unprotected elements \(t\), using one presentation for each of 32,227 types, giving 94,984 pairs \((t,b)\) with \(b\ne m(t)\). There was no exception.

   Replace the non-orbit row at line 214 by:

   > `| not in the orbit | 0 | 92,688 | 4 | 400 |`

   Replace line 216 by:

   > **These are biased samples, not a census of rank seven.** The three parts contain 2,000, 183 and 30,102 distinct types. The first two are disjoint; their intersections with the third contain 11 and 47 types, respectively. Thus their union contains 32,227 types. The first part contains all 2,296 unprotected elements of the earlier 2,000-type sample. The third part was selected from types with at least two candidate \(\Delta\)-cores and supplies most pairs. Of its 30,321 selected rows, 95 were not run. One program computed the conditions and orbits; on the first part its orbits agree with an earlier program.

   Replace open point 3 at line 263 by:

   > The sample accounting is resolved: \(2,000+183+30,102-11-47=32,227\) types. Removing three duplicate element records gives 47,492 elements and 94,984 pairs; the corrected “only (M)” count is 92,688.

4. **Correct “Changes elsewhere.”** The instruction at `v25.md:240` to leave Remark 9.59 and Question 9.35 unchanged is **WRONG**.

   In Remark 9.59, replace the sentence beginning “Conjecture 9.39 is open in rank eight and higher…” by:

   > Conjecture 9.39 is proved in every rank by Theorem 9.84 (version 25).

   Append to Question 9.35:

   > (Version 25: Theorem 9.84 answers affirmatively the more general equivalence allowing arbitrary diagram isomorphisms. Finding sufficient local moves remains open.)

   Retain the proposed heading **“Conjecture 9.39 (now Theorem 9.84 …)”**; its historical numbering is useful.

**Verification scope.** `audit_sample.py` independently recounts the existing logs; it does not rerun their orbit or condition tests. `check_formal.py`, written from multiset partitions and covers, checks all isomorphisms in three small valid configurations (ideal sizes 9, 53 and 17), including a shared-atom normalization case; all five maps satisfy Lemma 9.81. Both maps in the seven-element square control violate its conclusion, as expected. No network access or Lean run was used.