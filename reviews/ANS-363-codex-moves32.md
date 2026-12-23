# Referee report on REQ-363

**Verdict: ACCEPT.** The frozen `moves32.md` faithfully incorporates ANS-361, including the corrected unit argument, its counterexample, and the obstruction excluding moves (R). No remaining **GAP** or **WRONG** item was found. No mandatory repair is needed.

All line references below refer to the frozen `moves32.md` (now Section 32 of [`moves.md`](../papers/general-intervals/moves.md)).

**Evidence labels:** **PROVED** means mathematically verified relative to the cited background results. **NUMERICAL** means finite computer-assisted verification with the scope stated. **UNCHECKED** identifies work not independently repeated.

| Item | Lines | Verdict |
|---|---:|---|
| Definition 32.1 and counterexample | 9–16 | **CORRECT — PROVED** |
| Definition 32.2 and unit exclusion | 18–28 | **CORRECT — PROVED**, with the local map also checked numerically |
| Lemma 32.3 | 30–39 | **CORRECT — PROVED** |
| Theorem 32.4 | 41–49 | **CORRECT — PROVED** |
| Proposition 32.5 | 51–53 | **CORRECT — PROVED** |
| Example 32.6 | 55–61 | **CORRECT — NUMERICAL**, with a proved obstruction to (R) |
| Example 32.7 | 63 | **CORRECT — NUMERICAL**, with proved move obstructions and independence of the parts |
| Remark 32.8 | 65 | **CORRECT within its explicitly partial referee scope** |

**Definitions 32.1–32.2 and the unit correction**

The subgroup classification in Definition 32.1 is correct: every subgroup of \(u^4v\) with at least two elements either contains \(u\) twice or is \(uv\).

The exclusions from the expansion sets follow from (N2). In particular, \(G=u^4v\) cannot be created by an allowed expansion and is not expandable itself. Thus its occurrence in every rewritten realization gives its occurrence as an original class, and (N2) excludes every subgroup of \(G\) from \(X\). The corresponding argument applies to \(u'^3v'\), using the explicit hypothesis \(u'^3v'\notin X'\).

The counterexample at line 16 correctly repairs the former false assertion. For
\[
W=\{1,10^4\},\qquad y=\{41\},\qquad X=\varnothing,
\]
the unique realization is \(\{G\}\), where \(G=10^4\cdot1\), and \(U=\{G\}\) is a unit. Condition (U1) is immediate. Every group sum exceeds every original value, and \(10a+b\), with \(0\leq a\leq4\), \(b\in\{0,1\}\), uniquely determines its group. Consequently family values determine families, so (U2) holds.

The replacement argument at line 28 uses the necessary hypothesis:
\[
\psi(uv)=u'v'.
\]
Because \(\psi\) is a bijection between the kernel sets, both distinguished groups belong to those sets. Hence neither is contained in a unit member.

If a source unit member overlapped \(G\), (U1) would force \(G\) into that unit, contradicting the kernel membership of \(uv\). On the target side, overlap with either member of \(H'\) forces that member into the unit; the two members overlap each other, so (U1) forces both into the unit. This contradicts the kernel membership of \(u'v'\).

Thus the repaired exclusion is correct and does not rely on (U1) alone.

**NUMERICAL:** A fresh run reproduced both twelve-element local posets, their unique isomorphism, all \(144\) ordered-pair comparisons, preservation and reflection of distinguished-pair membership, and the stated equivariance whenever the addition lies in the local domain.

**Lemma 32.3 and Theorem 32.4**

The packing decomposition is correct.

A group containing \(u\) twice can enter only \(G\), by (G2). A group contained in a unit member stays in that unit by (U1). The repaired unit exclusion prevents these groups from entering \(G\). Copies of \(uv\) can enter the special part or the kernel part, while every other kernel group must enter the kernel part. Splitting the copies of \(uv\) according to their destinations gives exactly line 37; conversely, the component packings combine. The target argument works with \(H'\).

For Theorem 32.4, this decomposition establishes well-definedness. Local equivariance transports the portion packed into \(G\); condition (a) transports kernel packings; and the \(a_j\) transport unit packings. Condition (b) identifies the resulting rewritten realization.

For order preservation, split the copies of \(uv\) according to whether they enter special or kernel members of the upper family. The local order isomorphism handles the first portion and condition (a) handles the second. Unit restrictions remain in their respective units.

The inverse argument at line 47 is also valid. Since \(\Phi_0\) preserves and reflects the presence of the distinguished pair, its image of \(k_G\) contains no \(u'v'\). The target decomposition therefore recovers separately the special part, distinguished-pair multiplicity, other kernel part, and unit restrictions. Applying \(\Phi_0^{-1}\), \(\psi^{-1}\), and \(a_j^{-1}\) gives an order-preserving inverse.

Finally, rewritten realizations form one equivalence class containing no other families. Their correspondence handles comparisons involving realizations, while \(\mathrm c_{\mathrm{full}}\) handles every remaining comparison. Decoding gives the diagram isomorphism, and the cited Theorem 9.49 gives preservation of marks.

The compressed proof retains the repaired argument of ANS-361.

**Proposition 32.5**

Conditions (C1) and (C3) supply the common member and common pair. The realizations have the forms
\[
\{G\}+R,\qquad H'+R
\]
for the same remainders \(R\). Both kernel sets consist of groups contained in those remainders, together with \(uv\). Thus identity gives the required kernel bijection and satisfies (a) and (b).

The formula is the formula from step 5 of general-intervals Theorem 5.2. Well-definedness on equivalence classes gives preservation of equivalence, and injectivity on classes gives reflection. Therefore \(\mathrm c_{\mathrm{full}}\) holds. **CORRECT.**

**Examples 32.6–32.7**

Fresh recomputation with the independent referee routines reproduced:

| Quantity | Example 32.6, each side | Example 32.7, each side |
|---|---:|---:|
| Realizations | 2 | 6 |
| Diagram families | 138 | 29,946 |
| Interval elements | 126 | 26,838 |
| Diagram isomorphisms between the sides | 1 | 16 |

For Example 32.6, the realization lists and separated-replacement conditions were reproduced. Its unique isomorphism agrees with the (R+) formula on all \(138\) families.

For Example 32.7, the two unscaled cores each have \(217\) families, \(213\) interval elements, and three realizations. Their sixteen isomorphisms all have the stated (N) certificates. Every full isomorphism is the product of a core isomorphism and the unique Example 32.6 isomorphism. The (R+) formula was checked on
\[
16\cdot29,946=\boxed{479,136}
\]
family images.

The independence assertion is justified: the low-valued parts have total sums \(232\) and \(263\), both below \(1000\), whereas every scaled core value and target value is a multiple of \(1000\). No realization class can mix the parts. Family values also separate into the two parts. Consequently the proposed chain, (N) on the core followed by replacement (ii) on the low-valued part, exists.

The obstruction at line 59 is **PROVED**, including its applicability after every admissible* rewriting. Put
\[
g=31^3,\qquad G=18\cdot31^4,\qquad C=5\cdot18\cdot31.
\]
The class \(G\) is common to all realizations, overlaps \(C\), and \(C\) occurs in only one of the two realizations.

Neither \(G\) nor \(C\) is expandable. No allowed expansion creates \(C\), since it has three distinct values. Moreover, (N2) excludes \(g\) from every admissible* expansion set because \(g\subseteq G\) and \(G\) is not expandable. These facts justify “Rewritings change none of these groups.”

If a rewritten unit contained \(g\) in a member, (U1) would force \(G\) into that unit. Applying (U1) to the realization containing \(C\) would then force \(C\) into the unit. Applying it to the other realization contradicts the absence of \(C\).

Thus \(g\) must pass through the kernel of any move (R) as a singleton. Decoding cannot turn a singleton family into a family with two members. But the unique isomorphism sends
\[
\langle31^3\rangle\longmapsto\langle31^2,31^2\rangle.
\]
It therefore is not (R), and hence not (B′).

For Example 32.7, \(G\) remains common to all six realizations, \(C\) occurs in three, and every isomorphism has the same displayed image of \(g\). The same obstruction applies, including to units that might involve the core.

Finally, all these isomorphisms send \(\langle G\rangle\) to \(H'\), which is non-simple. Since \(G\) is not expandable, the canonical-set criterion excludes (N*). Both examples are **CORRECT**.

**Remark 32.8: the census and its limits**

The saved-record arithmetic was freshly audited:

- The \(237\) batch summaries total \(821,612\) comparison groups and \(822,093\) local-gluing classes.
- Exactly \(470\) distinct split groups occur, and the raw and saved group lists agree.
- Their sizes are \(460\) groups of size two, nine of size three, and one of size four, yielding
  \[
  460+9\binom32+\binom42=493
  \]
  class pairs.
- The eleven pairs with non-isomorphic diagrams belong to eleven distinct two-class groups. Thus “11 of them” is accurate.
- Removing them leaves \(482\) pairs.

The saved positive classifications are:

| Recorded evidence | Pairs |
|---|---:|
| Positive (N*) and positive (B′) | 443 |
| Positive (N*), no positive (B′) found | 37 |
| Positive (B′), no positive (N*) found | 1 |
| Neither positive witness | 1 |

Hence the records contain positive (N*) or (B′) results for \(481\) pairs; the remaining pair is Example 32.6.

The account of ANS-361’s independent sample is accurate: **27 of the 482 pairs**, plus **all eleven excluded pairs**, were independently regenerated and compared. The 27 comprised twelve pairs with both positive moves, thirteen with positive (N*) and an exhaustive exclusion of (B′), the (B′)-only pair, and the exceptional pair.

The manuscript correctly omits the former global claim “(N*) only.” In particular, \(24\) of the \(37\) corresponding saved isomorphism searches were incomplete. This limitation does not invalidate their positive (N*) witnesses.

**UNCHECKED:** Neither ANS-361 nor this confirmation independently repeats the rank-seven type enumeration, certifies every local-gluing partition, verifies every integer representative against its original symbolic type, or reproduces every move witness for the other \(455\) pairs. This confirmation also does not rerun the entire earlier 38-pair sample.

Accordingly, the global connection statement remains supported by the supplied census and recorded positive results. Remark 32.8’s **[partly refereed]** label and its explicit limitation are appropriate.

**Labels and verification artifacts**

Every requested **[refereed]** label is justified at its stated scope. The mathematical results retain the repaired proofs; both examples were independently recomputed; and the broader census is explicitly marked only partly refereed. The census sentence at line 61 should be read with its express reference to Remark 32.8, not as a claim that all \(482\) pairs were independently checked.

The current checks are recorded in `confirm.py`, `confirmation.log`, `census_audit.py`, and `census_audit.log` (in [`v27/referee/`](../scripts/general-intervals/v27/referee/)). The example checks reuse the independent referee routines from REQ-361; they are fresh executions, not a newly written third implementation. Both executions completed successfully.

No network access or Lean execution was used. Only programs and logs were written in the designated working folder. The open statements at line 67 remain **UNCHECKED/open**; this review establishes no all-rank sufficiency theorem.