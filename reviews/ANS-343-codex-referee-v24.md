**REQ-343 — Referee report on the frozen version-24 additions and `branch.md`**

**Verdict: ACCEPT WITH LISTED CORRECTIONS.**

The proofs of Theorems 9.63, 9.64 and 9.68, including the shortened packing lemma, are **CORRECT** relative to the cited results. I found no unrepaired mathematical gap and no counterexample. Theorems 9.66 and 9.67 are also **CORRECT**. The required corrections concern the scope of two concluding sentences, explicit proof-status labels, publication provenance, and one stale rank bound elsewhere in the paper.

**(TW) remains open.** Theorem 9.67 proves its sufficiency for (A), and consequently for Conjecture 9.39; it does not prove (TW).

Line references below refer to the frozen `v24.md` and `branch.md`, except where `paper.md` or `lifting.md` is explicitly named. I used no network and made no novelty assessment. All new programs and computational outputs are in the assigned working folder. No manuscript or answer file was written.

**1. The full branch-lifting proof is CORRECT.**

I checked the argument against the definitions, the normal-form results of [P5], and the precise hypotheses of the results imported from `lifting.md`. In particular, the new proof does not silently assume a lift over the entire proper part of the interval.

| Location in `branch.md` | Verdict | Check |
|---|---|---|
| Lines 9–15: representatives, intrinsic coatom and atom, admissibility | **CORRECT** | The small and large representatives have respectively 6 and 10 families below them. The unique coatom of \(\Delta\) having one atom below it identifies \(\langle ccc\rangle\), and then \(\langle cc\rangle\), independently of the mark. |
| Lines 17–21: statements | **CORRECT** | The final assertion of Theorem 1 follows from consistency of the principal lifts and the corresponding assertion for their inverses. Corollary 2 concerns branch images; it does not incorrectly call those images ideals of \(P\). |
| Line 27: necessity | **CORRECT** | A principal lift must send the six-element principal down-set of \(A_s\) to that of \(A'_{\beta s}\). The intrinsic atom \(\langle cc\rangle\) cannot exchange with the mark. |
| Lines 29–31: uniqueness and inverse admissibility | **CORRECT** | Induction using Theorem 9.41(1) gives agreement on every common family. Applying necessity to the inverse lift proves inverse admissibility. |
| Line 33: safe realizations | **CORRECT** | A small representative in the image would pull back to a six-element branch representing the corresponding source \(\Delta\) element, contradicting safety. |
| Line 41: reduction to a realization | **CORRECT** | Proposition 9.40 preserves the relevant families, fibres, \(\Delta\) elements and marks. The induction may therefore use the reduced lower-interval presentation. |
| Lines 43–47: reduction of the finite base to automorphisms | **CORRECT** | The local gluing induces a diagram isomorphism. Its preservation of marks justifies the admissibility comparison in line 45. |
| Lines 49–56: finite table | **CORRECT, computer-assisted** | Independently reproduced in this review; see the table below. |
| Lines 60–67: union of the lower-rank lifts | **CORRECT** | The image is down-closed in \(U\). Rank preservation and Theorem 9.41(1) give injectivity; surjectivity of each principal lift onto its principal image gives order reflection. |
| Line 69: simple \(f\) | **CORRECT** | Every potential core supplies \(c^2xe\in M\), so Theorem 9.51(a), followed by Theorem 9.49, applies. |
| Line 71: construction of \(z\) | **CORRECT** | Theorem C and Lemma A of `lifting.md` require only the stated order isomorphism onto a down-closed subset of \(U\). They require neither marks nor a global proper-part lift. The normal-form argument excludes a simple \(z\). |
| Line 73: application of Lemma N | **CORRECT** | The constructed \(z\) has rank \(r\), at least two members, values from \(W'\), and all lower covers in \(D'\). |
| Lines 77–81: N1–N6 | **CORRECT** | Only the shape deductions from the earlier proof are imported. They force at most two source values, eliminating every \(\Delta\) core. Theorem 9.49 then supplies the comparison realization, and [P5, Lemma 3.2] identifies it with \(z\). |
| Lines 85–89: N7–N9 and safety of \(F'\) | **CORRECT** | In N7–N8 no member contains a repeated triple. In N9 the only possible repeated triple has centre \(c\), whereas every available pair contains \(c\); an outer pair for that centre cannot occur. |
| Lines 91–102: inverse induction and the candidate table | **CORRECT** | The induction is simultaneous for both directions. Uniqueness identifies the inverse lift on the two relevant lower down-sets. The candidate analysis agrees with Steps 2–3 of `lifting.md`. The two extra attachment candidates are excluded by (F2) and their output sums. |
| Lines 106–117: N10 | **CORRECT** | The intrinsic \(\langle ccc\rangle\) identifies the source centre. It excludes both the all-pairs shape and the exceptional \(\{a^2,a^2\}\) preimage. A repeated pair cannot represent an outer atom. The remaining case either lacks an outer value or contains a moved small branch. |
| Lines 119–121: completion | **CORRECT** | All ten obstruction rows have been excluded. The observation about N10 concerns the additional use of admissibility of the top family; lower-family admissibility has already been used in the induction. |

The finite base was rebuilt from realizations and splitting operations, without importing the authors’ checking implementation:

| Class | Families | Automorphisms | Mark-moving automorphisms | Admissible families for each moving automorphism |
|---|---:|---:|---:|---:|
| \(\Delta\) | 12 | 6 | 4 | 11 |
| \(C_1\) | 24 | 6 | 4 | 22 |
| \(C_2\) | 36 | 4 | 2 | 34 |
| \(C_3\) | 32 | 2 | 1 | 30 |
| \(C_4\) | 22 | 2 | 1 | 20 |
| \(C_5\) | 19 | 6 | 4 | 17 |

For all **582 pairs of an automorphism and a family**, existence of a principal lift agreed with admissibility.

The five requested groups of † points are all **CORRECT**:

1. **Line 45:** composition with a liftable local gluing preserves the admissibility condition.
2. **Line 65:** the glued map reflects order because the lift over \(\downarrow h_2\) is onto its principal image, followed by injectivity.
3. **Line 112:** the unique representative of the intrinsic triple value excludes the non-simple preimage and identifies the centre.
4. **Lines 132 and 136:** the residual attachment contradiction is valid; replacement preserves residual-diagram membership; and the number of literal repeated-triple members decreases strictly.
5. **Line 155:** \(\gamma_K\langle ccc\rangle=\langle ppp\rangle\), since the corresponding value has only that representative. The proposed image of \(\{cc,cc\}\) would therefore violate injectivity.

Two harmless clarifications would improve the exposition:

- At line 85, repeat the selection rule from `lifting.md`: in N7–N8 remove a surviving pair from the factor of larger multiplicity; in N9 with \(\ell\ge2\), remove \(cx\). The existing reference to Step 1 already supplies this rule.
- At line 144, “We may assume \(F_0\ne\varnothing\)” uses the immediate case \(z=\hat0\), where the identity is just the restriction \(\beta_\Delta\).

**2. The coordinate proof is CORRECT.**

| Location in `branch.md` | Verdict | Check |
|---|---|---|
| Lines 125–128: U1–U3 | **CORRECT** | These are valid consequences of Proposition 9.60. In U2 the assertion applies to any packing of the displayed representative into distinct realization classes. |
| Lines 130–132: Lemma 4(a) | **CORRECT** | U1 excludes placing both groups in one class. U2 then makes each containing realization class exactly the designated group, forcing literal membership in the intermediate family. |
| Lines 130–132: Lemma 4(b) | **CORRECT** | In \(\{cc,cxe\}\uplus R_0\), use the residual copy of \(cc\) inside \(G\) and the separate core class \(cxe\). U2 forbids \(G\supsetneq cc\). |
| Lines 134–136: Lemma 5 | **CORRECT** | Every moved mark is unprotected. Lemma 4 makes the replacement literal. Equal content and equal group sums preserve the represented residual element, hence membership in \(D_0\). Each replacement removes exactly one repeated-triple member and creates none. |
| Lines 138–140: Lemma 6 | **CORRECT** | In \(G\), a moved small branch would already occur in \(F_0\). In \(K\), its only new possibility would use the added \(ccc\) and a residual outer pair of sum \(2c\), which U3 excludes. |
| Lines 146–151: reduction of nonadditivity to E1–E3 | **CORRECT** | The proofs of Lemmas A and A′ apply to the whole principal down-set here. Their minimal-failure argument also handles the top. |
| Lines 153–156: additivity for \(K\) | **CORRECT** | Lemma S excludes E1; injectivity excludes E2; the \(C_5\) argument excludes E3. |
| Lines 158–161: additivity for \(G\) | **CORRECT** | The \(cc\) cases transfer to \(K\). A pair inside the square-free triple \(cxe\) cannot supply E1 or E2. E3 would require an unavailable repeated triple. |
| Lines 163–167: residual image | **CORRECT** | The ten-element branch must map to the ten-element branch. U2 puts the remaining family in \(D_0'\), and injectivity of \(E'(\beta t,\cdot)\) identifies its residual value. |
| Line 169: final identity | **CORRECT** | Every \(d\ne\langle ccc\rangle\) is represented below \(B_t\); the remaining coatom is handled below \(K\). |
| Line 171 and `v24.md` line 33 | **CORRECT** | Coordinates need not be injective or surjective. Rank additivity follows directly from the family rank formula. |

I independently checked the additional \(C_5\) fact used at line 156. In the displayed \(C_5\) presentation, the unique rank-three element with exactly one atom below it is
\[
q(\{333,33\})=(1,5,6,9).
\]
Thus the finite assertion used to exclude E3 is correct.

Further numerical checks covered all automorphisms of the following presentations:

| Presentation | Elements | Families | Automorphisms tested | Family tests for branch lifting | Coordinate identities tested |
|---|---:|---:|---:|---:|---:|
| Example 9.70(a), \(Q\) | 39 | 44 | 2 | 88 | 66 |
| Example 9.70(b) | 77 | 95 | 2 | 190 | 176 |
| Example 9.70(c) | 69 | 79 | 8 | 632 | 352 |
| \(Q\times\Delta\), using separated numerical scales | 429 | 528 | 12 | 6,336 | 9,504 |

There were **no disagreements** in the 7,246 family tests or 10,098 coordinate identities. These are supporting computations, not substitutes for the preceding proof.

**3. The shortened lemma and Theorem 9.68 are CORRECT.**

The lemma at `v24.md` lines 65–67 correctly allows a loss of content through inverse normalization. It does not incorrectly assume that all principal isomorphisms preserve content.

| Location | Verdict | Check |
|---|---|---|
| Line 65: statement of the lemma | **CORRECT** | The only possible inverse-normalization operations are the indicated disjoint isolated-\(uuv\) contractions. |
| Line 67: \(F\) is normal and has no exceptional component | **CORRECT** | Every normalization trigger is excluded by \(\mathcal X\), and every one of the nine exceptional component kinds has a member of an excluded shape. |
| Line 67: application of [P5, Theorem 1.2] | **CORRECT** | The exceptional source automorphism factor is absent, so the composite is induced by a gluing. |
| Line 67: exclusion of the first normalization rule | **CORRECT** | Its outputs retain either equal pair members or a member of shape \((3)\), \((2,1)\), or \((3,1)\). Subsequent isolated-triple normalization does not remove these obstructions. |
| Line 67: content and atom assertions | **CORRECT** | Each remaining normalization step adds one occurrence. The canonical normalization isomorphism fixes atoms. If \(j=0\), there is no normalization left and the original isomorphism is memberwise. |
| Line 69: assume \(|V|\ge2\) | **CORRECT** | Exchange \(x,e\) and \(U,V\) if necessary. |
| Line 71: multiplicity of \(2c\) | **CORRECT** | The possible extra occurrences force \(\sigma(U)=e\) or \(\sigma(V)=x\), contradicting sum-freeness for a nonsingleton group or disjointness for a singleton. |
| Line 73: target core and unprotectedness | **CORRECT** | Outer atoms permit the stated orientation, and protection is an interval property. |
| Lines 75–76: lifts of \(R,S\), and equal content | **CORRECT** | Both source realizations are safe and satisfy the lemma. If the two pairs of \(R\) were contracted, the image would contain \(CCw\) alongside \(CXE\), contrary to U2. Thus \(R\), and then \(S\), have \(j=0\). |
| Lines 78–80: output exchange | **CORRECT** | The sum \(C+X\) belongs to a residual class of \(R'\). The replacement preserves content and exchanges the outputs \(3C\) and \(C+X\). |
| Line 82: general case | **CORRECT** | The new larger shapes avoid \(\mathcal X\), the pair members are distinct, and the realization is safe. Equal content forces the inverse lift to have \(j=0\), giving two literal members of source sum \(2c\). |
| Lines 84–85: exceptional case and comparison equations | **CORRECT** | Since \(|V|\ge2\), agreement on \(\langle V\rangle\) identifies the same square-free group \(V'\) in the two lifts. The displayed multiset equations follow by cancellation. |
| Line 86: reduction to \(P=Q=A\) | **CORRECT** | \(X\notin\{P,Q\}\) forces \(T=X\). The case \(Y=C\) is impossible. With \(Y=P\), the equation \(2C=P+v\) excludes \(P=E\); the forbidden core pair \(CQ=CE\) excludes \(Q=E\). The remaining exceptional possibility is \(P=Q\). |
| Lines 87–88: isolated \(EAA\) | **CORRECT** | \(A\notin\{C,X,E\}\), and \(A,X\notin V'\). Neither \(AA\) nor \(EA\) occurs in another member. The stated normal form and content increase are correct. |
| Line 90: exactly one inverse contraction | **CORRECT** | Applying the lemma to \(\downarrow N(H')\to\downarrow H\) gives \(j=1\). Atom-fixing normalization identifies the three known pair images as \(cc,xe,xu\). |
| Line 91: contraction using \(xu\) | **CORRECT** | Both \(cc\) and \(xe\) remain literal members, contradicting the multiplicity of \(2c\). |
| Line 92: contraction using \(cc\) | **CORRECT** | Content forces \(z=e\) or \(z\in V\). The first case gives the prohibited attachment realization; the second forces \(\sigma(V-z)=x\), excluded as stated. |
| Line 93: contraction using \(xe\) | **CORRECT** | \(xxe\) would require a third \(x\). For \(xee\), the remaining class is \(cV\), duplicating the output \(\alpha\). Every possible location of that duplicate in \(y\) is excluded. |

For precision, line 67 could say “Choose the canonical atom-fixing normalization isomorphism \(\nu\)” rather than leave the choice implicit. This is a clarification, not a missing argument.

**Numerical test of the lemma.** I generated all formal families, up to renaming colours, with at most three colours, rank at most four, and content at most eight. There were 146 target families and 38 eligible source families. All **1,626 isomorphisms** with eligible source passed the lemma’s conclusions:

| Content loss \(j\) | Isomorphisms |
|---:|---:|
| 0 | 706 |
| 1 | 728 |
| 2 | 192 |

These checks included the nontrivial contraction cases, the prescribed atom images, and memberwise action after normalization.

**Numerical tests of the theorem.** With \(c=100,x=90,e=110\), I rebuilt these explicit witnesses:

| \(U\) | \(V\) | Rank | Elements | Families | Realizations |
|---|---|---:|---:|---:|---:|
| \(\{83\}\) | \(\{31,42\}\) | 6 | 184 | 200 | 3 |
| \(\{39,44\}\) | \(\{31,42\}\) | 7 | 474 | 505 | 3 |
| \(\{39,44\}\) | \(\{17,23,33\}\) | 8 | 1,444 | 1,525 | 3 |
| \(\{83\}\) | \(\{7,13,24,29\}\) | 8 | 1,999 | 2,109 | 3 |

Their mark orbits are singletons, and only the identity core permutation gives an automorphism twist.

The exceptional target in line 95 has **3,452 elements, 3,673 families and five realizations**. Its displayed \(EAA\) realization is present. It correctly illustrates the exceptional normalization configuration; it is not a counterexample to the theorem.

The universal assertion across different presentations rests on the proof, not on these automorphism tests.

**4. Theorems 9.66 and 9.67 are CORRECT.**

For Theorem 9.66:

- **Lines 43–45:** The classification of a \(\Delta\) element’s representatives justifies the content-size argument. A moved rank-two coordinate would require six occurrences. A moved outer-atom coordinate forces a triple \(uuu\), and both the original and moved outer pairs would then have sum \(2u\). Their sums are distinct, giving the contradiction.
- **Line 47:** Two distinct moved outer atoms contain all three values \(c,x,e\). A different centre would contradict the two arithmetic-progression equations. Thus the alleged other element is \(t\).
- **Line 49:** The rank-two elements of \(\Delta\) have distinct sets of atoms below them, so fixing all atoms fixes the entire lower interval.

This proof does not use branch lifting. Its structural input is the rank-three classification.

For Theorem 9.67, **lines 51–55 are CORRECT**. The choice
\[
b=\beta^{-1}(m'(\beta t)),\qquad \gamma=\beta\tau_\sigma
\]
corrects the mark equation at \(t\). Theorem 9.66 leaves every other mark equation unchanged. The number of failures therefore drops by exactly one. The statement (TW) is quantified over all isomorphisms, so it can be reapplied to the corrected isomorphism.

This establishes a sufficient reduction. No converse from (A) to (TW) is established or needed.

**5. Observation 9.69 is correctly labelled as numerical evidence.**

The table is arithmetically consistent, includes the identity target, and distinguishes the trivial implication (ii) \(\Rightarrow\) (i) from the unproved reverse implication.

Using the supplied witness lists only as inputs, my new checker independently reconstructed the intervals, found the relevant automorphisms, and tested descent and preservation of every cover for each twist:

| Range checked in this review | Unprotected points | Both conditions true | Both false | Disagreements | Valid core twists |
|---|---:|---:|---:|---:|---:|
| Complete supplied rank-five list | 235 | 437 | 268 | 0 | 587 |
| Rank-six rows \(0,97,194,\ldots\), after filtering | 194 | 252 | 330 | 0 | 288 |

Thus the complete rank-five row was reproduced again. The rank-six sample also agrees with the earlier independent sample.

**I did not independently reproduce the full rank-six counts \(25,004\) and \(31,183\).** Those remain the coordinating program’s complete computation, using catalogue orbit information, as line 106 explicitly states. Likewise, this review did not rerun the complete cross-presentation count of 16,538 pointed cases; that count is supported by the recorded ANS-337 computation.

The larger supporting counts in `branch.md` lines 179–187 were not rerun here. They are appropriately separated from the computations used in the proof.

**6. Examples 9.70 are CORRECT, with one overbroad concluding inference.**

| Example | Verdict | Independent check |
|---|---|---|
| (a), line 110 | **CORRECT example** | Exactly the three listed realizations; 39 elements and 44 families. The full mark orbit is \(\{\langle35\rangle,\langle34\rangle\}\). Both proper principal lower intervals containing \(t\), of sizes 11 and 22, allow the third outer atom as an image of the mark. |
| Definition of \(F_d\), line 112 | **CORRECT** | Safe realizations and the absence of a representative of \(t\) are transported by principal lifts in both directions. The coordinate identity then transports the indexed sets. |
| (b), line 114 | **CORRECT numerical example** | There are 77 elements, 95 families and five realizations. For the designated core, \(F_{\langle57\rangle}^{\rm safe}=\{\hat1\}\) and \(F_{\langle666\rangle}^{\rm safe}=\varnothing\). The unrestricted triple witness comes only from \(\{48,56,666,77\}\), which contains the other core’s small branch. |
| (c), line 116 | **CORRECT** | There are 69 elements, 79 families and exactly the three listed realizations. All eleven sets \(F_d\) agree with the stated partition into \(\{\hat0\}\) and \(\{\hat1\}\). Every proper lower interval containing \(t\) allows all three outer targets. |
| Distinguishing property in (c), line 116 | **CORRECT** | Of the three outer atoms, only \(\langle37\rangle\) is the unique atom below a rank-two element: \(q(\{37,37\})\). |
| Twist conclusion, line 118 | **CORRECT** | Example (a) has two valid core twists; examples (b) and (c) have only the identity. |

The claim in example (b) concerning **all** 235 and 18,729 unrestricted cases is a finite-census assertion, not a theorem proved by the example. I did not independently rerun that entire assertion, particularly its rank-six part.

There is a **GAP in the scope of the concluding prose**, rather than in any theorem: line 110 says that an induction “therefore has to use” the arithmetic of both presentations on the whole interval. The example proves that separate local orbit tests are insufficient. It does not exclude every induction using compatibility among local isomorphisms. The last sentence of Remark 9.71 should be narrowed for the same reason.

**7. Remark 9.71 and the proposed changes correctly leave (TW) open.**

The following assertions are supported:

- Conjecture 9.39 holds through rank seven by the cited computer-assisted results.
- In every rank, (TW) would imply the conjecture.
- Theorems 9.63 and 9.64 supply principal lifts below safe realizations and the coordinate action on \(\operatorname{im}E\).
- Theorem 9.68 supplies a special-family argument, not a proof for arbitrary side realizations.

No circular use of (A) or (TW) occurs in the branch proof.

The abstract/version-history addition proposed at line 126 explicitly calls (TW) open and is acceptable. The pointers proposed at line 127 are also acceptable. The missing general argument should be described as a research direction, rather than as a proved necessity of one particular approach.

**8. Required corrections before insertion or publication.**

1. **Narrow the inference from Example 9.70(a).** Replace the final sentence of `v24.md` line 110 by:

   > Thus requiring a candidate mark to belong to the allowed orbit in every proper principal lower interval, tested separately, does not imply that it belongs to the allowed orbit in the whole interval.

   Replace the final two sentences of Remark 9.71, line 120, by:

   > The proof of Theorem 9.68 suggests seeking an argument that uses the arithmetic of both presentations for general realizations without a representative of \(t\); no such argument is established here. Example 9.70(a) shows that the separate orbit tests on proper principal lower intervals are insufficient.

2. **Make the proof-status distinction explicit in the inserted text.** After `v24.md` line 17, add:

   > Theorems 9.63, 9.64 and 9.68 have written proofs using previously established computer-assisted results; they are not independent of those computations. Theorem 9.67 proves the conditional implication from (TW), not (TW) itself. Observation 9.69 and the census assertions in Examples 9.70 are finite computational evidence.

   In the introductory status table, separate Definition 9.65 from Observation 9.69: the former is a definition, not a computed result. The status paragraph already present at `branch.md` line 23 is satisfactory.

3. **Update the review provenance after incorporating this report.** The statements that the branch text and shortened proof are unrefereed—`v24.md` lines 7 and 10, and `branch.md` line 3—will then be stale. Suitable replacement wording is:

   > The written branch proof and the shortened proof of Theorem 9.68, including its lemma, were reviewed in the REQ-343 referee report and accepted with the listed corrections.

   Preserve the qualifications “not in Lean” and “not checked by a human.” Remove or replace the completed review task at `v24.md` line 130.

   If this review’s computations are added to line 106, retain the distinction:

   > The complete rank-five table was independently reproduced in the REQ-343 review. That review also reproduced a 194-point rank-six sample; the complete rank-six table remains a single-program computation.

4. **Correct the stale rank bound elsewhere in `paper.md`.** The published text of Remark 9.59, line 619, still says:

   > Conjecture 9.39 is open in rank seven and higher.

   Replace it by:

   > Conjecture 9.39 is open in rank eight and higher.

   This is required for consistency with Theorem 9.61 and Remark 9.71.

The new verification artifacts are `verify343.py`, `lemma343.py`, `branch343.py`, and `census343.py`, with their JSON outputs and logs. The proof assertions checked here passed. The complete rank-six census, the large earlier branch-check totals, and the unrestricted all-case assertion inside Example 9.70(b) remain explicitly outside this review’s independent recomputation scope.