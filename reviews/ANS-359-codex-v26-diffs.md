# REQ-359: Confirmation of the revisions

**Verdict: CORRECT. All requested repairs are applied, and the new arguments are valid. No unresolved GAP or WRONG claim was found in the changed mathematical passages.**

References below use **H** for `handrank4_v3.md` and **L** for `propertyL_v2.md`, the versions submitted for this review (now [`handrank4.md`](../papers/general-intervals/handrank4.md) and [`propertyL.md`](../papers/general-intervals/propertyL.md), with later changes of presentation only). This review concerns the changed parts only. **PROVED** means justified by written arguments relative to the cited inputs, including the retained computer-assisted results of [P5].

| Changed passage | Verdict | Reason |
|---|---|---|
| H:621, Section 4.3.3: isolated vertex \(bc\) | **CORRECT — PROVED** | E2 and E3 are excluded directly; Lemma S excludes E1 to \(aaa\). E1 to \(aa\) would make \(\{aa,bc\}\) bad, contradicted by Lemma M applied to the rank-three family \(\{aa,aa,bc\}\). The former unsupported second-neighbour assertion is removed. |
| H:710: Case IV with \(e\) | **CORRECT — PROVED** | The map is now correctly \(\beta^{-1}\): it sends the primed mark \(xe\) to \(vw\). The remaining argument forces \(R=\{ppp,pv,pv\}\), hence \(W=p^5v^2\), contradicting the atom \(vw\). |
| H:20–24, 749–768: input inventory and dependency table | **CORRECT** | The additions identify Proposition 3.7, the explicit small-map data, Lemma 5.1, and the foundational Theorems 3.3 and 3.5. Theorems 2.3 and 9.9 are explicitly listed for the optional second proof. Computations retained inside [P5] are distinguished from the discarded general-interval enumerations. |
| H:780: proposed Remark 9.89(b)(c) | **CORRECT** | The wording accurately limits the claim to the proof of Theorem 9.84, retains the computer-assisted [P5] inputs, and describes the rank-four through rank-seven classifications as corroborations rather than premises. |
| H:73–85: Lemma 1.2 and second proof of Step 3 | **CORRECT — PROVED** | The cited rank-three classification, local gluings, automorphism groups, and boundary criterion supply all required assertions; details below. |
| H:12, 543–545, 735, 752–753: separation of the \(n=6\) dependency | **CORRECT — PROVED** | Part 4 uses the paper’s Theorem 4.1 only for \(n=5\), in Lemma 4.2. The \(n=6\) case enters through `lifting.md`, Theorem B, at \(|y|=1,\ |W|=6\), and for larger \(|W|\) through the paper’s induction in part (v). |
| H:38–42: Lemma 0.1 | **CORRECT — PROVED using [P5]** | Normalization, Theorems 1.1 and 1.2, and Proposition 3.7 give exactly the stated colour rigidity. All five replacement sites satisfy its hypotheses. |
| H:252: supplement to Lemma 2.8 | **CORRECT — PROVED** | The lower-cover argument fixes the required families, including the possible twin case; details below. |
| H:724: transport of mark-moving automorphisms | **CORRECT — PROVED** | Proposition 2.9 transports the model automorphism to every presentation with its actual mark. |
| L:249, 255: Proposition 5.7 wording changes | **CORRECT — PROVED relative to its existing inputs** | The exceptional class is correctly attributed to \([\hat0,u]\). The U3 argument now explicitly uses the rank-four pair belonging to the cover \(u_p=q(A_t+p)\). |
| L:306–314: Proposition 6.2 | **CORRECT — PROVED** | The argument establishes the general one-atom statement without assuming reducedness, L, or sum-freeness. It repairs both the former bounded justification and the corresponding summary at L:21. |

**Lemma 1.2 and the second proof.** Theorem 9.27(3) ensures that both presentations belong to the same indicated kind. For two copies of \(B_3\), all realization classes on both sides are pairs, so Theorem 9.9 applies. For A and B/C, Theorem 9.13 supplies a local-gluing isomorphism between the presentations; every source automorphism is also induced by a local gluing.

For D and E, choose such an isomorphism \(\gamma\) and set \(\sigma=\gamma^{-1}\beta\). The hand argument in ANS-273, lines 293–334, establishes the claimed automorphism groups and local-gluing subgroups. In E, the two boundaries are precisely the two triangles of \(K_4\) minus an edge, so every automorphism permutes them. In D, boundary preservation is equivalent to fixing the mark. Theorem 2.3 gives the diagram lift of a local gluing, and Theorem 9.41(3) gives the remaining extensions. There is no circular use of Proposition 9.43 or the rank-four classification.

**Lemma 0.1 and its applications.** A source shape outside \(X\) admits no normalization step. A gluing to \(N(F)\) forces \(N(F)\) to have one member; since every actual normalization step increases the number of members, \(F\) was already simple and normal. The only single-member exception in [P5, Theorem 1.2] is the excluded shape \((5)\). Proposition 3.7 then makes the given isomorphism a colour bijection. This covers H:472, 511, 518, 601 and 640.

**Lemma 2.8.** Fixing \(u\) fixes its unique atom \(k\); fixing \(u+r\) then fixes \(r\). Inductively fixing the lower covers fixes \(k+m\), \(k+r\), \(m+r\), and \(k+m+r\), unless a simple twin can be exchanged with one of them. The twin classification excludes that exchange: the cube twin \(u\) is already fixed; the only possible \(z^2v\) group is \(h\) in \(C_3\), whose twin cannot be one of these families; and no \(z^4\) group occurs. Thus the extension fixes the lower covers of \(A\) and \(R_A\) as claimed.

**Proposition 6.2.** From equality of the atoms represented by pairs \(A,B\),
\[
\{\sigma(A)\}\uplus B=\{\sigma(B)\}\uplus A.
\]
If the sums differ, \(\sigma(A)\) must occur in \(A\), contradicting positivity. Cancellation therefore gives \(A=B\). A unique nonsquare pair permits only its repeated copies. A unique square pair forces every group to be monochromatic, and the merged values \(jc\) determine its multiplicities. Hence \(q\) is injective; Lemma 1.1 makes it an order isomorphism. Every interval with at most three elements therefore has its diagram determined by the interval, proving the claimed minimality.

**Numerical corroboration, separate from the proofs.** I wrote and ran `check_revisions.py` from the multiset-partition definitions. Among all **11,904 pairs with scalar values in \(1,\ldots,5\) and one through six entries**, the 2,615 one-atom cases and 461 no-atom cases all had injective \(q\). Six rank-three presentations reproduced the claimed automorphism and boundary-preservation counts, including D: \(6\) automorphisms, \(2\) boundary-preserving; E: \(4\), all boundary-preserving.

No further repair is required. No network access or Lean execution was used; historical large enumerations were not rerun.