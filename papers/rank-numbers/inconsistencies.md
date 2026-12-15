# Reconciliation with the source reports

The source reports (ANS-191, ANS-201, ANS-212, ANS-218, ANS-220, ANS-222, ANS-224) were treated as drafts. This file lists every disagreement, correction or change of wording found while consolidating them, and how the paper resolves it.

## Corrections made by the referees (carried into the paper)

1. **Kernel-preservation domain (ANS-201, line 560; ANS-212).** ANS-201 stated the kernel-preservation conjecture for "log-concave inputs supported on positive indices". Under the inequality-only definition this is false: $\beta=(2)$, $x=e_1+e_5$ gives $(1,2,1,0,15,6,1)$. The paper requires interval support (class $\mathcal C$) and states the counterexample as Proposition 3.2(a).
2. **Lemma 1 of ANS-218 (ANS-220).** The lemma silently used $K(0,r)=0$. Lemma 3.1 states the hypothesis.
3. **Index $0$ (ANS-218 lines 8 and 51; ANS-220).** ANS-218 labelled "with index 0 adjoined, (WY) fails exactly when the core row is not LC" as PROVED. Only "core row not LC implies failure" is proved; the converse is a computation (author: 4 cores; referee: 138 shapes of mass at most 10, $k\le30$). Proposition 3.2(b) separates the two; the verifier reproduces the 138-shape computation, which in version 2 makes the converse computer-assisted for these shapes (item 22).
4. **Real-rootedness witness (ANS-218; ANS-220).** ANS-218 cited core rows; the relevant witness is the kernel output $W_\bullet(3,1)=(1,3,2,1)$, whose cubic $t^3+2t^2+3t+1$ has discriminant $-23$ (Proposition 3.2(d)).
5. **Citation of Stirling log-concavity and of Ahmia–Belbachir (ANS-220).** Added (Section 1.2; [L68], [H67], [AB20]).
6. **"No linear kernel for a doubled colour" (ANS-222 lines 13 and 139; ANS-224, GAP).** An unproved negative statement. The paper says only that the construction of Theorem 2.4 does not carry over directly and explicitly does not claim non-existence (Section 10.2).
7. **Count of $M_1$ coefficients (ANS-222 table; ANS-224).** ANS-222 said 68; the correct number of nonzero coefficients is 67 (the source file stores one zero entry). The verifier recomputes 67.
8. **Exception list for the settled positions (ANS-222 line 95; ANS-224).** The exceptions at $k=n-1$ and $k=n-3$ were missing. Corollary 6.5 lists them.
9. **Uniform bound in the source implementation of Theorem B (ANS-222 `bottomk.py`; ANS-224).** A dictionary-key collision evaluated one upper bound with the wrong normalization. The corrected source run and the referee's re-implementation give the same thresholds; our independent engine also gives thresholds $6,10,14,18$, the same numbers of exactly decided shapes ($82, 624, 3{,}653, 18{,}246$) and the same exceptions.
10. **Column log-concavity (ANS-222 line 138; ANS-224).** It is necessary for preservation itself, not only for (WY) (Proposition 3.2(c)).

## Differences between the paper and the sources found during consolidation

11. **Type counts in Theorem 6.4.** The source counts $281, 2{,}059, 12{,}021, 59{,}849$ types; our engine processes $308, 2{,}286, 13{,}148, 64{,}676$. The split differs: the source assigns coordinates in nondecreasing order with one common lower bound for the remaining coordinates (the referee of this paper, ANS-227, reproduced the source counts exactly with that bookkeeping), while our engine lets different coordinates carry different lower bounds. Thresholds, exactly decided shapes and exceptions coincide.
12. **Justification of the first bullet of Theorem C.** ANS-222 lists the four consequences of the hypothesis; ANS-224 justifies the first via $\ln k!+(k+1)\ln(k+1)\ge k\ln2$. The paper uses the shorter $d/k\ge\ln((k+1)!)\ge\ln 2+\ln k!$. Same statement.
13. **Upper half of one-colour rows (new in the paper).** The sources describe the one-colour failures computationally ($n\le2000$). The paper adds Theorem 8.1(b): for $n\ge2r+2$, LC at $k=n-r$ fails iff $r$ is odd and $r\le25$, from $p(n,k)=p(n-k)$ for $k\ge n/2$ and the DeSalvo–Pak/Nicolas theorem. This is consistent with every row of the ANS-191 table (the table's first values of $n$ are $2r+2$ or smaller, the smaller ones being lower-half failures). ANS-218 mentioned this explanation informally; as a theorem it was checked only by the referee ANS-227 (same model family).
14. **Corollary 5.2 does not need Theorem 4.1.** ANS-222 derives "every core of mass at most 22" via composition. For the rows $W_\bullet(\lambda)$ it suffices to apply the identity with $\beta=c(\lambda)$, which has all parts at least two; Theorem 4.1 is needed only for statements about $K_\beta$ with simple colours in $\beta$. The paper keeps both.
15. **Literature attributions.** ANS-218 cites Harper (1967) for real-rootedness of the Touchard polynomials; ANS-191 gives the elementary induction. The paper also cites Lieb (1968), who proved log-concavity of $S(n,\cdot)$ directly. ANS-191 read the abstract and HTML of arXiv:2610.14084; ANS-218 read only a search description; this paper read only search-level descriptions. All three treat it as unverified, and no result depends on it.
16. **Prefix-count records.** ANS-218 stores the count for $(1)$ as the second entry of a pair "(3, 4)"; the referee record and ANS-222's re-run store 4. All records agree after this reading; there are no conflicts among the 1,294 kernels.
17. **Prior formulas.** The slot-Burnside formula (Proposition 2.2) is attributed in the sources to ANS-201. Sprittulla (2020) gives formulas for unordered factorizations into $k$ parts as sums over partitions of $k$, probably equivalent; we read only the abstract. The paper says so.
18. **Ranges quoted.** The paper replays: all shapes of mass at most 22 (fast) / 30 (full), $(n)$ for $n\le2000$, $(a,b)$ for $a,b\le50$ / $100$. The mass-30 range coincides with the independent recomputation of ANS-201; the full-mode run reproduces its counts of 171 failing shapes and 262 failed positions (see `verification_summary_full.txt`). Larger ranges (mass 40, two colours to 400 or 200, family scans) are quoted as computation only.
19. **The bottom engine's one-colour range.** ANS-224 checked one colour up to $a\le6000$; the verifier checks $n\le2000$. The paper states the verifier's range.
20. **Theorem E coverage.** ANS-222 states 925 cores for masses 13–22 and $41\le a\le120$; our count of distinct certified kernels, including ANS-218's, is 1,294, matching the union of the record files.

## Changes in version 2 (after the referee report ANS-227)

21. **[G10] misidentified in version 1.** It is Griffiths–Mező (two authors), and it treats exactly the rows $(a,1^j)$ ($S_r(n,k)=W_k(r,1^{n-r})$). Its full text has formulas only (recurrence, generating functions), with no log-concavity, unimodality or real-zero statement. Paper updated; the recurrence is now checked by the verifier.
22. **"138 cores" in version 1** was wrong: 138 is the number of all shapes of mass at most 10; there are 41 cores.
23. **Section 5.1 normalization.** Version 1 said "multiplied by $L$"; the integral object is $L^2P$ (the verifier always used $L^2$).
24. **Section 6.4 description.** Version 1 said "replaced by its value at $M$"; the code always used the majorant (6.5) at $M$. The literal reading would be unsound.
25. **Abstract.** Version 1 called $k=n-1$ computer-assisted and the exception lists finite; $k=n-1$ is proved (Theorem 6.2) and the exceptions at $n-1$, $n-3$ are infinite families.
