# Reconciliation with the source reports

This file records every error, gap or discrepancy between the source reports (ANS-257, ANS-259, ANS-261, ANS-263, ANS-265 in `../../reviews/`, with their referee reports ANS-258, ANS-260, ANS-262, ANS-264, ANS-266, ANS-267) and the paper, including those found while writing the paper. Written by Anthropic Claude together with the paper; not refereed. No human has checked it. Numbering of the paper is used on the right.

## A. Errors and gaps found by the referees of ANS-265 (already corrected in the source by the coordinator; built into the paper)

| # | Source | What was wrong | Found by | In the paper |
|---|---|---|---|---|
| A1 | ANS-265 Lemma P | "shape(T') = shape(T) by [P4, 1.2]" is false for $\deg T=2$ ($\langle u^2\rangle$ and $\langle uv\rangle$ have isomorphic two-element intervals). The lemma stays true: an atom maps to an atom. | ANS-267 (Codex) | Lemma 6.2 treats $\deg T=2$ separately. |
| A2 | ANS-265 Lemma S | The recolouring reduction needs $\deg B\ge3$; for $\deg B=2$ there is no colour bijection. | ANS-267 | Lemma 6.11 treats $\deg B=2$ separately. |
| A3 | ANS-265 Prop. 4.4(a) | "blocks properly dividing $u^2v$ are excluded" had the divisibility reversed (it would exclude the permitted neighbours $u^2$, $uv$). | ANS-267 | Proposition 6.9(a): proper *multiples* of $u^2v$, by Proposition 6.8. |
| A4 | ANS-265 Props. 4.1, 4.2 | The upper-cover lists needed the conventions $c\ne u$, $m$ arbitrary of degree 2, each cover counted once ($c=u$ changes the counts). | ANS-267 | Stated before Proposition 6.6. |
| A5 | ANS-265, 261, 263 | Lemmas P, R, Theorem W and the interval part of $N$ were labelled "proof" although they use the finite base of Theorem C (resp. R2). | ANS-267 | Table of Section 1.3 and the marks of each statement name the dependence. |
| A6 | ANS-265 summary | "$\alpha$ is a product of twin exchanges" suggested that exchanging each bad twin pair suffices; in $\langle u^2v,uv^2\rangle$ the needed automorphism also moves non-twin elements. | ANS-267 | Theorem 1.2 says "automorphisms of the small components". |
| A7 | ANS-265 Theorem A, case (4) | The identification of the images of $\mathrm{LC}(\langle u^4\rangle)$ omitted why $\Phi(\langle u^2\rangle)=\langle w^2\rangle$. | ANS-266 (Claude) | Theorem 6.5, case (4). |
| A8 | ANS-265 Prop. 4.2 | The exclusion of $\langle u^3,u^2,u^2\rangle$ needed the two-sided count $a_x=a_y+e_y$, $a_y=a_x+e_x$. | ANS-266, ANS-267 | Proposition 6.7. |
| A9 | ANS-265 Prop. 4.4(b), S2 | Two uses of Lemma P were not cited. | ANS-266 | Propositions 6.9(b), Lemma 6.4. |

Also from ANS-267: the unqualified statement "every isomorphism from a small component to any partner can be repaired by an automorphism" is false ($\downarrow\langle u^3,u^2\rangle\cong\downarrow\langle u^4\rangle$: the top changes from non-simple to simple); the hypothesis "all bad elements form crossed twin pairs" is needed. Lemma 6.13 states it; the verifier counts 44 isomorphisms, 38 eligible, 38 repaired.

## B. Gaps found by the formalizations and earlier referees (corrected in the sources)

| # | Source | What was wrong | Found by | In the paper |
|---|---|---|---|---|
| B1 | ANS-257 Theorem 1 ((c)⇒(b)) | The existence of different groups $A\in P$, $B\in Q$ with equal sums, and the nonemptiness of $S,T$ (blocks are nonzero), were left implicit. | Lean formalization (`Intervals.lean`) | Theorem 2.4: remove common groups first; nonemptiness argued. |
| B2 | ANS-261 Theorem W step 3 | Lemma LC does not apply to the bottom element $\langle\,\rangle$ (it has no member). | Lean formalization (`IntervalRigidity.lean`) | Proposition 3.4 treats $\langle\,\rangle$ separately. |
| B3 | ANS-261 Theorem W | "ψ is a colour bijection on every maximal block" is false for degree-two blocks ($\psi(ab)=a^2$ in $\langle ab\rangle^k\cong\langle a^2\rangle^k$). | ANS-262 (Claude) | Corollary 6.12: colour bijection on maximal blocks of degree $\ge3$. |
| B4 | ANS-259, ANS-263 | Conjecture A′ (four rules suffice) false at degree 11. | ANS-263 (author), Lean | Proposition 7.1. |
| B5 | ANS-257 Conjecture A | Superseded (the listed shapes were too restrictive for R3; ANS-259 §3). | ANS-259 | Mentioned in Section 1.5 only. |

## C. Points found while writing this paper (not in any referee report)

| # | Source | Issue | Resolution |
|---|---|---|---|
| C1 | ANS-265 Prop. 4.2, branch "shape$(C_1)\notin X$" | The argument uses a colour bijection $\sigma$ on $V_{C_1}$ from Lemma P. When $C_1=u^2$ (degree 2, shape $(2)\notin X$) no such $\sigma$ exists (the same degree-two issue as A1, at a second place that the repair of Lemma P did not cover). The conclusion is unaffected: then $s=q$ and the component is $\langle u^4,u^2\rangle$ directly. | Proposition 6.7 treats $C_1=u^2$ first and uses $\sigma$ only for $\deg C_1\ge3$. |
| C2 | ANS-265 Prop. 4.2, branch $C_1=u^2c$ | "By the same count $\Phi(s)$ is simple of shape (4,1)" needs that $\Phi(\langle u^2c\rangle)=\langle w^2e\rangle$ with $e\ne w$; this was not said. | Proposition 6.7: it lies above $\langle w^2\rangle$, and $V_{(2,1)}\not\cong V_{(3)}$. |
| C3 | ANS-265 Prop. 4.2 | That the member divisible by $u^4$ is not $u^4c$ was used without comment. | Proposition 6.7: excluded because $\langle u^4c\rangle\notin\downarrow x$. |
| C4 | ANS-265 Lemma 0(ii), Theorem A | The list of all twin pairs (three types) was used (e.g. "$\langle wv,wv\rangle$ has no simple twin", "a simple twin of $\langle m_1,m_2\rangle$ exists only for $\lbrace a^2,ab\rbrace$") but not proved in one place. | Lemma 3.3(iv) with proof. |
| C5 | ANS-265 main theorem | "A twin pair of a small component lies in $\downarrow K$" was justified by "monomials of $K$ only enter blocks of $K$"; the precise reason is Theorem 2.2 (a non-unit monomial dividing a member of $K$ packs only into members of $K$). The referees (ANS-266, ANS-267) gave the same repair. | Proof of Theorem 1.2. |
| C6 | ANS-259 Corollary F1 / ANS-261 | The family-1 classification follows directly from the partner table of Theorem C; the sources proved it separately by counting. Both proofs agree. | Corollary 4.3, proved from Theorem 4.1. |
| C7 | ANS-261 Theorem C, degree 6 | The source listed "four candidates of equal size" counting $\lbrace a^3bc,ac\rbrace$ and $\lbrace a^3bc,ab\rbrace$ separately; up to renaming colours there are three. | Theorem 4.1 says three; `check_C6`. |
| C8 | ANS-265 §1 | The mass-14 targeted survey used an implementation of $N$ without its second operation; the source explains why this did not matter (only connected inputs). Not used in the paper. | Not used; the paper's replay uses the full $N$ (degree $\le8$). |
| C9 | ANS-257 §3 | Unique direct product decomposition (Hashimoto 1951) was quoted to justify comparison at the factor level; we did not open the reference. | Not needed: Theorem 1.1 is proved directly for disconnected $x$. |

No error that changes a statement of the sources was found while writing. The AI referee of version 1 of the paper (ANS-268) found that two summary sentences of the paper repeated B3 ("a gluing is a family of colour bijections") and omitted bijectivity; corrected in the paper.

**Added 2026-12-16 15:48 JST by the coordinator (after ANS-268).** (i) Definition 1.0′ required $v\ne u$ also for $\varepsilon=0$; read literally with a one-element set of colours, $u^3$ would then be in normal form and Theorem 1.1 would fail for $\langle u^3\rangle$ and $\langle u^2,u^2\rangle$. Found while formalizing the normal form in Lean; the definition now says that for $\varepsilon=0$ no second colour is needed. (ii) Proposition 5.5 is now proved in Lean (`../../lean/ClassificationNormal.lean`); the table in Section 1.3 is updated. These edits were not refereed.

**Added 2026-12-16 17:57 JST by the coordinator (version 2).** Theorem 1.1 is now proved in Lean without hypotheses (`../../lean/ClassificationTheorem.lean`). Apart from the wording of Definition 1.0′ described above, the formalization found no error in the paper. Version 2 changes only the statements about what is formalized; these changes were not refereed.

**Added 2026-12-16 18:25 JST by the coordinator (version 2).** Corollary 2.5 as written in version 1 fails when the ambient multiset is empty: the partition of the empty multiset and the one-block partition of a one-element multiset both have a one-element upper interval, but their types are () and (1). The hypothesis "s, t nonempty" is now stated. Found independently by the two AI workers who formalized the corollary. Nothing else in the paper uses this case.
