# Referee report for REQ-369: `moves33.md`

**Verdict: CORRECT.** The frozen Section 33 faithfully incorporates the mathematical corrections in ANS-364–368 and [`review366.md`](ANS-366-claude-review.md). The reorganized proofs are valid, including Proposition 33.6, Lemma 33.9, Propositions 33.14–33.15, and Step 5 of Theorem 33.20.

Theorem 33.20 establishes that **the given map itself is a single move (B′)**, without (K). The computational qualifications and remaining open questions are correctly distinguished from proved results.

I found no mathematical **WRONG** assertion or unresolved proof **GAP** in the stated results. Two optional wording clarifications appear below.

All line references are to the frozen `moves33.md` (now Section 33 of [`moves.md`](../papers/general-intervals/moves.md)). **PROVED** identifies conclusions checked by mathematical argument; **NUMERICAL** identifies finite computations.

## 1. Item-by-item verdicts

| Item | Lines | Verdict |
|---|---:|---|
| Status and attribution | 3 | **CORRECT** as mathematical provenance; qualifications below |
| Conventions and shape facts (O), (S) | 11–16 | **CORRECT** |
| Lemma 33.2 | 18–20 | **CORRECT**, all three parts |
| Lemma 33.3 | 22–26 | **CORRECT**, including the additional term for (R+) |
| Example 33.4 | 28–30 | **CORRECT**; independently recomputed |
| Lemma 33.5 | 32–36 | **CORRECT** |
| Proposition 33.6 | 42–70 | **CORRECT**, all shapes and all three conclusions |
| Corollary 33.7 | 72–74 | **CORRECT**, with its stated realization-class hypothesis |
| Definition 33.8 | 76 | **CORRECT** |
| Lemma 33.9 | 78–86 | **CORRECT**, including the shortened argument |
| Example 33.10 | 88 | **CORRECT**; independently recomputed |
| Lemma 33.11 and its dependency warning | 94–102 | **CORRECT** |
| Lemma 33.12 | 106–127 | **CORRECT** for all four shapes |
| Theorem 33.13 and comparison | 129–139 | **CORRECT**; G1–G3 are addressed |
| Proposition 33.14 | 147–165 | **CORRECT** |
| Proposition 33.15(1) | 169–178 | **CORRECT**, allowing T3b elsewhere in \(X\) |
| Proposition 33.15(2) | 170–178 | **CORRECT**, for mixed T2/T3a/T4a sets |
| Examples 33.16 | 180–185 | **CORRECT**; both independently recomputed |
| Lemma 33.17 | 189–206 | **CORRECT**, including repeated classes and pair blocks |
| Corollary 33.18 | 208–210 | **CORRECT** |
| Example 33.19 | 212 | **CORRECT**; independently recomputed |
| Theorem 33.20, construction and Steps 1–7 | 214–234 | **CORRECT** |
| Consequences 33.21 | 236 | **CORRECT** |
| Computation descriptions 33.22 | 240–248 | **CORRECT** as qualified reports of bounded computations |
| Open list | 250–255 | **CORRECT**; optional scope clarification below |

## 2. Faithfulness to the earlier corrections

**CORRECT — PROVED.**

The relevant corrections have been retained:

- **ANS-364:** Lemma 33.3 asserts constancy of the aggregate contribution. Example 33.4 explicitly demonstrates cancellation between two unit changes. The unsupported inference about every individual change has disappeared. The decoding dependency, content argument, and stronger singleton T2 obstruction are preserved.
- **ANS-365:** Proposition 33.6 includes all four shapes. The repeated-member cases are valid. Example 33.10 says “a small pair” and expressly disclaims checked minimality. The earlier theorem with (K) is identified as a weaker result.
- **ANS-366 and [`review366.md`](ANS-366-claude-review.md):** The deletion argument retains full equivalence reflection. The proof specifies the same unit on both sides, handles its empty lower element, uses the repaired comparison of sums, and explains why the constructed families are not realizations.
- **ANS-367:** Line 139 correctly restricts the all-shape shared-expansion conclusion to groups that actually occur as realization classes. The T3b counterexamples are included. The restricted overlap predicate used by `testJ2.py` is explicitly described. The T4a overlap theorem is retained.
- **ANS-368:** Lemma 33.17 expressly requires \(V\ne\varnothing\). Theorem 33.20 uses connected components and removes (K). The T4a kernel case remains open. T3b’s failure of \((*)\) is distinguished from the unresolved extension of the single-(B′) conclusion.

No superseded assertion has been restored as a theorem.

The mathematical content associated with every `[refereed]` label is supported by the cited reports and the present confirmation of the rearranged proofs. The separate review of ANS-366 is documented in [`review366.md`](ANS-366-claude-review.md). I have not independently audited a separate historical record for every attributed Claude recheck; that limitation concerns historical attribution, not the mathematical verdict.

## 3. Reorganized proofs

### 3.1 Proposition 33.6: merged proof and claim (D)

**CORRECT — PROVED, lines 50–70.**

For \(|z|=1\), the unit analysis establishes precisely what the balance calculation needs: every unit occurring in exactly one rewritten family is a singleton pair unit. Its image is also a singleton pair unit, so its contribution to the balance difference is zero.

Claim (D) also handles multiplicities correctly. If a group has different multiplicities in the two rewritten families, it cannot belong to a common unit: (U1) would require that unit to account for all its occurrences in both families. This includes the T3a case with two equal expansion members.

Consequently,
\[
|X'\cap R'_4|-|X'\cap R'_2|
=-1-[C''\in X]+[C''+z\in X].
\]
Condition (N2) excludes the value \(-2\).

In the zero case, the two differing images are pairs. Their distinctness uses decoding injectivity and the realization bijection, as required by the earlier correction. The subsequent content identity distinguishes the apex multisets, giving item 3.

For \(|z|=2\), the displayed exclusions of shaped \(C''+z\) are exhaustive. Every changed member overlaps the opposite family, so no unit distinguishes the families. Balance gives \(-1\). Thus the merged proof covers both choices of expansion member for T3b and T4a.

### 3.2 Lemma 33.9: shortened propagation proof

**CORRECT — PROVED, lines 80–86.**

Under the assumption of no crossing,
\[
|\Delta_i|\ge 2|A_i|.
\]
These are occurrence counts, so equal expansion members cause no exception.

In the zero case, both differences have size one, forcing \(A_2=A_4=\varnothing\), contrary to Proposition 33.6(3).

In the \(-1\) case, condition (b) gives the bounds
\[
|\Delta_2|\le2,\qquad |\Delta_4|\le1.
\]
Together with
\[
|A_2|=|A_4|+1,
\]
these force one disappearing expanded class and no appearing expanded class. Its expansion exhausts the two-member difference. Cancelling common expansions then gives
\[
N_4=N_2+\{Q\}.
\]
The original realizations differ only by replacing \(g'\) with \(Q\). Equality of their contents forces \(g'=Q\), contradicting their respective membership and nonmembership in \(X'\).

The proof uses numbers of family members, not sizes of the groups. It therefore remains valid when a differing kernel image is not a pair.

### 3.3 Lemmas 33.11–33.12 and Theorem 33.13

**CORRECT — PROVED, lines 94–139.**

The three presentation gaps identified in [`review366.md`](ANS-366-claude-review.md) are addressed:

- **G1:** Line 98 identifies the same unit in both rewritten realizations. The stated value for the empty argument agrees with every lower-poset isomorphism sending bottom to bottom.
- **G2:** Lines 135–137 use multiset membership and the exclusions \(s\ne\sigma(a)\), \(s\ne x\), rather than requiring a total ordering of vector values.
- **G3:** Line 135 explains non-realization through the ungrouped value in \(W\) and the absence of such values from \(y\).

The use of \(\mathrm c_{\mathrm{full}}\) in Lemma 33.11 is legitimate and essential to the unit case. No cancellation property for transported rewritten equivalence is assumed.

The source table and complement comparisons in Lemma 33.12 are exhaustive. The two exceptional arithmetic coincidences are correctly excluded using sum-freeness.

### 3.4 Proposition 33.14 via source uniqueness

**CORRECT — PROVED, lines 149–163.**

Lemma 33.12 directly supplies the absence of both expansion members from \(e_X(R_0)\).

The unit argument makes \(C\) and \(h\) kernel groups. After the target exchange, the unit occurrence statuses agree. Moreover, \(D\) and \(E\) cannot belong to a common unit because their multiplicities change. Thus the displayed pulled-back exchange is justified.

The newly supplied \(h\) forces source \(g\). Its other expansion occurrence must therefore also appear. Since neither occurrence was present initially, the second must be \(e'\). This is impossible because \(e'\) properly contains the group \(d\), whereas the required expansion member is a pair.

For T3a this argument correctly requires two occurrences of the same pair.

### 3.5 Proposition 33.15: combined T4a proof

**CORRECT — PROVED, lines 174–178.**

The combined proof establishes both statements.

For part 1, any shaped \(C\) containing two copies of \(u\) has apex \(u\), so \(uu\in\varepsilon(C)\), including when \(C\) has shape T3b. For part 2, every pair subgroup of a T2/T3a/T4a group belongs to its expansion. Source uniqueness excludes \(C\in X\) in either case.

The remaining exchange argument is valid. Its sole surviving possibility is
\[
g=u^4,\qquad h=u^2,\qquad e'=\bar h=u^3.
\]
Then \(d\subsetneq u^3\), with \(d\) a group, forces \(d=u^2=h\), contradicting its absence from \(e_X(R_0)\).

The two statements retain their distinct scopes; neither has inadvertently replaced the other.

## 4. Lemma 33.17 and Theorem 33.20

### 4.1 Union lemma

**CORRECT — PROVED, lines 196–204.**

Cancellation occurs in the ordinary sum-free system, where (E) applies. The reduced restrictions have the stated one-sided form in every block.

If the first restriction is nonempty and proper, its packing leaves an entirely unused class \(Q\) of \(V\). The sum-preserving replacement construction preserves \(Q\), so (U1) forces all of \(V\) into the new realization.

For the chosen occupied block, the opposite restriction is empty. Therefore every required copy of \(E\) in the new realization must come from an unchanged, entirely unused class of the original realization. There are too few such copies: zero for a full unit block, or \(n_i-j<n_i\) for a pair block. This proves the claim, including multiplicities.

Restoring the common subfamily gives exactly (U2).

### 4.2 Theorem 33.20, Steps 1–4

**CORRECT — PROVED, lines 216–226.**

Source uniqueness gives simultaneous occurrence along every graph edge and hence throughout each connected component.

The arguments for (U1) on both sides exclude additional overlapping occurrences. In the target kernel case, a class properly containing \(\psi(p)\) would pull back to an unexpanded source class overlapping \(g\), contrary to \((*)\).

The target closure has the non-overlapping unit blocks and pair blocks required by Lemma 33.17. T3a’s repeated pair is counted twice.

### 4.3 Step 5: locality with arbitrary unit maps

**CORRECT — PROVED, line 228.**

The relevant decomposition is
\[
f=f_\kappa+f_0,\qquad
f_\kappa=f|_{\tilde U_\kappa}.
\]

After rewriting, every member of \(f_\kappa\) belongs to a unit in \(\kappa\), or is an assigned kernel expansion pair.

Conversely, \(e_X(f_0)\) contributes to neither category:

- An expanded member outside \(\kappa\) cannot contribute to a unit in \(\kappa\), since that would create a connecting edge.
- It cannot share an assigned kernel pair, by \((**)\).
- An unexpanded member contained in a unit member in \(\kappa\) would already belong to \(f_\kappa\): that unit member is either a retained source class or an expansion pair contained in a source \(g\in\kappa\).
- An assigned kernel pair itself is likewise contained in such a \(g\).

Thus no original unit receives contributions from both pieces. This justifies additivity across this particular split even though the local maps \(a_j\) need not act member by member.

Target kernel images, assigned target pairs, and other target units cannot introduce an outside contribution into the closure. Therefore
\[
\alpha(f)|_{\tilde V_\kappa}
=\alpha(f_\kappa).
\]
The lower-set isomorphism follows from the global order isomorphism and its image of the closure top.

**Optional clarification:** insert “No original unit receives contributions from both pieces, so the formula for \(\Phi\) is additive across this split” before the concluding restriction identity.

### 4.4 Steps 6–7 and the conclusion

**CORRECT — PROVED, lines 230–234.**

Target (U2), locality, and the inverse lower-set isomorphism give source (U2). This is not circular: Theorem 29.3 applies to the already-given move (R).

Retained units have unchanged restrictions under rewriting. The remaining kernel bijection inherits (a), the realization correspondence gives (b), and the reconstructed formula equals the original \(\alpha\). Condition (c) follows from that same map’s equivalence preservation and reflection.

The conclusion concerns a **single (B′) with exactly the given map**, not merely another connection between the presentations.

## 5. Computations, labels, and open questions

**CORRECT — scope and provenance, lines 240–248.**

The manuscript correctly records:

- the automorphism-only sampling and untested shapes and value \(-1\);
- the restricted overlap predicate in `testJ2.py`;
- bounded numbers of isomorphisms and incomplete time-limited census runs;
- the two-block restriction and deduplication in `testK3.py`;
- the T4a-admitting filter and skipped units in the closure tests;
- the changed sampling for modified maps, accepted-trial counts, skipped case, and absence of a direct order comparison;
- the separate bounded exhaustive check from ANS-368, without presenting it as proof of the general lemma.

The aggregate counts were **not independently repeated in this review**. Their transcription and qualifications agree with the supplied reports.

**CORRECT — open status, lines 252–255.**

- The two-sided case remains open.
- For T3b, \((*)\) is false, including for actual expanded realization classes. Failure of \((*)\) does not establish failure of the single-(B′) conclusion.
- For T4a, the kernel-image block \(\{tt,ttt\}\) is outside Lemma 33.17’s established hypotheses. The unresolved (U2) case is correctly identified.
- Requiring **every** T4a expansion to meet a unit correctly avoids the earlier quantifier ambiguity.

**Optional scope clarification:** begin Open item 2 with:

> “Allow shapes T2, T3a and T4a in \(X\), with \(X'=\varnothing\).”

This makes explicit that the stated extension is considering the addition of T4a to Theorem 33.20, without simultaneously admitting T3b.

## 6. Independent verification record

**NUMERICAL.** I wrote and ran `check.py` from the multiset definitions, without importing the author’s programs. Results are saved in `check_results.json`. The final execution exited with status zero.

| Example | Realizations | Groups | Families | Verification |
|---|---:|---:|---:|---|
| 33.4 | 2 | 13 | 71 | Both units; exchange map; all 5,041 ordered packing/equivalence comparisons |
| 33.10 | 2 | 6 | 12 | Exactly four diagram automorphisms; all are (N*); exactly two have the displayed canonical sets |
| 33.16(1) | 1 | 5 | 7 | Admissibility, (N*) conditions, and all 49 ordered packing/equivalence comparisons |
| 33.16(2) | 1 | 5 | 12 | Admissibility, (N*) conditions, and all 144 ordered packing/equivalence comparisons |
| 33.19 | 2 | 16 | 79 | (U1), failure of (U2), and the displayed equivalent-family witness |

These finite checks supplement the proof review. They do not extend the ranges of the aggregate computations in 33.22.

No network access, Lean computation, or external priority search was used. No novelty claim is made. Only the verification program and its results were written in the assigned working folder (now [`v28/referee/ans369/`](../scripts/general-intervals/v28/referee/ans369/)); no answer file was written.