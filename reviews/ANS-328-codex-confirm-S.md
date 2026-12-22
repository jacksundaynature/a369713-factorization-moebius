# REQ-328 — Confirmation of the corrected proof of (S)

**Final verdict: ACCEPT WITH LISTED CORRECTIONS**, for both Theorem 1 and Corollary 2.

All 14 corrections requested in ANS-326 have been incorporated. The revised mathematical argument works, conditional on its cited prerequisites. Two remaining corrections concern the normalization description and an omitted case in the supplied verification program.

Line numbers below refer to `S_proof_v2_frozen.md`, except where explicitly identified as program lines.

## 1. The 14 requested corrections

| No. | Status | Location and finding |
|---:|---|---|
| 1 | **DONE** | Lines 225–233: Lemma S assumes \(g\ne h\), is identified as an E1 lemma, and explains the unrestricted counterexample. |
| 2 | **DONE** | Line 223: Lemma V handles \(h=g'\) using Lemma M first. |
| 3 | **DONE** | Line 242: \(\{abc,abd\}\) is explicitly included. The program includes it at line 172. |
| 4 | **DONE** | Lines 237, 245–247, 289: C4 concerns proper parts and applies when its family equals \(R\). |
| 5 | **DONE** | Lines 257–261: the blanket completion assertion is replaced by the case-specific P2 argument. |
| 6 | **DONE** | Lines 278–280: equal partner atoms and different member occurrences are explicitly treated. |
| 7 | **DONE** | Line 103: the mixed-pair chain possibility is excluded by non-chainness. |
| 8 | **DONE** | Line 109: the global class-count argument proves uniqueness. |
| 9 | **DONE** | Lines 125–156: the deletion is specified, the N9 remainder is a pair, and Theorem 1.2 is applied after normalization where needed. R1 uses products of chains instead. |
| 10 | **DONE** | Lines 146–147, 156, 167: the inverse-normalized case has its actual content and deficit \(3\). |
| 11 | **DONE** | Line 172: \(v\ne w\) is established before the missing-colour contradiction. |
| 12 | **DONE** | Line 96: an extension supplied by (H′) is proved non-simple. |
| 13 | **DONE** | Line 297: rank zero and preservation of local marked diagrams are explained. |
| 14 | **DONE** | Lines 43–58 restore the restrictions and realizations in Lemma N; lines 317–330 list the dependencies. See the normalization wording correction below. |

## 2. Refereeing the revised arguments

**CORRECT — Shape of \(R\), R1 and R2, lines 117–120.** The inverse-normalization alternatives are exhaustive. In R1, rank at least five excludes two inverse triple replacements and an isolated \(u^2v\) replacement. In R2, the additional possibility is precisely
\[
R=\{(p^3)^i,u^3\},\qquad u\ne p,\quad \ell=2.
\]

**CORRECT — R1 coordinates, including every permitted choice of \(m\).** For N7 and N8, in the original factor coordinates,
\[
\{a',b'\}=
\begin{cases}
\{(n_1,n_2-2),(n_1-1,n_2-1)\},&m=\pi_2,\\[2mm]
\{(n_1-1,n_2-1),(n_1-2,n_2)\},&m=\pi_1.
\end{cases}
\]
These formulas hold whenever the indicated remaining pair is available. Step 1 requires deleting in a longer factor. Naming that factor second gives exactly line 136. When the multiplicities are equal, either deletion is valid, with the corresponding exchange of coordinates.

For N9 with \(i=1\), necessarily \(\ell\ge3\), and
\[
\{a',b'\}
=
\bigl\{
\{c^3\}\uplus(cx)^{\ell-2},
\{c^2\}\uplus(cx)^{\ell-1}
\bigr\}.
\]
Their coordinates are \((2,\ell-2)\) and \((1,\ell-1)\), as asserted.

**CORRECT — Steps 1–3, lines 122–158.** Product-of-chains rigidity supplies the stated inverse images in R1. The R2 automorphism and inverse-normalization cases are handled correctly. F2 leaves exactly the listed common-cover candidates; each lies below \(R\) or has an impossible realization completion.

**CORRECT — N10(a)–(c), lines 160–184.** The fibre argument supplies equal content and equal sum multisets without assuming memberwise action of the lift. The three cases exhaust the possibilities for \(A\), including \(a=b\) in (c), and their contradictions are valid.

**CORRECT — Lemma P2, lines 253–261.** The case-specific argument covers both square and mixed atoms, independent external colours, and the necessary filler-pair case. It no longer assumes arbitrary rank-four completions.

The remaining revised matching, two-member, normalization-transport, and marked-induction arguments are also correct, subject to the correction below.

## 3. Remaining corrections: exact replacements

### A. Normalization isomorphism: incorrect product description

**WRONG as a general construction — line 33:**

> “the product of the identity on untouched components and of the isomorphisms … on the rewritten members”

A rewritten member need not be a separate component. For example, in
\[
x=\{aaab,ab,cd\},
\]
the \(aaab\) rewrite is allowed, but \(aaab\) and \(ab\) share the atom \(ab\). The construction uses the extension in [P5, Theorem 5.2].

Replace the clause beginning “and there is a canonical isomorphism” through “on the rewritten members” by:

> and there is a rank-preserving isomorphism \({\downarrow}N(x)\to{\downarrow}x\), obtained by composing the isomorphisms for the successive normalization steps supplied by Theorem 5.2 and Lemma 5.3.

At line 295, replace:

> be the canonical isomorphism

by:

> be an isomorphism

The explicitly described product isomorphism at line 146 is valid: its monochromatic \(u^3\) component is separate. These wording repairs leave the proof unchanged.

### B. The program omits one stated C2 case

**GAP — `finite_checks.py`, lines 169–175.** The program omits
\[
\{aa,aa\}\text{ in }\{aa,aaaa\},
\]
which the text states at line 241.

Replace program line 170 by:

```python
          ('aa aabb', ['aa aa']), ('aa aabc', ['aa aa']), ('aa aaaa', ['aa aa']),
```

Replace “32 families” by “33 families” at text line 314.

The omitted assertion is true. It also follows directly from Lemma D, since
\[
\{aa,aa,aa\}\le\{aa,aaaa\}.
\]

## 4. Computational verification

**Computed:** the original program completed with exit code \(0\) and printed `ALL CHECKS PASSED`. Its scopes are correct:

| Input | Implemented scope | Coverage |
|---|---|---|
| C1 | Proper parts | Complete: 105 source families |
| C2 | Whole down-sets | One omitted case, identified above |
| C3 | Proper parts | Complete, including simultaneous simplicity |
| C4 | Proper parts | Complete: all three families |

The search permits fresh target colours and correctly enforces injectivity and equality of lower-cover sets.

A working-folder copy containing only the missing C2 entry also completed with exit code \(0\), reporting **33 C2 entries** and `ALL CHECKS PASSED`.

Independent checks using the REQ-326 engine confirmed:

- the omitted C2 assertion;
- all **320** relevant C1 proper-part queries;
- **128** N7/N8 coordinate-and-cover cases with multiplicities \(1,\ldots,8\), including both equal-multiplicity deletion choices;
- N9 with \(i=1\) and \(\ell=3,\ldots,10\).

These bounded coordinate checks supplement the general argument above.

## 5. Dependencies and conclusion

**The dependency list is complete as a list of direct inputs.** Its gluing “local description” is [P5, Proposition 3.7], and [R13] is ANS-323, Section 3. No additional catalogue or conjectural assumption is needed.

With corrections A and B, **Theorem 1 and Corollary 2 are accepted conditional on the cited prerequisites**. No network access or Lean run was used, and no source text was edited.
