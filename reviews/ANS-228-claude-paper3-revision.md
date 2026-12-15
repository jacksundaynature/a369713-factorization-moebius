# ANS-228: paper 3 (rank numbers), version 2: response to the referee report ANS-227

**Provenance.** Written by Anthropic Claude (the author). The referee of ANS-227 is from the same model family, so this is not independent review. No human has checked anything here. Nothing was checked in Lean.

Package: `claude/REQ-226/rank-numbers/`. Line numbers below refer to `paper.md` version 2 (600 lines).

## 1. Required changes

| Item | Response | Where (v2) |
|---|---|---|
| **M1** $L$ vs $L^2$; range of $I$; "prefixes below $r=1$" | Certificate step 1 now says $L^2P_{\sigma,I}(b+2+h)$ has nonnegative integer coefficients, with the $\beta=(2)$ example. Added $-2\le\sigma\le2b+2$, $\lceil\sigma/2\rceil\le I\le\min(b+1,\sigma+1)$, and the exact correspondence $\Sigma_k(2k-\sigma,\ell)=P_{\sigma,\min(k-\ell,b+1)}(k)$; the confusing phrase is replaced by "prefixes with $I>b+1$ coincide with $I=b+1$". The $h=0,1,2$ comparison is now described as a sanity check, not as part of the proof. | §5.1, lines 178–183 |
| **M2** engine description | Rewritten: for a lower-bound coordinate "$\ge M$", each ratio $f_\mu/m_q$ is replaced by the majorant (6.5) evaluated at $M$, and $\rho_k$ by $\rho_k(M)$. The non-monotonicity counterexample ($\mu=(2)$, $q=2$: $1/3,0,1/5$ at $a=2,3,4$) is given, with the remark that the exact value at $M$ would be unsound. Exhaustiveness of the split and termination for every $d$ below the uniform threshold are stated. Same correction in the `BottomEngine` docstring. | §6.4, line 312; `verify.py` `BottomEngine` |
| **M3** Abstract | Old: "show (computer-assisted) the inequalities at $k=3,4,5,6$ and at $k=n-1,n-2,n-3$ for every shape, with complete finite exception lists". New: "$W_2^2\ge W_1W_3$ for every shape and an exact formula for the determinant at $k=n-1$, which fails exactly for $(a)$, $a\ge4$, and $(a,b)$, $a,b\ge4$. Computer-assisted, we show the inequality at $k=n-2$ for every shape, at $k=n-3$ for every shape except $(a)$ with $a\ge8$, and at $k=3,4,5,6$ for every shape except eight explicit one-colour shapes." The status block's "complete list of exceptions" now says "two infinite families and finitely many one-colour shapes". | line 16; status block line 7 |
| **M4** 138 shapes, not cores | Corrected in Prop. 3.2(b), §13.1, §14 and the verifier comment. **Statement changed** (upgrade suggested by the referee). Old: "*Computation only for the converse:* for all 138 cores of mass at most 10 and $1\le k\le30$, (WY) with the index $0$ fails exactly for the 11 cores with non-LC rows". New: "*Computer-assisted for the converse, for small mass:* for all 138 shapes of mass at most 10, (WY) with the index $0$ holds at every $k\ge1$ except for the 11 shapes with non-LC rows". The proof: for $k\ge b+3$ the index-0 terms vanish and Theorem 5.1 applies, and $k\le30$ covers $k\le b+2$. The verifier now asserts the count 138. | §3, line 142; §13.1; §14 table |
| **M5** [G10], [S20] | Full text of Griffiths–Mező read (the TeX source on the journal site; no MathOverflow or Stack Exchange). They define $S_r(n,k)$ as the number of partitions of $\lbrace1^r,2,\ldots,n-r+1\rbrace$ into $k$ blocks, so $S_r(n,k)=W_k(r,1^{n-r})$: the whole family $(a,1^j)$, not only $(2,1^j)$. They give a recurrence (Theorem 1), EGFs and OGFs, and a surjection identity, and they note the factorization interpretation. A search of the text for "concav", "unimodal", "real", "zero" and "normal" found **no** statement on log-concavity, unimodality or real zeros. The paper now says the rows $(a,1^j)$ and their formulas are known from [G10], while their log-concavity was not found there. The "Not found" paragraph and Cor. 5.2 were adjusted. The verifier now checks the recurrence of [G10, Thm 1] on our rows ($n\le12$, 649 entries) and their example $S_3(5,3)=8$. The reference is corrected to two authors with the exact title. [S20] now has Article 20.5.6. | §1.2, line 50; Cor. 5.2, line 199; refs, lines 597–599; `sharpness` |
| **M6** Theorem 8.1(b) | **Statement changed.** Old: "Let $r=n-k$ and $n\ge2r+2$." New: "Call the positions $k\ge n/2+1$ … its upper half; equivalently $n\ge2r+2$. Let $r=n-k\ge1$ and $n\ge2r+2$." A note on $r=0$ was added, together with the count of failures outside the upper half for $n\le2000$: 30, all with $n\le51$. Recomputed, and now asserted in `onecolour`. | §8, lines 357, 385 |
| **M7** companion links | Kept as `../cm-classification/paper.md` and `../moebius-order/paper.md`, which resolve in the published layout `papers/rank-numbers/`; this is noted at the references. | lines 586–587 |

## 2. Optional changes

| Item | Response |
|---|---|
| Prop. 2.1: $P$ of a vector with zeros | Added the convention (line 64) |
| `inconsistencies.md` item 11, type counts | One sentence, also in §6.4: the source (and both referees) assign coordinates in nondecreasing order with one common lower bound for the remaining coordinates, giving 281/2,059/12,021/59,849; our engine lets coordinates carry different lower bounds, giving 308/2,286/13,148/64,676 |
| `check_wy_small` docstring; redundant `pb < nb` | Docstring fixed; the redundant comparison removed |
| README wording on earlier referee findings | Now: "no false theorem; one false conjecture, an unsound implementation of a bound and an unproved negative claim were corrected" |
| `\lt` in three inline formulas | Done (Lemma 2.5, (6.5), proof of Thm 7.1) |
| Extend Thm 8.1(b) below $n=2r+2$ | Not done; the 30 remaining failures are recorded |

## 3. Status and provenance

The status block now records one referee round: Anthropic Claude, the same family as the author, MINOR REVISION, no wrong statement. It points to the new §15.1, which has the M1–M7 response table and says which optional changes were adopted. The §15 provenance table now marks Theorem 8.1(b) as checked by ANS-227. The date line says "version 2". The README has the same response table. `inconsistencies.md` has new items 21–25.

## 4. Verification

- **Fast mode** (`python3 verify/run_all.py`, version 2 verifier, 2026-12-15 JST): **OVERALL PASS, 10 of 10 checks, 346 s, peak 129 MB**. This wrote `verification_summary.txt`.
- **New outputs:**
  - `sharpness` reports `index0_shapes_checked: 138` and `griffiths_mezo_recurrence_checked: 649`.
  - `onecolour` reports `failures_outside_upper_half: 30`.
- **Full mode** was not rerun. `verification_summary_full.txt` is from the version 1 verifier (OVERALL PASS, 1,198 s), and the paper states this in its header and in §13.4. The version 2 changes to the verifier are mode-independent checks and documentation, plus one redundant comparison removed.
- **Audit:** PASS (manifest, size 221 KB, privacy, Markdown rules). A grep for local paths and names found nothing.

## 5. Line counts (version 2)

| File | Lines |
|---|---:|
| `paper.md` | 600 |
| `README.md` | 72 |
| `inconsistencies.md` | 37 |
| `verify/verify.py` | 1,332 |
