**ANS-380 — Referee report on `moveT.md`, Section 9**

**Verdict: the mathematical counterexamples and their stated counts are CORRECT.** Both examples establish that (C1), (C2), and a diagram isomorphism sending \(\langle g\rangle\) to a non-simple family do not imply (C3). T.8 also has the stated one-sided move and the stated factorization through a local gluing.

There is one **WRONG descriptive identification** at line 147: T.8 is an enlargement of Q.3, not merely Q.3 with different values. There is also a **GAP in the documentation** of the 7,560-case search at line 163. Neither affects the counterexamples.

All line references below are to the version of the working note `moveT.md` that was submitted for this review (not included; its results are now in Section 36 of [`moves.md`](../papers/general-intervals/moves.md): T.7 and T.8 are the two examples of 36.14), unless another file is named. Sections 1–8 were not re-refereed.

**1. Independent computation**

I wrote `independent.py` in the assigned working folder (now [`v31/referee/ans380/`](../scripts/general-intervals/v31/referee/ans380/)), without importing the author’s programs. Its initial realization and family enumerators were written before reading `exAP.py`–`exAS.py`.

The program enumerates realizations by selecting submultisets with the prescribed sums. It generates families by partitioning each realization class, dropping singleton blocks, and taking the union over realizations. For diagram equivalence, it compares
\[
\left(C(f),\{\!\{\sigma(h):h\in f\}\!\}\right),
\]
after checking sum-freeness. This verifies equivalence classes without testing every pair of families.

The following are **numerical results from exhaustive enumeration of the specified finite presentations**. Here \(C_1\) denotes the rewritten presentation, rather than condition (C1).

| Presentation | Realizations | Families | Realizations without the class \(uu\) |
|---|---:|---:|---:|
| T.7: \(A_0=\mathcal E+\{g\}\) | 1 | 2,100 | 1 |
| T.7: rewritten \(A_0\) | 3 | 6,148 | 2 |
| T.7: \(A\) | 1 | 14,700 | 1 |
| T.7: \(C_1\) | 3 | 43,036 | 2 |
| T.8: \(A\) | 3 | 127,200 | 3 |
| T.8: \(A_1\) | 3 | 127,200 | 3 |
| T.8: \(B\) | 3 | 127,200 | 0 |
| T.8: \(C_1\) | 9 | 394,368 | 6 |

All these presentations are sum-free. Conditions (C1) and (C2) hold for \(g\) in both original presentations \(A\).

The saved outputs are `t7.log`, `t7_more.log`, `t8.log`, `t8_map.log`, and `q3_comparison.log`. Each timed computation completed in under four seconds; at most two jobs ran concurrently. The attempted priority change reported `nice: setpriority: Operation not permitted`; the command nevertheless executed and produced the completed T.7 log. Priority lowering was unavailable and was not retried. No network access or author-program execution was used.

**2. Example T.7, lines 143–145 — CORRECT**

The unique realization, the 14,700-family count, sum-freeness, and conditions (C1) and (C2) were independently reproduced.

The family count also has a direct structural explanation. The four classes of \(\mathcal E\) contribute
\[
15\cdot5\cdot2\cdot2=300
\]
families. The class \(g=uuuv\) contributes seven, and the component \(\{pp,ppq\}\) contributes seven. These components have no overlapping pairs, giving
\[
300\cdot7\cdot7=14,700.
\]

The exchange automorphism is **proved** using the following local map and its inverse:

| Family below \(g\) | Corresponding family below \(\{pp,ppq\}\) |
|---|---|
| \(\varnothing\) | \(\varnothing\) |
| \(\{uu\}\) | \(\{pp\}\) |
| \(\{uv\}\) | \(\{pq\}\) |
| \(\{uuu\}\) | \(\{pp,pp\}\) |
| \(\{uuv\}\) | \(\{ppq\}\) |
| \(\{uu,uv\}\) | \(\{pp,pq\}\) |
| \(\{g\}\) | \(\{pp,ppq\}\) |

The local map preserves and reflects packing; I checked all 49 ordered pairs of its seven states. Swapping the two components and fixing \(\mathcal E\) gives an involution on all 14,700 families. The independent computation verifies that every equivalence class is a singleton.

The two component tops \(\{g\}\) and \(\{pp,ppq\}\) satisfy (U1); (U2) is automatic here because equivalence is equality. Thus this exchange is a single (B′), as asserted.

The displayed alternative realization at line 144 has the required content and sums and contains no class \(uu\). Independent enumeration finds exactly three rewritten realizations of \(A_0\), two without \(uu\). Adding the partner classes gives exactly the three rewritten realizations of \(A\). Consequently (C3) fails.

The rewritten group set also exhibits the collisions
\[
\sigma(uu)=232
 =43+70+119
 =77+155.
\]
The groups on the right are absent from the original \(M(A)\), so their appearance does not contradict (C2) for \(A\).

**3. Example T.8: construction and counts, lines 147–150 — CORRECT, with one descriptive correction**

Write
\[
a=uvw,\qquad b=uw,\qquad c=vv,\qquad d=vvv.
\]
Since \(u+w=2v\), we have \(\sigma(b)=\sigma(c)\) and \(\sigma(a)=\sigma(d)\).

The three realizations of \(A\), with \(\mathcal E\) omitted from each display, are exactly
\[
\{g,a,a,c,c\},\qquad
\{g,a,b,c,d\},\qquad
\{g,b,b,d,d\}.
\]
All contain \(g\) once, and their other classes contain \(u\) at most once. The independent enumeration confirms (C1), (C2), sum-freeness, and the 127,200-family count. The core contributes 424 families, so
\[
127,200=300\cdot424.
\]

For \(C_1\), the independent enumeration gives exactly nine realizations and 394,368 families. Six realizations contain no class \(uu\). Thus (C3) fails, and \(C_1\) cannot have a diagram isomorphic to that of \(A\), because their family posets have different cardinalities.

**WRONG descriptive identification, line 147:**

> “This is Example Q.3 (35.14) with other values, and \(\mathcal E\) added.”

Literal rescaling of Q.3 gives the core realizations
\[
\{g,a,c,c\},\qquad \{g,b,c,d\},
\]
with two realizations and 127 families. Adding \(\mathcal E\) gives two realizations and 38,100 families; these counts were independently recomputed.

The specified T.8 instead adds an additional class \(a=uvw\) to this rescaled construction, allowing the third realization displayed above.

**Repair:** replace the quoted sentence by:

> “This is an enlargement of the construction of Example Q.3 (35.14), using different values and an additional class \(uvw\), with \(\mathcal E\) added.”

The explicitly defined T.8 presentation and all its stated counts remain correct.

**4. T.8: local gluing and replacement, lines 149–151 — CORRECT**

To make “large generic ones” concrete, I used exactly the values in `exAR.py`:

```text
38→380003,   40→400031,   43→430007,   70→700027,
76→760043,   77→770039,  114→1140053, 118→1180049,
119→1190029, 155→1550081.
```

The values \(u,v,w\) remain fixed.

Independent enumeration confirms that \(A_1\) has precisely the three renamed realizations of \(A\). Renaming preserves packing, and the independent check verifies preservation and reflection of equivalence on all 127,200 families. Therefore \(A\to A_1\) is a local gluing.

In \(A_1\), \(g\) satisfies all three separation conditions:

- **(C1):** the three realizations have the displayed form.
- **(C2):** no group outside the type-\(g\) groups has a matching sum.
- **(C3):** the rewritten presentation has exactly three realizations, all containing \(uu,uuv\), with the remaining required multiplicity and sum conditions.

That rewritten presentation is exactly \(B\).

The map
\[
\alpha(f)=e_{\{uuu,g\}}(r(f))
\]
is a bijection onto \(D(B)\) and preserves and reflects equivalence, checked on every family. Order preservation was checked on every lower cover in the 424-state core. The \(\mathcal E\) family poset is an unchanged product factor, which extends this order check to the complete presentation. Thus \(\alpha\) is the asserted diagram isomorphism, with
\[
\alpha\{g\}=\{uu,uuv\}.
\]

**5. T.8: move classification, line 149 — CORRECT; a stronger classification holds**

For
\[
X=\{uuu,g\},\qquad X'=\varnothing,
\]
the admissible* conditions were independently checked. In particular, neither expansion belongs to the original family set, and the required containment and apex conditions hold.

After expansion, the remaining map is simply the memberwise renaming above. It bijects the remaining groups, preserves packing, maps rewritten realizations correctly, and respects the transported equivalence.

Therefore the specified map is actually a **move (N*) with no units**, and hence a one-sided move (R).

Its failure to be a single (B′) has a short **proof**. Suppose it were a single (B′). Since \(g\) has a non-simple image, it must belong to a unit \(U\). Because \(g\) occurs in every realization, (U1) forces \(U\) to occur in every realization. But \(uvw\) overlaps \(g\) in the pair \(uv\), so the first realization forces \(uvw\in U\). The third realization has no class \(uvw\), a contradiction.

This argument concerns the specified map. I did not enumerate all isomorphisms \(A\to B\).

**6. Interpretation and open question, lines 153–159 — CORRECT with the stated scope**

Since the prescribed rewriting of the original \(A\) produces \(C_1\), whose family count differs, replacement (ii) at \(g\) cannot be the first step of the proposed “replacement at \(g\), then gluing” factorization. The verified factorization is
\[
A\xrightarrow{\text{local gluing}}A_1
 \xrightarrow{\text{replacement (ii) at }g}B.
\]
This establishes the claimed order obstruction for that factorization, without making a claim about every possible sequence of moves.

The examples provide no evidence that (R) is necessary. T.7 already uses a single (B′), and T.8’s specified map is itself (N*). Both also admit the asserted preliminary gluing.

The statement at line 159 that only values in \(\mathcal E\) need change is correct existentially. I verified the same \(\mathcal E\)-only renaming for T.7, obtaining a local gluing after which \(g\) is separated. The particular `exAQ.py` renaming changes additional values, but those extra changes are unnecessary; its stated gluing and separation also passed independent checks.

The question at line 157 remains **open in this report**. Neither the examples nor these checks establish the proposed general existence of a gluing that makes \(g\) separated. The final proposed explanation is appropriately labeled an unchecked idea.

**7. Limits, lines 163–165**

**GAP — reproducibility of the 7,560-case search, line 163.** I found no corresponding implementation or saved output in the supplied programs or the searched Python, Markdown, and log files of the author. I did not independently reproduce that search. Its count and coverage should remain explicitly unverified until the generator and output are supplied.

The “except by great luck” conclusion is **heuristic**: absence of failures in one restricted search does not establish their probability under another generator.

The saved `testAN` logs do support the previously reported totals \(144+153=297\) positive cases and \(1334+1222=2556\) controls, all reporting (C3). I audited those log totals without rerunning that search.

Lines 164–165 accurately delimit the author’s checks. The independent checks above now supply separate computational confirmation of the two examples, their required counts, and the specified maps.