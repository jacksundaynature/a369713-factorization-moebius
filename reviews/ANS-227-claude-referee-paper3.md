# ANS-227: Referee report on paper 3, "Rank numbers of multiset-partition posets: log-concavity, its failures, and preservation under simple colours"

**Who wrote this report.** Anthropic Claude, acting as an adversarial referee. The author of the manuscript, the verifier, and two of the four source reports is also Anthropic Claude, so this referee comes from **the same model family as the author**. This is **not** human peer review and not independent in the sense a journal would mean. No human has checked this report. Nothing was checked in Lean.

Date: 2026-12-15 (JST). Object: `claude/REQ-226/rank-numbers/` (paper.md, 584 lines; README.md; inconsistencies.md; certificates/; verify/verify.py, 1,296 lines; verify/run_all.py; verification summaries). Referee code: `claude/REQ-227/` (it does not import `verify.py`).

## 0. Summary

| Item | Verdict |
|---|---|
| Overall recommendation | **MINOR REVISION** |
| Statements found WRONG | **none** |
| Mathematical GAPs | none in the mathematics; **one soundness-relevant ambiguity in the written description of the Section 6.4 engine** (the code is sound, the text read literally is not) |
| Inaccurate statements of fact (must fix) | 5: the $L$ vs $L^2$ normalization in Section 5.1; "complete finite exception lists" and "computer-assisted" for $k=n-1$ in the Abstract; "138 cores" (they are 138 shapes); the [G10] reference (missing co-author, title now known, and its subject is a row family this paper covers); broken companion links |
| Lemma 3.1 (summation by parts) | CORRECT |
| Section 5.1 reduction to finitely many polynomials; overflow bound | CORRECT (normalization wording wrong, see M1) |
| (6.2) for every number of colours | CORRECT |
| Section 6.4 engine (soundness, exhaustiveness, uniform bound) | CORRECT AS IMPLEMENTED; description must be fixed (M2) |
| Theorem 7.1 | CORRECT |
| Theorem 8.1(b) (new, unrefereed) | CORRECT. DeSalvo–Pak's statement checked against search-level sources: $p(n)$ is log-concave for all $n>25$; first proved by Nicolas (1978) |
| Independent recomputation | all claims re-derived in the stated sub-ranges agree, with no discrepancy (Section 2) |
| Verifier | computes what it claims; no empty check found; certificate files really are only compared. Minor documentation bugs |
| Labels, provenance, status header | accurate, apart from the items above |
| GitHub rendering | nothing definitely broken found by reading the source; a few low-risk spots (Section 5) |

## 1. Statement-by-statement audit

Line numbers refer to `paper.md` as submitted.

| Result (lines) | Verdict | Notes |
|---|---|---|
| Prop. 2.1 (55–64) | CORRECT | Standard. In (2.1) $P_{\lambda-m\mathbf v}$ is evaluated on a vector that can contain zeros; say "sorted nonzero entries", as you do for (2.3). |
| Prop. 2.2 (66–73) | CORRECT | Burnside on $q$ unlabelled slots; checked. |
| Prop. 2.3 (77) | CORRECT | Recomputed (563 shapes, mass $\le15$). |
| Definition (2.3), Thm 2.4 (81–97) | CORRECT | Bijective proof complete. Recomputed for every shape $\beta$ (simple colours allowed) and $j$ with $\lvert\beta\rvert+j\le12$ (618 pairs). |
| Lemma 2.5 (101–107) | CORRECT | The leading-coefficient argument in (2) is right: the top degree $b-i$ comes from $\lvert\alpha\rvert=i$ with $W_i(\alpha)=1$, and the leading coefficient is $\sum_{\lvert\alpha\rvert=i}\prod_j 1/(\beta_j-\alpha_j)!>0$. |
| Definition of $C_k$, (WY), $A_k(q)$ form (111–124) | CORRECT | The coefficient of $q^m$ in $A_k^2-A_{k-1}A_{k+1}$ is indeed $\Sigma_k(m,\rho)$. The definition of LC-positivity agrees with the definition shown in search-level descriptions of [WY07] (for each $r$, $\sum_{k\ge r}a(n,k)q^k$ is $q$-log-concave in $n$). |
| **Lemma 3.1** (126–134) | **CORRECT** | See 1.1. |
| Remark (136) | CORRECT | |
| Prop. 3.2(a) (140) | CORRECT | $(K_{(2)}x)_k=x_{k-2}+kx_{k-1}+\binom{k+1}2x_k$ derived by hand; image recomputed. |
| Prop. 3.2(b) (142) | CORRECT; **wording error** | The direction proved is right. "All 138 **cores** of mass at most 10" is wrong: 138 is the number of **all shapes** of mass $\le10$ (the verifier loops over `partitions(n)`); there are only 41 cores (all parts $\ge2$). Optional upgrade: the converse for these 138 shapes is a computer-assisted *proof*, not just computation. For $k\ge b+3$ every term containing the index $0$ vanishes ($W_{k-1}(\beta)=W_k(\beta)=W_{k+1}(\beta)=0$), so (WY) with index 0 at such $k$ is (WY) without it, which Theorem 5.1 certifies for all 138 shapes (mass $\le12$). The range $k\le30$ covers every $k\le b+2$. |
| Prop. 3.2(c), (d) (144–146) | CORRECT | Discriminant $-23$ recomputed. |
| Thm 4.1 (154–162) | CORRECT | Every $C_k(r,s)$ of $K_{(1)}$, including the zero ones, rederived by hand; the partial sums are as stated. Unitriangularity argument fine. Composition recomputed on 1,900 entries ($\lvert\beta'\rvert\le5$, $k,r\le10$). |
| Prop. 4.2 (164) | CORRECT | Both columns recomputed. |
| **Section 5.1** (172–183) | **CORRECT; normalization misstated** | See 1.2 and M1. |
| Thm 5.1, Cor. 5.2 (187–203) | CORRECT (computer-assisted) | Counts 271, 925 (24, 34, 41, 55, 66, 88, 105, 137, 165, 210) and 1,294 checked as $p(n)-p(n-1)$ sums. The derivation of Cor. 5.2 through Lemma 2.5(3) (positivity on $[1,n]$) is complete. The verifier's certification method was re-implemented independently (interpolation route) for 178 kernels (Section 2). |
| Conj. 5.3 (207) | correctly labelled | |
| Thm 6.1 (215–229) | CORRECT | Every inequality checked: $\binom{a+2}2\le\frac34(a+1)^2$ and $\lfloor a/2\rfloor+1\le\frac23(a+1)$ for $a\ge1$; the bound $\frac{15}{16}A^2-\frac{13}3A+4$; the value $5/3$ at $A=4$; the one-colour injection. |
| Thm 6.2 (233–242) | CORRECT | The supports of the two blocks of size two were reclassified by hand, giving the same six terms; (6.1) verified as a polynomial identity in $d,r,s,u$ (sympy) and on all shapes of mass $\le16$. |
| Lemma 6.3a, (6.2) (248–263) | **CORRECT** | See 1.3. |
| Thm 6.3 (265–272) | CORRECT (computer-assisted) | The deduction of part 2 from the coefficient facts is complete (the $d=1$ case uses $M_3(0)=\Delta_3(0)=0$, implicit but true). All coefficient facts recomputed independently, with matching hashes (Section 2). |
| Conj. 6.3b (278) | correctly labelled | The $d=1$ identification $M_m(u_{2m+2})=p(m)^2-p(m-1)p(m+1)$ is right because $n\ge2m+2$ puts all three indices in the stable range. |
| (6.3)–(6.5) (282–301) | CORRECT | $\rho_k$ and the telescoping $\prod_{j=\ell}^{q-1}j/(a+j)\le\ell/q$ checked. |
| **Thm 6.4** (303–312) | **CORRECT AS IMPLEMENTED; description ambiguous** | See 1.4 and M2. |
| Cor. 6.5 (316) | CORRECT | Consistent with Theorems 6.2–6.4 and with Table 8.1(c) (for example $(13)$ at $k=6$ is defect 7, $n=13$). |
| **Thm 7.1** (320–347) | **CORRECT** | See 1.5. |
| Thm 8.1(a) (355) | CORRECT | |
| **Thm 8.1(b)** (357, 383) | **CORRECT** | See 1.6. Small wording points in M6. |
| Thm 8.1(c) (359–377) | CORRECT (computer-assisted) | Table recomputed for $n\le2000$ by a different recurrence: 25,679 positions. |
| Thm 8.1(d) (379) | CORRECT (computer-assisted) | Recomputed for $a,b\le30$ and for all shapes of mass $\le16$. |
| Thm 8.1(e), Section 9 table | correctly labelled "computation only" | Not recomputed by me beyond the replayed ranges. The shape counts 4,507, 28,628 and 215,307 match $\sum_{n\le N}p(n)$. |
| Conj. 9.1, 9.2 | correctly labelled | |
| Section 10.1 (415–421) | CORRECT | The $q$-series formula and the stabilization for $a\ge2e$ were checked by hand. The claimed cancellation for $(4)$ was recomputed: $C_k(k,k)$ and $C_k(k-1,k+1)$ have degree 8 with leading coefficients $+1/576$ and $-1/576$, and their sum has degree 6. |
| Section 10.2 (423) | CORRECT | Properly hedged. |
| Section 10.3 table (427–437) | CORRECT | All seven counterexamples recomputed (including the $(3,1,1)$ slice $(7,1,1)$ and the means $16/5$, $3$). |

### 1.1. Lemma 3.1: the summation-by-parts step (point 1 of the authors' list)

The expansion is right: the coefficient of $x_rx_s$, $r<s$, in $y_k^2-y_{k-1}y_{k+1}$ is $2K(k,r)K(k,s)-K(k-1,r)K(k+1,s)-K(k-1,s)K(k+1,r)$. Monotonicity of $z_r=x_rx_{m-r}$ on $1\le r\le\lfloor m/2\rfloor$: if $z_r>0$, interval support makes $x$ positive on $[r,m-r]$. Log-concavity there gives that $x_{i+1}/x_i$ is nonincreasing, and comparing $i=r$ with $i=m-r-1\ge r$ gives $z_{r+1}\ge z_r$. If $z_r=0$ the claim is trivial. Since $x_0=0$ (support in $\mathbb Z_{\ge1}$), $\Delta_1=z_1\ge0$. Then $\sum_{r=1}^{R}C_rz_r=\sum_{\ell=1}^{R}\Delta_\ell\sum_{r=\ell}^{R}C_r=\sum_\ell\Delta_\ell\Sigma_k(m,\ell)$. The case $k=1$ uses $K(0,\cdot)=0$, and interval support of the output comes from Lemma 2.5(3). Interval support is used exactly once, and Proposition 3.2(a) shows it is needed. **No gap.**

### 1.2. Section 5.1: from all $k\ge b+2$ to finitely many polynomials; packing (point 2)

*Window.* $K(k+e,r)\ne0$ forces $k+e-b\le r\le k+e$, so for $e\in\lbrace-1,0,1\rbrace$ every nonzero term of $C_k(r,s)$ has $k-b-1\le r\le s\le k+1$. For a pair with one index outside the window, $C_k=0$. For $k\ge b+2$ the window lies in $r\ge1$, so the boundary $r\ge1$ plays no role. Each factor is $Q_{e+o}(k-o)$ with $k-o\ge1$, a polynomial on the whole range $h\ge0$ (Lemma 2.5(2)). With $r=k-i$, $s=k-\sigma+i$: $\sigma\in[-2,2b+2]$, $\lceil\sigma/2\rceil\le i\le\min(b+1,\sigma+1)$, and $\Sigma_k(2k-\sigma,\ell)=P_{\sigma,\min(k-\ell,\,b+1)}(k)$, which is empty (zero) when $k-\ell<\lceil\sigma/2\rceil$. Every $(m,\ell)$ is covered, and for $m$ outside $[2k-2b-2,2k+2]$ all terms vanish. So nonnegative coefficients in $h$ for every $(\sigma,I)$, together with the integer check at $2\le k\le b+4$, prove (WY) at every $k\ge2$. **Correct.**

*Points to tidy.* (i) The range of $I$ should be stated: $\lceil\sigma/2\rceil\le I\le\min(b+1,\sigma+1)$. (ii) "Prefixes reaching below $r=1$ only add zero terms" (line 178) is confusing, because for $k\ge b+2$ no prefix reaches below $r=1$; the true statement is that prefixes with $I>b+1$ coincide with $I=b+1$. (iii) **Normalization (must fix, M1):** line 180 says that $P_{\sigma,I}(b+2+h)$ **multiplied by $L$** has nonnegative **integer** coefficients. Each $C_k$ is a sum of products of **two** factors $Q$, each with denominator dividing $L$, so the integral object is $L^2P_{\sigma,I}$. Example: $\beta=(2)$, $L=2$, $Q_0(r)=r(r+1)/2$; then $L\,Q_0^2=r^2(r+1)^2/2$ is not integral. The verifier in fact works with $L^2P$ (it packs $L\,Q$ and multiplies two of them). The sign conclusion is unaffected.

*Overflow bound.* Every packed factor $L\,Q$ has degree $\le b$ and coefficients $\le K_{\max}$, so each product coefficient is $\le(b+1)K_{\max}^2$. A prefix has at most $b+3$ values of $i$, and the positive part carries a factor 2 and the negative part two products, so every slot is $\le2(b+3)(b+1)K_{\max}^2<2(b+4)(b+1)K_{\max}^2$, the bound used. All factors have nonnegative coefficients, so the positive and negative accumulators never borrow, and the slot-by-slot byte comparison compares coefficients. **Correct.** (The extra whole-number test `pb < nb` at verify.py:488 is redundant but harmless.)

### 1.3. (6.2): completeness for every number of colours (point 3)

$W_{n-j}(\lambda)=\sum_{\gamma\le\lambda}g_j(\gamma)$ over labelled $\gamma$ with $\lvert\gamma\rvert\le2j$, and $\gamma_i\le2j$, so the value depends only on $\min(\lambda_i,2j)$. With $T=2m+2\ge2(m+1)$ this holds simultaneously for $j=m-1,m,m+1$. Grouping by the support of $\gamma$ gives $F_j(e)=\sum_cN_j(c)\prod_v\binom{e_v}{c_v}$ with $\lvert c\rvert\le2j$, an identity valid for **all** $e\in\mathbb N^T$, that is, for every number of colours. The product rule $\binom ea\binom eb=\sum_c\binom ca\binom a{c-b}\binom ec$ has nonnegative coefficients and support $\lvert c\rvert\le\lvert a\rvert+\lvert b\rvert$. Hence $\Delta_m$ has a binomial expansion supported on $\lvert c\rvert\le4m$, and its coefficients are recovered exactly by inversion from the simplex $\lvert e\rvert\le4m$ (downward closed). Edge conventions are consistent: $F_0\equiv1$ including $e=0$ (that is, $W_0(\varnothing)=1$), and $F_j(e)=0$ when $n<j$ (no excess possible), which matches zero extension of the rows. **No gap.** I recomputed $M_1,M_2$ by **two** routes (pointwise $\Delta$ with explicit inversion, and directly by the product rule from $N_j$); they agree with each other and with the source hash.

### 1.4. Section 6.4 engine: soundness of "replacing every factor by its value at $M$" (point 4)

*What the code does* (`BottomEngine.factor`, verify.py:651–664). For a coordinate "$\ge M$", the ratio $f_\mu(a)/m_q(a)$ is replaced by the **majorant** $\prod_{j=\ell(\mu)}^{q-1}j/(M+j)$, which by (6.5) is $\ge f_\mu(a)/m_q(a)$ for every $a\ge M$ (the majorant is decreasing in $a$). $\rho_k(a)$ is replaced by $\rho_k(M)$, also an upper bound. This yields a valid lower bound $L_k\le W_k/M_k$, valid upper bounds $U_{k\pm1}\ge W_{k\pm1}/M_{k\pm1}$, and $P\le\prod\rho_k(M)$. With $L_k>0$ the test $L_k^2\ge P\,U_{k-1}U_{k+1}$ implies LC. **Sound.**

*What the text says* (line 312): "every factor in (6.3) and (6.4) is replaced by its **value at $M$** (using the majorant (6.5) …)". Read literally, as the *exact* ratio at $a=M$, this is **unsound**, because $f_\mu(a)/m_q(a)$ is not monotone in $a$. Example: $\mu=(2)$, $q=2$, $f_{(2)}(a)/m_2(a)=[a\text{ even}]/(a+1)$ takes the values $1/3,0,1/5$ at $a=2,3,4$, so the value at $M=3$ does not bound the values at $a\ge3$. The class docstring at verify.py:620–621 has the same wording. **Must fix (M2):** "replaced by the majorant (6.5) evaluated at $M$, and $\rho_k$ by $\rho_k(M)$."

*Exhaustiveness and termination.* The split "$\ge M$" into "$=M$" and "$\ge M+1$" is exhaustive. For fixed $d$ below the uniform threshold the search terminated (as finite runs show), so every shape with $d$ coordinates is covered by a settled type or decided exactly. *Uniform bound:* the sup over $a\ge1$ uses exact values for $a<60$ and the decreasing majorant at 60. All sups are $<1$ (asserted), so $L_k$ increases, the $U$ decrease and $\rho_k(1)^d$ decreases with $d$; the first $d$ that works therefore works for all larger $d$. The dictionary-key bug of the source implementation is not present here (keys `(mu, q)`, verify.py:702). **Correct.**

*Type counts.* My re-implementation assigns coordinates in nondecreasing order (state: exact $a_1\le\cdots\le a_t$, plus $s$ coordinates all $\ge M$). It gives exactly the **source** counts 281, 2,059, 12,021, 59,849 (and the same thresholds 6, 10, 14, 18, the same exactly decided shapes 82, 624, 3,653, 18,246, and the same exceptions). The verifier's 308/2,286/13,148/64,676 come from its different split, in which lower bounds can differ between coordinates. `inconsistencies.md` item 11 can say this instead of the speculative "differently deduplicated".

### 1.5. Theorem 7.1 (point 5)

Every bullet checked: $d/k\ge\frac{k+1}k\ln((k+1)!)\ge\ln(k+1)+\ln k!\ge\ln2+\ln k!$; the second bullet needs $d\ge(k-1)\ln((k-1)!)$, which is implied (trivial for $k=2$, where $0^d=0$); the third needs exactly $d\ge(k+1)\ln((k+1)!)$; $P\le e^{-d/k^2}\le1/16$. The lower bound uses $\sum_{\mu\vdash q-1}z_\mu^{-1}=1$ and the upper bound $\sum_{\mu\ne1^q}z_\mu^{-1}\le1$. The final step $\frac14\bigl(k!^{-2}-((k-1)!(k+1)!)^{-1}\bigr)\ge0$ is right. I also checked with exact rationals that the four bullet inequalities hold at $d=d_0(k)$, $k=2,\ldots,6$. $d_0=12,25,45,70,100$ is correct (smallest margin $k=6$: $99.81\to100$; the floating-point ceiling in `bottom` is safe at this margin). **Correct.**

### 1.6. Theorem 8.1(b) (new; point 1 of the brief)

*Literature check.* Search-level sources (the arXiv/Semantic Scholar records of DeSalvo–Pak, arXiv:1310.7982, Ramanujan J. 38 (2015)) state the theorem as: **$p(n)$ is log-concave for all $n>25$**, that is, $p(n)^2>p(n-1)p(n+1)$ for $n>25$. Several later papers state that Nicolas (1978) proved it first. I did not read the full text of either paper. The citation in the manuscript matches these statements.

*Derivation.* For $k\ge n/2$, $p(n,k)=p(n-k)$ (subtract 1 from each part; at most $k$ parts are left, and $k\ge n-k$). With $r=n-k$ and $n\ge2r+2$, $k-1\ge n/2$, so all three entries are in the stable range and LC at $k$ is $p(r)^2\ge p(r-1)p(r+1)$. For $r\ge26$ this is DeSalvo–Pak/Nicolas, strictly; for $1\le r\le25$ it fails exactly for odd $r$. I confirmed the latter independently with Euler's pentagonal recurrence, which gives failures exactly at odd $r\le25$ among $r\le1099$. **Complete; no gap.** Two wording points (M6): state $r\ge1$ (for $r=0$, $k=n$ and LC holds trivially, consistent with "even", but the proof's formula then involves $p(-1)$), and define "upper half" in the remark at line 385 as $k\ge n/2+1$, the region $n\ge2r+2$.

*Extra computation.* For $n\le2000$ the failures outside $n\ge2r+2$ number 30 and all have $n\le51$ (for example $(11,6)$, $(13,6)$, …, $(51,26)$). So for $52\le n\le2000$ the 13 upper-half positions are the only failures, consistent with lines 377 and 385.

### 1.7. Prior work and novelty

- [L68]: the abstract (Springer reprint listing) says strong log-concavity in $k$ for both kinds; consistent with the text.
- [DP15], [WY07]: consistent (above). [AB20]: JIS 23 (2020) Article 20.5.3 and the title confirmed; the second author was supplied by ANS-220, and I did not re-confirm it myself.
- [Pa26]: exists, arXiv:2610.14084, *A proof of the Auluck–Chowla–Gupta Conjecture* (J. S. Padhi, October 2026). Search-level description: analytic argument for large $n$ with ball-arithmetic certification, exhaustive computation for $n\le2\cdot10^5$, code on Zenodo, no sign of peer review. The manuscript's description ("analytic for $n\ge10^5$, with computation below; unrefereed; not audited; not used") is fair.
- [S20]: the full reference is J. Sprittulla, *Unordered Factorizations with $k$ Parts*, J. Integer Seq. **23** (2020), **Article 20.5.6**. Add the article number.
- **[G10] must be corrected.** The paper is **M. Griffiths and I. Mező**, *A Generalization of Stirling Numbers of the Second Kind via a Special Multiset*, J. Integer Seq. **13** (2010), Article 10.2.5. The OEIS (A035098, citing it) describes the related near-Bell numbers as counting partitions of the multiset with multiplicities $1,\ldots,1,2$, that is, the shape $(2,1^j)$. If so, Griffiths–Mező study exactly the rows $W_\bullet(2,1^j)$, a family covered by Corollary 5.2 (and by the hand proof of ANS-191). I did not read the paper. The authors should check whether it proves log-concavity or real-rootedness of these rows, and adjust the "Not found" paragraph (line 51) and the attribution in line 199 accordingly. As it stands, "we read only its search-result description" for a paper on precisely one of the treated families is the weakest point of the literature section.
- [Sz53], [C97], [H67], [He87]: not verified by me.
- Novelty language (lines 10, 51) is appropriately modest. No overclaim found apart from the Abstract issue M3.

### 1.8. Labels, header and provenance

Labels match the arguments: the computer-assisted items are exactly those whose finite inputs `verify.py` recomputes, and the computation-only items are never used as premises (I checked the dependency table, lines 518–536). The status block (lines 7–10) and Section 15 are accurate: AI-produced, no human verification, no Lean, manuscript unrefereed, Theorem 8.1(b) and the new Theorem 7.1 justification unrefereed. README's "referees found no false theorem" is defensible but slightly generous: ANS-212 refuted a *conjecture* of ANS-201, and ANS-224 found an unsound implementation of a bound and an unproved negative claim. Consider "no false theorem; one false conjecture and one unsound implementation were corrected".

## 2. Independent recomputation (what was and was not done)

All code is in `claude/REQ-227/`. It does not import `verify.py`; the only author files read as data are `wy_records.json` and `top_hashes.json`, for comparison. Exact integer and `Fraction` arithmetic throughout.

| Script | What it recomputes | Range | Result |
|---|---|---|---|
| `common.py` | $W_k(\lambda)$ by the **logarithmic-derivative recursion** of Prop. 2.1 (a different method from the author's Burnside formula and box knapsack); labelled brute force (set partitions of $[n]$ modulo colours) | — | — |
| `part1_rows.py 16` | brute force = recursion (66 shapes, mass $\le8$); for **all 914 shapes of mass $\le16$**: LC failure list exactly as Theorem 8.1 / Conjecture 9.2 (38 failing shapes, 56 positions), unimodality, $W_2,W_3$ formulas and Thm 6.1 (strictness), (6.1), Thm 6.3 (both parts, including the $d=1$, $n\le7$ clause), Thm 6.4 with the exception list; Prop. 2.3 (563 shapes); Thm 2.4 (618 pairs, $\lvert\beta\rvert+j\le12$, every $\beta$); Prop. 3.2(a),(d); Prop. 4.2; Thm 4.1 (1,900 entries); Section 10.3 rows 1–4 | mass $\le16$ | all PASS (345 s) |
| `part2_onecolour.py` | $p(n,k)$ via conjugation; $p(n)$ via pentagonal recurrence; **Thm 8.1(b) for every position with $n\le60$, $n\ge2r+2$ (900 positions)**; Table 8.1(c) for $n\le2000$ (**25,679** positions); unimodality $n\le2000$; one-colour exceptions of Thm 6.4 for $n\le2000$; $p(r)$ non-LC exactly at odd $r\le25$ ($r\le1099$) | $n\le2000$ | all PASS (1.4 s, 142 MB) |
| `part3_wy.py` | the (WY) certificate re-implemented **by interpolation** of $Q_i$ (the author avoids interpolation), shifted to $h$, prefixes in plain `Fraction` lists; integer (WY) for $2\le k\le b+12$; prefix counts compared with `wy_records.json` | all 138 shapes of mass $\le10$; $(a)$, $11\le a\le40$; $(4,4,4)$, $(6,6)$, $(8,8)$, $(5,5,5)$, $(3^4)$, $(2^6)$, $(7,5)$, $(10,6)$, $(4^4)$, $(11,11)$ | **178 kernels certified; prefix counts agree for all 178** (134 s) |
| `part4_top.py` | $g_j$ by labelled brute force, $N_j$ directly; $M_1,M_2$ by two routes (explicit inversion; product rule), $M_3$ by own axis-wise transform and inversion; $F_j$ checked against rows | $m=1,2,3$ | 67 / 2,999 / 125,963 nonzero; negatives only $M_1(u_4)=-1$, $M_3(u_8)=-1$; $M_1(2u_4)=1$; $M_3(u_v+u_8)=2,2,29,66,65,57,39$, $M_3(2u_8)=31$; **SHA-256 equal to `top_hashes.json` for $m=1,2,3$** |
| `part5_bottom.py` | the Section 6.4 engine re-implemented with different bookkeeping; own Burnside $H_q$ (spot-checked against the recursion) | $k=3,\ldots,6$ | thresholds 6, 10, 14, 18; exact shapes 82, 624, 3,653, 18,246; exceptions $(4)$; $(5)$; $(6),(8)$; $(7),(9),(11),(13)$; states 281/2,059/12,021/59,849 (19 s) |
| `part6_misc.py` | two colours $(a,b)$, $1\le b\le a\le30$ (378 failing, exactly $b\ge4$ at $k=a+b-1$; all unimodal); (6.1) as a sympy identity; $d_0(k)$ and the Thm 7.1 bullets with exact rationals at $d_0$; Section 10.3 rows 5–7; Prop. 3.2(b) for the 138 shapes, $k\le30$ (the same 11 failures) | | all PASS |
| `part7_lead.py` | the Section 10.1 leading-coefficient remark for $(4)$ | | $\pm1/576$, degree 8; the sum has degree 6 |
| `part8_k78.py` | one-colour exceptions at $k=7,8$, $n\le2000$ (quoted from ANS-224 in Section 11) | | $\lbrace8,10,12\rbrace$, $\lbrace9,11,13,15\rbrace$ |

**Not recomputed by me:** (WY) certificates for the cores of mass 11–22 other than the ten listed, and for $(a)$ with $41\le a\le120$; rows of mass 17–30; two colours beyond 30; the mass-40 and family scans (computation only in the paper too). I did not run `verify.py` (as instructed, the coordinator runs the fast mode; the full mode was not run). I did not read the full texts of any cited paper.

## 3. The verifier `verify/verify.py`

**It really computes what the paper says.** `rows` builds every row from (2.2) and cross-checks it against two other methods; `wy_*` build every polynomial from (2.3) (rising factorials, no interpolation) and check every prefix coefficient; `top` recomputes $M_m$ from enumeration; `bottom` runs the full engine and decides the exact shapes by (2.2); `onecolour` and `twocolour` compute the rows. `certificates/*.json` are used only as expected values in `assert` comparisons: if they were wrong, the check would fail, not pass. No premise is taken from them.

**Where checks are weaker than they look (none invalidates a theorem):**
1. verify.py:447–453: the polynomial-vs-integer comparison at only $h=0,1,2$ is a sanity check, not a proof of the construction (the polynomials have degree up to $b$). The construction is direct, and my interpolation route confirms it for 178 kernels; just do not describe the comparison as validating.
2. verify.py:482–508: the plain-list self-test of the packed arithmetic runs only for mass $\le7$. Correctness for larger mass rests on the overflow bound (correct, Section 1.2).
3. `rows` asserts the conjectural failure pattern (verify.py:911–917) on the computed range. This is a check of Theorem 8.1(d) on that range, fine, but the output field `unimodality_failures: 0` (line 925) is hard-coded; it is backed by the assert at line 908, so it is harmless.
4. verify.py:1094–1095: the docstring of `check_wy_small` says "mass $\le16$ (fast) or $\le22$ (full), and $(a)$ for $a\le40$ (fast) or $\le120$ (full)". The code does a fixed 16 and 40 in both modes (the larger ranges are in the other checks). Fix the docstring.
5. verify.py:620–621: the engine docstring repeats the ambiguous "value at M" (M2).
6. verify.py:1137: the comment "cores of mass $\le10$" means all shapes (M4).
7. Theorem 7.1's $d_0$ is computed in floating point (verify.py:1061); the margins are $\ge0.19$, which is safe.

No empty check (a check that passes because nothing is tested) was found. Each loop is nonempty on the stated range, and the reported counts (271, 154, 40, 771, 2,700, 4,320, …) match the sizes I derived independently.

## 4. Labels and status (summary)

Accurate, except: Abstract line 16 calls the $k=n-1$ statement computer-assisted (it is proved, Thm 6.2) and says "complete finite exception lists" for $k=n-1,n-2,n-3$, although the lists at $n-1$ and $n-3$ are infinite families (M3). Item 4 of Section 1.1 and Theorem 5.1 correctly state that $(a)$, $81\le a\le120$, need full mode.

## 5. GitHub Markdown display

I could not render the page; this is from reading the source. No `$$`, no `\{`, no `|` inside table math, no `*` inside inline math (the audit enforces this). Low-risk spots: `<` directly followed by a letter inside inline math at lines 107 (`\rvert<i$`), 294 and 328 (`<q$`). CommonMark should not read these as HTML tags (the next character is `$`), but `\lt` would remove the doubt. The two companion links at lines 570–571 (`../cm-classification/paper.md`, `../moebius-order/paper.md`) do not resolve in the package's current folder. Check them in the published repository layout, or make them absolute repository links.

## 6. Required changes (in priority order)

- **M2** (line 312; verify.py:620): describe the engine replacement correctly: the majorant (6.5) evaluated at $M$ for the $f_\mu/m_q$ ratios, and $\rho_k(M)$. As written, the text describes an unsound procedure. State explicitly that splitting is exhaustive and that the search terminated for every $d$ below the uniform threshold.
- **M1** (lines 180, 183): replace "multiplied by $L$ … nonnegative integer coefficients" by "$L^2$" (or drop "integer"), and state the range $\lceil\sigma/2\rceil\le I\le\min(b+1,\sigma+1)$. Clarify the phrase "prefixes reaching below $r=1$".
- **M3** (Abstract, line 16): $k=n-1$ is proved; the exception lists at $k=n-1$ and $k=n-3$ are infinite families, not finite.
- **M4** (line 142, Section 13.1 line 474, Section 14 line 525, verify.py:1137): "138 cores" should read "138 shapes (all shapes of mass $\le10$)". Optionally upgrade the converse to computer-assisted for these shapes (Section 1, Prop. 3.2(b) row).
- **M5** (lines 50, 51, 199, 583): correct [G10] to Griffiths–Mező with the exact title, check whether it treats $W_\bullet(2,1^j)$ and proves log-concavity or real-rootedness, and adjust the novelty and attribution sentences. Add "Article 20.5.6" to [S20].
- **M6** (lines 357, 383, 385): Theorem 8.1(b): say $r\ge1$; define "upper half".
- **M7** (lines 570–571): fix the companion links for the published layout.

## 7. Optional improvements

1. Prop. 2.1: say that $P$ of a vector means $P$ of its sorted nonzero entries.
2. `inconsistencies.md` item 11: the nondecreasing-assignment bookkeeping reproduces the source type counts (Section 1.4).
3. Theorem 8.1(b) could be extended to $n\ge2r$ or $2r+1$ using $p(n,k-1)=p(r+1)-[\text{small correction}]$ when $k-1$ falls just below $n/2$. The 30 lower-half failures found for $n\le2000$ all lie at $n\le51$, close to $2r$.
4. verify.py docstring of `check_wy_small` (Section 3, item 4); drop the redundant `pb < nb`.
5. README: refine "referees found no false theorem" (Section 1.8).
6. Use `\lt` in the three inline spots of Section 5.

## 8. Recommendation

**MINOR REVISION.** No statement is wrong, and every proof I checked is complete: in particular Lemma 3.1, the reduction of Section 5.1 with its overflow bound, the expansion (6.2), the soundness of the engine as implemented, Theorem 7.1, and the new Theorem 8.1(b). Every finite claim I recomputed independently, by different methods where feasible, agreed exactly. The required changes are precision fixes (the engine description M2 matters most, because the text as written describes an unsound procedure) and one literature correction that may affect the attribution for the $(2,1^j)$ family.

*Sources consulted (search-level only):* DeSalvo–Pak records (Semantic Scholar; arXiv citations in arXiv:1511.02558 and arXiv:2404.03153); arXiv:2610.14084 abstract page; Springer listing of Lieb (1968); arXiv:math/0504164 and JIS 20.5.3 (Wang–Yeh, Ahmia); JIS 20.5.6 (Sprittulla); JIS 10.2.5 and EUDML (Griffiths–Mező); OEIS A035098 description via search snippet. MathOverflow and Stack Exchange were excluded and not fetched.
