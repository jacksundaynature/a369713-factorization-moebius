# REQ-413 — Confirmation review of Appendix B

**Verdict:** All numbered statements and proofs in B.2–B.7 are **CORRECT**, including (B.21) and the assertion that \(\nu(a,b)\) occurs as one inverse coefficient. No **WRONG** item was found. One **GAP in summary wording** should be repaired: B.1 should explicitly distinguish the proved subsequence lower bound from growth at every diagonal index.

Line references below refer to the submitted version of the appendix, `section.md` (not included; it is now Appendix B of [paper 2](../papers/moebius-order/paper.md), with the correction required in Section 3).

## 1. Item-by-item judgments

| Item | Lines | Verdict | Reason |
|---|---:|---|---|
| Universal state poset, padding identification, (B.3), and rank | 31–41 | **CORRECT — proved** | Padding identifies the relevant finite lower intervals with those in \(V_{(a,b)}\). Comparisons correspond to grouping padded blocks, and each binary merge increases the stated rank by one. |
| Lemma B.1 and support formula (B.4) | 45–65 | **CORRECT — proved** | The predecessor decomposition in part 1 is disjoint and exhaustive. Induction gives sign reversal for a previously absent size-two block and vanishing for repetition. Replacing a larger pure block by its size-two block preserves all potentially nonzero proper predecessors, proving part 2. This agrees with ANS-120, Theorems 1–2. |
| Proposition B.2, (B.5)–(B.6) | 67–81 | **CORRECT — proved** | Grouping the Möbius sum by the uniquely determined mixed state gives the coefficients shown. The endpoint coefficient is \(c(P,P)=1\). These are ANS-120 (19)–(20). |
| Lemma B.3, (B.7) | 85–100 | **CORRECT — proved** | The padding factor and three atomic factors give the displayed generating function. Coefficient extraction gives exactly the stated sign and \(\min(a,b)\). This agrees with ANS-120 (8). |
| Majorant \(K\), supersolutions, and positive reweighting | 104–118 | **CORRECT — proved** | Induction on rank proves both \(|\omega|\le K\) and \(B\ge K\). An invertible positive state reweighting does not change this after undoing the weights. |
| Sources \(g_t\), equal-content coefficient, and iteration \(K_t\) | 120–138 | **CORRECT — proved** | A predecessor of different content has strictly smaller scalar total. Equal content leaves no capacity for a nonempty atomic subset, so (B.11) holds. The triangle inequality then gives (B.12). |
| Theorem B.4, Step 1 | 150–160 | **CORRECT — proved** | The five residual-capacity cases exhaust all possibilities. They give the stated two-dimensional difference recurrence, whose solution is \(1\), including the boundary cases. |
| Theorem B.4, Step 2 | 162–166 | **CORRECT — proved** | Linear independence makes the two integer-partition histories recoverable from their image chain. All edges have coefficient \(1\). The seed is minimal at fixed content and has source \(1\). Distinct histories therefore contribute separately to both positive recurrences. |
| Theorem B.4, Step 3 and asymptotics | 168–170 | **CORRECT — proved** | The Young-diagram encoding is injective, the required singleton parts exist, and each cell addition is a binary merge. Antidiagonal permutations give \(A_q\). The logarithmic calculation gives the constant \(1/3\) along \(k=3q(q+1)\). The additional case \(q=1\) is immediate. |
| Single-step bound (B.14) and ANS-120 (27) | 172–179 | **CORRECT — proved implication; estimate open** | The signed total at \((k,k)\) is \(1-k\). Separating the one-block term gives (B.14). The description of ANS-120 (27) matches its actual quantifiers, including summation over all mixed contents of scalar total \(n\). |
| Fixed-content intervals and Proposition B.5 | 183–194 | **CORRECT — proved** | Fixed content turns capacity comparison into exact grouping. Upper intervals remain mixed. Ordinary Möbius inversion gives (B.15), with the displayed orientation and no additional minus sign. |
| Theorem B.6 and (B.17) | 196–218 | **CORRECT — proved** | The left inequality restricts the full upper-column sum. The additive injective map \(F\) gives a bijection of upper intervals, preserves order in both directions, and sends distinct source states to distinct mixed states. |
| Single-coefficient assertion | 212, 218 | **CORRECT — proved** | Taking \(u=\hat0\) in that interval isomorphism gives precisely the claimed coefficient. See Section 2 below. |
| Scalar inclusion (B.18) and consequence for formulas | 220–227 | **CORRECT — proved** | The map \(i\mapsto(2i,i)\) preserves every upper interval. It therefore embeds individual scalar upper Möbius values as well as their absolute sum. This valid map differs from, and improves the content dilation of, the map used in ANS-398. |
| Theorem B.7(1), (B.19) | 231–257 | **CORRECT — proved** | The product counts all mixed contents of scalar total \(n\). The logarithmic estimate and optimization yield \(3(\zeta(3)/4)^{1/3}\). |
| Theorem B.7(2), (B.20) | 259–263 | **CORRECT — proved** | Every strict chain extends to a saturated chain with \(r-2\) interior elements. The two branching bounds give the two displayed estimates. The count \(d\le(2n)^{2/3}\) is valid at every intermediate state. |
| Theorem B.7(3) | 265–271 | **CORRECT — proved** | Mixed blocks have mass at least three, so \(r\le n/3\). Combining this with the second coefficient bound gives \(4/9\); summing over the subexponential number of states does not change that leading constant. |
| Full-mass comparison (B.21) and constant \(2\) | 273–280 | **CORRECT — proved** | Both constants follow as stated. See Section 2 below. |
| Corollary B.8 and separate coefficient/source estimates | 284–295 | **CORRECT — proved** | The dilation has total mass \(3(a+b)\), and preserves the diagonal. The single-coefficient embedding proves part 2 directly, without source estimates. |
| Weighted sum (B.22) and largest-term equivalence | 295–302 | **CORRECT — proved** | If \(D_t\) denotes the largest absolute summand, then \(D_t\le A(a,b)\le|\mathcal C_t|D_t\). The subexponential factor can be absorbed into the exponential base. |
| Scope and open points | 306–308 | **CORRECT** | The obstruction is restricted to the specified recurrence and its iterated majorants. The one-step route, ANS-120 (27), and the weighted-sum question remain open. Equal-block vanishing follows from the unique proper atom of \(I_r\); the absence of other zeros is explicitly a finite computation. |

The mathematical claims agree with ANS-396 and ANS-398. The draft also incorporates the substantive wording corrections requested by their two referee reports.

## 2. The two additional assertions

### (B.21): \(4/3\), compared with \(2\)

**CORRECT — proved.** Put \(m=a+b\). The image content in (B.17) has scalar mass \(3m\). Consequently,
\[
\begin{aligned}
\log\mathcal M(a,b)
&\le \log L(2a+b,a+2b)\\
&\le \frac49(3m)\log(3m)+O(m)\\
&=\frac43m\log m+O(m).
\end{aligned}
\]
There is no additional factor from summing coefficients: that sum is already included in \(L\).

For the earlier bound, ANS-071 §6, (14), gives
\[
|\mu(u,\hat1)|\le \frac{r!(r-1)!}{2}
\]
when \(u\) has \(r\ge2\) blocks. Since \(r\le m\), and ANS-110 gives \(\log|V_{(a,b)}|=O(m^{2/3})\), summation gives
\[
\log\mathcal M(a,b)\le2m\log m+O(m).
\]
Thus the comparison in lines 273–280 is accurate.

### \(\nu(a,b)\) as one coefficient

**CORRECT — proved.** The bottom of \(V_{(a,b)}\) consists of \(a\) copies of \((1,0)\) and \(b\) copies of \((0,1)\). Its image under \(F\) is \(P_{a,b}\). Hence
\[
[\hat0,\hat1]_{V_{(a,b)}}
\cong
[P_{a,b},\{(2a+b,a+2b)\}],
\]
so
\[
\nu(a,b)=
\mu\!\left(P_{a,b},\{(2a+b,a+2b)\}\right).
\]
This also covers \(a=0\) or \(b=0\), provided \(a+b\ge1\).

## 3. Required replacement text

**GAP — summary wording only, line 16.** The phrase “grows faster than every exponential in \(k\)” can assert growth at every sufficiently large \(k\). Theorem B.4 proves a superexponential lower bound along a specified subsequence, which suffices to exclude every uniform exponential upper bound. No stronger all-index conclusion is established in the appendix.

Replace the entire numbered item 1 at line 16 with:

> 1. If every term of **this recurrence** is replaced by its absolute value, the resulting bound for \(|\nu(k,k)|\) admits no upper bound \(C^k\) valid for all \(k\ge2\), with a constant \(C\). The same conclusion holds if all contributions of smaller total content are first evaluated exactly and the triangle inequality is then iterated at every state of \(\mathcal C_{(k,k)}\). The superexponential lower bounds proved in Theorem B.4 hold along \(k=3q(q+1)\).

No replacement of a numbered mathematical statement or proof in B.2–B.7 is required.

## 4. Verification performed

**Numerical verification:** I ran the submitted [`verify_absolute.py`](../papers/moebius-order/verify/verify_absolute.py) **once**, with its default parameters \(8,14\). It exited with code **0**, printed **`ALL OK`**, and its complete output matched the submitted [`verify_absolute.out`](../papers/moebius-order/verify/verify_absolute.out) byte for byte.

The run reproduced:

- All first-table values for \(2\le k\le8\), including \(K\), \(K_t\), the one-step bound, \(A\), and \(L\).
- The coefficient counts and masses through \(k=14\), and the stated zero-coefficient observations.
- The 14 embedding comparisons, the scalar checks for \(1\le m\le6\), the seeds for \(0\le r,s\le6\), and the four saturated-chain counts.
- The intended failures of all three mutation controls.

An additional program, `independent_check.py` (not published), generated upper intervals through labelled set partitions rather than binary-merge reachability. Its completed exact-integer checks covered all **27 totals with \(1\le a+b\le6\)**, **274 states**, **274 interval/coefficient comparisons**, and **247 instances of both coefficient bounds**. All passed after correcting a tuple-order normalization error in that scratch program.

These finite computations verify examples and proof ingredients; they do not establish asymptotic growth. No external novelty searches were repeated, no novelty claim is made, and no task component remained blocked.

---

*Editorial note (2026-12-24; added on publication, not part of the report).* The replacement of Section 3 has been made. SHA-256 of the submitted `section.md`: `ab9c11dd011351fbafcad1ce6677d634d73525d28599437d8ae9cafa7fbecef5`; the program and its output are published unchanged. After this review the published appendix was changed only in its status and source paragraphs, in links, in headings and notation (`\lbrace`, `\rbrace` for braces and no thin spaces in inline formulas), and in one sentence of Section B.8, which now names the subsequence $k=3q(q+1)$. SHA-256 of the report before these changes: `591b6d79941f5d05cbff5ac96a05a2d1a035f4007980d32d763387c888686db1`.
