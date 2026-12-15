# ANS-220: adversarial referee report on ANS-218 (rank numbers, kernel preservation via LC-positivity)

**Provenance.** This report was written by an AI system of the same model family as the author of ANS-218. **No human has checked this report or its computations.** All computations below use referee code written from scratch in the REQ-220 working folder; the author's programs were read but never imported or executed.

## Summary table

| ANS-218 item (lines) | Verdict | Note |
|---|---|---|
| §1 kernel facts: positivity, degree, support of \(Q_i\); statement of KP (L21–28) | **CORRECT** | Kernel identity re-verified by brute-force enumeration (all 274 splits \((\beta,1^j)\) of total mass \(\le 10\)). |
| Lemma 1, WY \(\Rightarrow\) preservation (L38–44) | **CORRECT** (for \(K_\beta\)); **CORRECT BUT INCOMPLETELY WRITTEN** as a lemma about general kernels | Abel summation, endpoints, odd/even \(m\) all fine. The hypothesis "\(k\ge2\)" silently uses \(K(0,r)=0\). |
| Equivalence with Wang–Yeh LC-positivity (L46) | **CORRECT** | Coefficient identity re-derived. Wang–Yeh full text not read by the referee either; abstract-level definition matches. |
| Sharpness: interval support (L50) | **CORRECT** | Control \(x=e_1+e_5\), \(\beta=(2)\): output \((0,1,2,1,0,15,6,1)\), not LC. |
| Sharpness: index \(r=0\); "fails **exactly** when the core row fails" (L8, L51) | **CORRECT BUT INCOMPLETELY WRITTEN** | "core non-LC \(\Rightarrow\) WY fails" is a one-line proof (the \(m=0\) term) that is not written down. The converse is only computed (author: 4 cores; referee: all 138 cores of mass \(\le10\), \(k\le30\), no mismatch). It should not be labelled PROVED. |
| Real-rootedness remark (L8, L52) | **CORRECT BUT INCOMPLETELY WRITTEN** | The cited witness (\(P_{(3)}\), \(P_{(2,1,1)}\)) is the core row, not the kernel output. The right witness is \(K_{(3)}e_1=W_\bullet(3,1)=t(1+3t+2t^2+t^3)\), which has two non-real roots (checked). |
| Certificate method (L56–60): polynomiality, shift, small \(k\) | **CORRECT** | No interpolation is involved. See (b), (c) below. Implicit: \(k=1\) is trivial because \(y_0=0\). |
| Theorem 2 (L62–67) | **CORRECT** (independently re-certified) | All 271 cores of mass \(\le12\) and \((a)\), \(13\le a\le40\): no negative coefficient, no small-\(k\) failure, and identical prefix counts and minimal shifts. |
| Corollary 3 (L71–77), including \(j=1\) | **CORRECT**; a citation is missing | The LC of Stirling rows \(S(j,\cdot)\) is used without a reference (classical: real-rootedness of the Bell/Touchard polynomials). |
| Conjecture 4, §4 (L90–94) | Properly labelled | Consistent with referee scans beyond mass 12 (below). |
| §3 heuristics (L81–88) | Not audited in detail | Correctly marked "Not done". |
| §5 literature (L96–104) | **CORRECT**, one incomplete citation | Ahmia's paper has a second author (H. Belbachir). |
| §6 computations (L106–122) | Partially reproduced, **CORRECT** where reproduced | Exact two-colour \((a,b)\), \(a,b\le80\): agrees. Other rows not re-run. |

No WRONG item and no GAP were found in the mathematics. All the corrections are about wording, labels and citations.

---

## 1. Mathematical audit

### (a) Lemma 1: WY implies preservation

- *Expansion.* \(y_k^2-y_{k-1}y_{k+1}=\sum_{r,s}[K(k,r)K(k,s)-K(k-1,r)K(k+1,s)]x_rx_s\). Symmetrising over \(\{r,s\}\) gives exactly the \(C_k(r,s)\) of L34–35, including the factor 2 for \(r<s\) and the single term for \(r=s\). Grouping by \(m=r+s\) with \(1\le r\le m/2\) is exhaustive. For the kernels \(K_\beta\) all sums are finite, because \(K_\beta(k,r)\ne0\) forces \(k-b\le r\le k\).
- *Monotonicity of \(z_r=x_rx_{m-r}\) on \(1\le r\le\lfloor m/2\rfloor\).* Take \(r\) with \(r+1\le\lfloor m/2\rfloor\), so \(r+1\le m-r-1\). If \(z_r>0\), interval support makes \(x_r,\dots,x_{m-r}\) all positive. Log-concavity then makes \(x_{i+1}/x_i\) nonincreasing on that range, and comparing \(i=r\) with \(i=m-r-1\ (\ge r)\) gives \(z_{r+1}\ge z_r\). This is where interval support is used, and it is used correctly. The text's "since \(r\le m-r-1\)" is exactly the condition needed.
- *Endpoints and parity.* For even \(m\) the last index \(r=m/2\) carries \(C_k(r,r)z_r=C_k(r,r)x_r^2\), and the argument is unchanged. For odd \(m\) the top index is \((m-1)/2\), and \(z\) is never compared beyond it. \(\Delta_1=z_1\ge0\) with \(z_0:=0\). Abel summation gives \(\sum_\ell\Delta_\ell\Sigma_k(m,\ell)\) with \(\Sigma_k(m,\ell)\) as in (WY). **Correct.**
- *Small \(k\).* Lemma 1 assumes (WY) only for \(k\ge2\). For \(k=1\) one needs \(y_1^2\ge y_0y_2\). This holds because \(y_0=\sum_{r\ge1}K(0,r)x_r=0\) for \(K_\beta\) (\(K_\beta(0,r)=0\) when \(r\ge1\)). For a general nonnegative kernel the lemma as stated is false at \(k=1\) unless \(K(0,\cdot)=0\) or (WY) is also required at \(k=1\). It is harmless here but should be stated (L38).
- *Output support.* By positivity of \(Q_0,\dots,Q_b\), the support of \(y\) is \([\min\text{supp}\,x,\ \max\text{supp}\,x+b]\), an interval (L28). Correct.

**Equivalence with LC-positivity (L46).** The coefficient of \(q^m\) in \(A_k^2-A_{k-1}A_{k+1}\), with \(A_k=\sum_{r\ge\rho}K(k,r)q^r\), is \(\sum_{r+s=m,\ r,s\ge\rho}[\dots]=\sum_{\rho\le r\le m/2}C_k(r,m-r)=\Sigma_k(m,\rho)\). This is correct. \(K_\beta(k,r)=0\) for \(r>k\), so \(K_\beta\) is a lower-triangular array as in Wang–Yeh, with the column index shifted to start at 1.

### (b) Why the partial sums are polynomials in \(k\), and how they are identified

There is **no interpolation**, so no degree bound is needed. For \(r\ge1\), \(\binom{d+r-1}{d}=r(r+1)\cdots(r+d-1)/d!\) is an exact polynomial identity on the integers \(r\ge1\). Hence \(Q_i(r)\) is a polynomial in \(r\) on \(r\ge1\) by its defining formula (L24–26). For \(k\ge b+2\) every nonzero \(C_k(r,s)\) has \(r,s\in[k-b-1,k+1]\subset[1,\infty)\), and each factor \(K(k+e,k-o)\) equals \(Q_{e+o}(k-o)\) with fixed offsets. So each prefix of the centre-outward sum, for a fixed offset pattern \((o_r,o_s)\), is literally a polynomial in \(k\). A pair with one index outside the window contributes \(C_k=0\), so the restriction to the window loses nothing. The author's `symb.py` builds these polynomials symbolically from this formula, and so does the referee's code (integer arithmetic in \(h\), scaled by \(L=\prod\beta_j!\)). The referee additionally checked, for every certified core, that the polynomials evaluated at \(k=b+2,b+3,b+4\) equal the exact integer partial sums: no mismatch occurred in any of the 299 cores.

A side observation: with \(k=b+2+h\), each \(K\) is itself in \(\mathbb Q_{\ge0}[h]\), because each factor is \((h+c+t)\) with \(c\ge1\). The content of the certificate is therefore entirely in the cancellations inside \(C\).

### (c) Coverage of all \(k\)

Nonnegative coefficients of \(P(b+2+h)\) give \(P(k)\ge0\) for every integer \(k\ge b+2\). The exact integer check runs over \(2\le k\le b+4\) (the author's `check(K,b,worst+2)` with `worst = b+2`; the referee's runs to \(b+5\)). \(k=1\) is trivial (see (a)), and \(k\le0\) gives \(y_k=0\). Every \(k\) is covered. In the integer range the window is cut at \(r\ge1\), so the boundary \(r=0\) is handled correctly there and nowhere needs the polynomial formula.

### (d) Corollary 3, starting at \(j=1\)

For \(j=1\) the input is \(x=e_1\): LC, with interval support \(\{1\}\). For \(j\ge2\) the input is \(x_r=S(j,r)\), \(1\le r\le j\): positive on \([1,j]\) and LC. So the hypotheses of Lemma 1 hold. Lemma 1 never uses any property of the core row \(W_\bullet(\beta)\). Since the index \(r=0\) is excluded, the core row never enters, so the core need not be LC. This is consistent with \((4,4)\) failing while \((4,4,1^j)\) passes for all \(j\). **Correct.** The LC of \(S(j,\cdot)\) is classical but should be cited.

### Domain statement with \(r=0\) (L8, L51)

When index 0 is adjoined, the \(m=0\) group is the single term \(C_k(0,0)=W_k(\beta)^2-W_{k-1}(\beta)W_{k+1}(\beta)\). So "core row non-LC \(\Rightarrow\) (WY) fails" is immediate (worth writing). The converse is not proved. Referee computation (`t4_r0.py`) over all 138 cores of mass \(\le10\) and \(1\le k\le30\): (WY) with \(r=0\) fails exactly for the 11 cores whose rows are non-LC (\((4)\)–\((10)\), \((4,4)\), \((5,4)\), \((6,4)\), \((5,5)\)) and holds for the other 127. "Exactly" is therefore well supported, but only as a finite computation. The table label "PROVED / COMPUTED" should separate the two directions.

---

## 2. Independent computations (referee code, REQ-220)

| Script | What | Result |
|---|---|---|
| `ref.py` | brute-force \(W_k\) (enumerate set partitions of a word, then deduplicate into multisets of multisets); own Euler-product DP; own kernel | — |
| `t1_identity.py 10` | DP vs brute force on all 138 shapes of mass \(\le10\); kernel identity vs brute force on all 274 splits \((\beta,1^j)\), \(j\ge1\) | all equal |
| `t2_lc.py small` | LC and unimodality of \((\beta,1^j)\): all 66 cores of mass \(\le8\), \(j\le6\); \((a)\), \(a\le12\), \(j\le8\); \((a)\), \(13\le a\le40\), \(j\le12\); all cores of mass 9–12, \(j\le3\) | 0 failures |
| `t2_lc.py obstr` | obstruction family with singletons: \((a,b,1^j)\), \(4\le b\le a\le25\), \(j\le3\) (759 rows, mostly **outside** the certified range \(a+b\le12\)); \((a,b,c,1^j)\), \(4\le c\le b\le a\le10\), \(j\le2\) | 0 failures |
| `t2_lc.py beyond` | uncertified cores: mass 13–16 with \(\le3\) colours, \(j\le2\); mass 13–14 with \(\ge4\) colours and parts \(\ge2\), \(j=1\) | 0 failures |
| `t3_cert.py` | full independent re-derivation of the Theorem 2 certificate (integer polynomials in \(h\), centre-outward prefixes, exact small-\(k\) check, consistency of polynomials with integers at \(k=b+2..b+4\)) for all 271 cores of mass \(\le12\) and \((a)\), \(13\le a\le40\) | 0 negative coefficients, 0 integer failures, 0 mismatches. Prefix counts and minimal shift \(b+2\) **identical** to the author's records for all 299 cores (e.g. \((2)\):8, \((1,1)\):9, \((4)\):20, \((3,3)\):38, \((4,4)\):58, \((2,2,1)\):30, \((40)\):920) |
| `t4_r0.py` | \(r=0\) domain claim, 138 cores, \(k\le30\) | see §1 |
| `t5_twocolour.py 80` | exact \((a,b)\), \(1\le b\le a\le80\) (3,240 shapes) | all unimodal; LC fails exactly when \(4\le b\), and only at \(k=a+b-1\), matching §6 row 1 on this subrange |
| controls | \(K_{(2)}(e_1+e_5)\) is non-LC; core rows \((4),(4,4),(5,4)\) are detected as non-LC | detection works |

Not reproduced: the float two-colour scan for \(80<a\le200\), the slot-Burnside family scans \((3^m),(4^m),\dots\), and the parts-\(\le3\) scan of mass 41–70.

---

## 3. Literature check (bounded web searches; MathOverflow and Stack Exchange excluded and not fetched)

- **Wang–Yeh.** Y. Wang, Y.-N. Yeh, *Log-concavity and LC-positivity*, J. Combin. Theory Ser. A 114 (2007) 195–210, arXiv:math/0504164. Confirmed: citation, and the abstract's definition (for each \(r\), \(\sum_{k\ge r}a(n,k)q^k\) is \(q\)-log-concave in \(n\)) and main claim (LC-positive triangles preserve log-concavity). Its threshold-from-below form matches (WY) via the identity in §1(a). **Not verified:** the paper's exact convention on internal zeros and index ranges. The referee could not extract the PDF text, so this rests on the abstract. ANS-218 is self-contained on this point (Lemma 1), so nothing depends on it.
- **Ahmia.** *Log-Concavity and LC-Positivity for Generalized Triangles*, J. Integer Seq. 23 (2020) Article 20.5.3. The authors are **M. Ahmia and H. Belbachir**; ANS-218 lists only the first.
- **Szekeres.** Unimodality of \(p(n,k)\) in \(k\) is known for sufficiently large \(n\), without an explicit threshold. This is confirmed by secondary sources (Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of partitions*, Electron. J. Combin. 4(2) (1997) R6, and the 2026 preprint below). The Q. J. Math. 1951/1953 primary papers and the Stanley slides were not opened by the referee.
- **Padhi, arXiv:2610.14084.** Exists, with the stated title and claim: unimodality for all \(n\), analytic for \(n\ge10^5\) with certified constants, computation below. The report's "NOT VERIFIED" label is appropriate, and no claim of ANS-218 depends on it.
- **\(p(n)\) log-concave for \(n\ge26\) (Nicolas; DeSalvo–Pak).** Not re-searched. Consistent with the referee's background knowledge.
- **Overclaims.** None found in §5. The "NOT FOUND" statements are worded as bounded searches.

---

## 4. Requested corrections (all minor)

1. L38: state Lemma 1 for kernels with \(K(0,r)=0\) (or require (WY) also at \(k=1\)), and note that \(k=1\) is trivial for \(K_\beta\).
2. L8 / L51: write the one-line proof of "core non-LC \(\Rightarrow\) WY-with-0 fails"; label the converse COMPUTED, with its range.
3. L52: replace the core-row witness by \(W_\bullet(3,1)=t(1+3t+2t^2+t^3)\), the actual non-real-rooted kernel output.
4. L71: cite the log-concavity of \(S(j,\cdot)\).
5. L101: add the co-author Belbachir.
6. L56–60: say explicitly that the polynomials come from the defining formula (no interpolation). This is already true of the code, but a reader of the text alone cannot tell.

**Verdict.** Theorem 2 and Corollary 3 stand as computer-assisted proofs. The criterion is correctly proved, and the certificate has been independently re-derived with identical results. The remaining items are presentation and labelling issues.
