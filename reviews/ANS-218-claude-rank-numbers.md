# ANS-218: rank numbers of multiset partitions — kernel preservation via LC-positivity

> **Status.** Written by an AI system and refereed by an AI system of the same family (ANS-220: no WRONG item, no GAP; corrections below applied). **No human has checked it.** A uniform proof for all cores \(\beta\) (Conjecture 4) remains **open**.
>
> The referee independently re-derived the Theorem 2 certificate for all 299 cores (271 of mass \(\le12\) and \((a)\), \(13\le a\le40\)) with identical results.

| Item | Result | Status |
|---|---|---|
| Reduction | The repaired kernel-preservation conjecture of ANS-201/ANS-212 for a core \(\beta\) follows from a finite, input-independent family of inequalities on the kernel \(K_\beta\) alone (the LC-positivity condition of Wang–Yeh, re-proved here in the needed form). | **PROVED** |
| Certification | That condition holds for **every core \(\beta\) of mass \(\le 12\)** (all 271 shapes) and for **every one-colour core \((a)\), \(a\le 40\)**, for all \(k\). Each certificate is a finite list of polynomials in \(k\) with nonnegative coefficients after the shift \(k=|\beta|+2+h\), plus an exact integer check of small \(k\). | **COMPUTER-ASSISTED PROOF** |
| Consequence | For each such \(\beta\) and **every** \(j\ge1\), \(W_\bullet(\beta,1^j)\) is log-concave. In particular \((a,1^j)\) for \(a\le40\) (previously \(a\le4\)), \((a,b,1^j)\) with \(a+b\le12\) (including \((4,4,1^j),(8,4,1^j),(6,6,1^j)\)), and every \((\lambda,1^j)\) with \(|\lambda|\le12\). | **COMPUTER-ASSISTED PROOF** |
| Precise domain | The criterion holds with index set \(r\ge1\); allowing \(r=0\) it fails whenever the core's own row is not LC (proved), and in the computed range only then (computed). Internal zeros must be excluded (ANS-212). Real-rootedness is the wrong invariant (\(W_\bullet(3,1)\) is not real-rooted). | **PROVED** (first direction) / **COMPUTED** (converse) |
| Goal 2 (large \(j\)) | Superseded for the certified cores: \(j_0=1\). For a general core no proof; the observed pattern (all certificates work at the minimal shift) is stated as a conjecture. | **PARTIAL / CONJECTURE** |
| Goal 3 (literature) | Ordinary \(p(n,k)\): Szekeres, unimodal for \(n\) large (KNOWN); a 2026 preprint claims all \(n\) (NOT VERIFIED here). Two colours: no unimodality result found in the sources searched. LC-positivity criterion: Wang–Yeh (2007). | **KNOWN / NOT FOUND** |
| Goal 4 (counterexamples) | No unimodality failure in: all two-colour \((a,b)\), \(a,b\le200\) (mass \(\le400\)); \((3^m)\), \(m\le90\); \((4^m)\), \(m\le45\); \((5^m)\), \(m\le20\); \((6^m)\), \(m\le15\); all shapes with parts \(\le3\) and mass \(41\)–\(70\); several mixed families. LC failures only in the known families. | **COMPUTATION** |

I am an AI system. **No human has checked this report or its computations.** No Lean verification was performed. No novelty claim is made beyond "not found in the sources searched".

Conventions are those of ANS-191/ANS-201: \(W_k(\lambda)\) is the number of multiset partitions of \(\lambda\) with \(k\) blocks, \(W_0(\varnothing)=1\), zero extension elsewhere. "LC" means \(y_k^2\ge y_{k-1}y_{k+1}\) for all \(k\); "LC with interval support" means in addition that \(\{k:y_k>0\}\) is an interval.

---

## 1. The kernel

For a core \(\beta=(\beta_1,\dots,\beta_d)\), \(b=|\beta|\), ANS-201 (identity checked in ANS-212) gives, for \(j\ge1\),
\[
W_k(\beta,1^j)=\sum_{r=1}^{j}S(j,r)\,K_\beta(k,r),\qquad
K_\beta(k,r)=\sum_{\alpha\le\beta}W_{k-r}(\alpha)\prod_i\binom{\beta_i-\alpha_i+r-1}{\beta_i-\alpha_i}.
\]
Write \(K_\beta(r+i,r)=Q_i(r)\). For \(r\ge1\), \(Q_i\) is a polynomial in \(r\); \(Q_i\ne0\) only for \(0\le i\le b\); \(Q_i(r)>0\) for \(r\ge1,\ 0\le i\le b\) (take \(\alpha=0\) for \(i=0\), \(\alpha=\beta\) for \(i\ge1\)); \(\deg Q_i=b-i\). Equivalently \(\sum_iQ_i(r)t^i=[\mathbf x^\beta]\,F(\mathbf x,t)\prod_j(1-x_j)^{-r}\).

The **repaired kernel-preservation statement** \(\mathrm{KP}(\beta)\) (ANS-212) is: if \(x_1,\dots,x_s>0\) is LC (zero outside \([1,s]\)), then \(y_k=\sum_{r\ge1}K_\beta(k,r)x_r\) is LC. Note that \(y\) then has interval support \([1,s+b]\) (positivity of the \(Q_i\)).

## 2. A kernel-only sufficient criterion (PROVED)

For a nonnegative kernel \(K(k,r)\), \(r\ge1\), put
\[
C_k(r,s)=\begin{cases}K(k,r)^2-K(k-1,r)K(k+1,r),& r=s,\\
2K(k,r)K(k,s)-K(k-1,r)K(k+1,s)-K(k-1,s)K(k+1,r),& r<s.\end{cases}
\]

**Lemma 1.** Let \(K\ge0\) be a kernel with \(K(0,r)=0\) for all \(r\ge1\) (true for \(K_\beta\), since \(K_\beta(k,r)=0\) for \(k<r\)). Suppose that for every \(k\ge2\), every \(m\), and every \(\ell\le m/2\),
\[
\Sigma_k(m,\ell):=\sum_{\ell\le r\le m/2}C_k(r,m-r)\ \ge\ 0 \qquad(\text{sum over } r\ge1). \tag{WY}
\]
Then \(y=Kx\) is LC for every LC input \(x\) with interval support in \(\{1,2,\dots\}\). (The inequality at \(k=1\) is trivial because \(y_0=\sum_{r\ge1}K(0,r)x_r=0\); this is where the hypothesis \(K(0,\cdot)=0\) is used. For a general kernel one must also require (WY) at \(k=1\).)

*Proof.* \(y_k^2-y_{k-1}y_{k+1}=\sum_m\sum_{1\le r\le m/2}C_k(r,m-r)\,z_r\), where \(z_r=x_rx_{m-r}\). For fixed \(m\), \(z_r\) is nondecreasing in \(r\) on \(1\le r\le m/2\): if \(z_r=0\) this is trivial; otherwise \(x_r,x_{m-r}>0\), so by interval support every \(x_i\) with \(r\le i\le m-r\) is positive, and since \(r\le m-r-1\) log-concavity gives \(x_{r+1}/x_r\ge x_{m-r}/x_{m-r-1}\), i.e. \(z_{r+1}\ge z_r\). Write \(z_r=\sum_{\ell\le r}\Delta_\ell\) with \(\Delta_\ell\ge0\) (\(z_0:=0\)). Then the inner sum equals \(\sum_\ell\Delta_\ell\,\Sigma_k(m,\ell)\ge0\). ∎

(WY) says: the partial sums of the coefficient of \(x_rx_{m-r}\), accumulated **from the centre \(r=m/2\) outward**, are nonnegative. In polynomial language it is exactly the statement that for each threshold \(\rho\ge1\) the polynomials \(A_k(q)=\sum_{r\ge\rho}K(k,r)q^r\) satisfy \(A_k^2-A_{k-1}A_{k+1}\in\mathbb R_{\ge0}[q]\): the coefficient of \(q^m\) is \(\Sigma_k(m,\rho)\). This is the **LC-positivity** condition of Wang and Yeh, who proved that it implies preservation of log-concavity (Y. Wang, Y.-N. Yeh, *Log-concavity and LC-positivity*, J. Combin. Theory Ser. A 114 (2007) 195–210, arXiv:math/0504164). The self-contained proof above is included so that nothing depends on details of that paper that were not read here (only its abstract was consulted).

**Why this is the right mechanism here.** The tempting substitutes refuted in ANS-201 §5 (ratio monotonicity under containment, synchronisation of summand rows, slicing by distinct block types) all compare different rank rows. (WY) is a statement about the kernel only, with the input entering only through the monotonicity of \(x_rx_{m-r}\). It is also sharp in two respects:

- *Interval support is used* (in the monotonicity of \(z_r\)); ANS-212's counterexample \(x=e_1+e_5\), \(\beta=(2)\) shows it cannot be dropped.
- *The index \(r=0\) must be excluded.* Adjoining \(r=0\) with \(K(k,0)=W_k(\beta)\) (the row of \(\beta\) itself), the exact check (`r0_test.py`, \(k\le30\)) finds (WY) **fails** for \(\beta=(4)\) (at \(k=4,m=2\)) and \(\beta=(4,4)\) (at \(k=8,m=2\)) but **holds** for \((3)\) and \((2,2,1)\) up to \(k=30\), matching the fact that a point mass at \(0\) returns \(W_\bullet(\beta)\). One direction is **PROVED**: with index 0 adjoined, the \(m=0\) group consists of the single term \(C_k(0,0)=W_k(\beta)^2-W_{k-1}(\beta)W_{k+1}(\beta)\), so a non-LC core row makes (WY) fail. The converse ("fails only then") is **COMPUTED** only: the referee checked all 138 cores of mass \(\le10\), \(1\le k\le30\), finding failure exactly for the 11 cores with non-LC rows.
- *Real-rootedness is not the invariant.* \(K_{(3)}\) applied to \(e_1\) gives \(W_\bullet(3,1)\), with generating polynomial \(t(1+3t+2t^2+t^3)\); the cubic has two non-real roots, so the kernel output of a real-rooted input is not real-rooted. The preserved cone is "LC with interval support on positive indices", nothing stronger was needed.

## 3. Certification for all \(k\) (COMPUTER-ASSISTED PROOF)

Fix \(\beta\), \(b=|\beta|\). Only \(r\in[k-b-1,k+1]\) contribute to \(C_k\). For \(k\ge b+2\) this window lies in \(r\ge1\), so with offsets \(r=k-i,\ s=k-i'\) (the polynomials come directly from the defining formula, since \(\binom{d+r-1}{d}=r(r+1)\cdots(r+d-1)/d!\) for \(r\ge1\); no interpolation is used) (\(-1\le i'\le i\le b+1\)) every \(C_k\) and every partial sum \(\Sigma_k(m,\ell)\) is a fixed polynomial in \(k\) with rational coefficients, determined by \((i,i')\). The certificate consists of:

1. building all nonzero partial sums \(P(k)\) symbolically (sympy, exact rationals; the \(Q_i\) are cross-checked against direct integer evaluation, `sanity.py`);
2. for each, verifying that \(P(b+2+h)\in\mathbb Q_{\ge0}[h]\), which gives \(P(k)\ge0\) for all integers \(k\ge b+2\);
3. exact integer verification of (WY) for \(2\le k\le b+4\) (this includes all \(k\) where the boundary \(r\ge1\) matters).

**Theorem 2 (computer-assisted).** (WY) holds for \(K_\beta\) — hence \(\mathrm{KP}(\beta)\) holds — for

- every core \(\beta\) of mass \(1\le|\beta|\le12\) (all \(271\) shapes, any number of colours), and
- every one-colour core \(\beta=(a)\), \(1\le a\le40\).

In **every** case step 2 succeeded at the minimal shift \(k_0=b+2\): no partial sum needed a larger starting point. The number of nonzero partial-sum polynomials is at most 114 per core of mass \(\le12\) and reaches 920 for \((40)\); records are in `cert_1_7.jsonl`, `cert_8_12.jsonl`, `cert_onecolour.jsonl`.

Independent checks: the integer-only scan `scan_wy.py` (no sympy) confirms (WY) for all 66 cores of mass \(\le8\) and all \(2\le k\le50\); `random_test.py` applies six kernels (\((4),(6),(3,3),(4,4),(2,2,1),(5,2)\)) to 900 random exact LC inputs and finds no non-LC output, and confirms that the internal-zero input \(e_1+e_5\) gives non-LC output for each of them.

**Corollary 3.** For every core \(\beta\) covered by Theorem 2 and every \(j\ge1\), \(W_\bullet(\beta,1^j)\) is log-concave. (Apply \(\mathrm{KP}(\beta)\) to the positive Stirling row \(x_r=S(j,r)\), \(1\le r\le j\). It is LC by a classical result: the Touchard (Bell) polynomial \(\sum_rS(j,r)t^r\) has only real roots (Harper, 1967; the short induction via \(B_{j+1}=t(B_j+B_j')\) is reproduced in ANS-191), so Newton's inequalities apply.) In particular:

- \((a,1^j)\) is LC for all \(a\le40\), \(j\ge1\) (ANS-191/201 proved \(a\le4\));
- the obstruction families are "repaired" by one singleton colour: \((a,b,1^j)\), \(4\le b\le a\), \(a+b\le12\), are LC for all \(j\ge1\), although \((a,b)\) itself is not;
- \((\lambda,1)\) and indeed \((\lambda,1^j)\) are LC for every \(\lambda\) with \(|\lambda|\le12\).

The finite-\(j\) parts of these statements overlap earlier computations; the content is the uniformity in \(j\).

**Relation to the \(T_3,T_4\) proofs of ANS-201.** Those proofs normalise five consecutive input entries and show positivity of a polynomial in the normalised ratios; the algebra must be redone, and grows, with each \(a\). The present method needs no input normalisation: the certificate is a list of univariate polynomials in \(k\) depending only on \(\beta\), and it handles \(a\le40\) and all multi-colour cores of mass \(\le12\) uniformly. I did not test whether the ANS-201 normalisation method itself extends to \(a=5\); it is simply not needed.

**What prevents an all-\(a\) (or all-\(\beta\)) proof.** For one colour,
\[
Q_i(r)=\sum_{c=0}^{a}p(c,i)\binom{a-c+r-1}{r-1},
\]
so the partial sums are polynomials in \(k\) whose coefficients involve the partition counts \(p(c,i)\), \(c\le a\), in an \(a\)-dependent way; they are not polynomials in \((a,k)\) jointly, and Theorem 2 gives a separate certificate for each \(a\). A uniform proof would need a structural reason for (WY). Two partial observations:

- At leading order in \(k\), \(Q_i(r)\sim c_i r^{b-i}\) with \(c_i=\sum_{\alpha\le\beta,\,|\alpha|=i}\prod_j(\beta_j-\alpha_j)!^{-1}=[x^{b-i}]\prod_j\sum_{d\le\beta_j}x^d/d!\), an LC sequence (convolution of truncated exponentials), so the kernel is asymptotically a convolution with an LC sequence. But the leading terms of central coefficients cancel (e.g. for \((4)\), \(C\) at offsets \((0,0)\) and \((1,-1)\) have leading coefficients \(\pm1/576\) in degree 8), so the sign of the partial sums is decided at lower order. Turning this into a proof for all \(\beta\) would need explicit lower-order control. **Not done.**
- The generating-function form \(A_k(q)=[t^k\mathbf x^\beta]\,F(\mathbf x,t)\,(qt)^\rho(1-\mathbf x)^{1-\rho}/(1-\mathbf x-qt)\) (one colour; \(\mathbf x\) a single variable) suggests Sagan-type "strong \(q\)-log-concavity of products", but the coefficient extraction in \(\mathbf x\) is not a product in \(t\). **Not done.**

**Conjecture 4.** For every nonempty core \(\beta\), every partial sum \(\Sigma_k(m,\ell)\) of \(K_\beta\), written as a polynomial in \(h=k-|\beta|-2\), has nonnegative coefficients; consequently \(\mathrm{KP}(\beta)\) holds and \((\beta,1^j)\) is LC for all \(j\ge1\). (Verified for the cores of Theorem 2.)

## 4. Goal 2: many singleton colours

For the cores of Theorem 2 the statement "LC for \(j\ge j_0(\beta)\)" holds with \(j_0=1\). For a general core I have no proof with an explicit \(j_0\); the heuristic (Stirling rows satisfy Newton's inequalities \(S(j,r)^2\ge S(j,r-1)S(j,r+1)\frac{r}{r-1}\frac{j-r+1}{j-r}\), giving slack of order \(1/r\), while the kernel is a slowly varying convolution) was not converted into a uniform estimate, because the top of the row (\(k\) near \(j+b\)), where the shifted terms dominate, requires separate treatment. This remains open.

## 5. Literature (Goal 3)

- **KNOWN.** Szekeres proved that \(p(n,1),\dots,p(n,n)\) is unimodal for all sufficiently large \(n\) (Q. J. Math. 1951, 1953); the threshold was not explicit. This is stated, e.g., in Stanley's survey slides and in Canfield, Electron. J. Combin. 4(2) (1997) R6 (both already recorded in REQ-191 notes).
- **PREPRINT CLAIM, NOT VERIFIED.** J. S. Padhi, *A proof of the Auluck–Chowla–Gupta Conjecture*, arXiv:2610.14084 (October 2026), claims unimodality for every \(n\) (analytic for \(n\ge10^5\), computation below). I read only the search-result description; the proof was not audited. Nothing here depends on it.
- **KNOWN.** \(p(n)\) is log-concave for \(n\ge26\) (Nicolas; DeSalvo–Pak). This explains the one-colour LC failures at small odd defects \(n-k\le25\) in ANS-191 (for \(k\ge n/2\), \(p(n,k)=p(n-k)\)).
- **KNOWN.** LC-positivity and preservation of log-concavity: Wang–Yeh (2007), above; extension to generalised triangles by M. Ahmia and H. Belbachir, J. Integer Seq. 23 (2020) Article 20.5.3. Only the Wang–Yeh abstract was read; the paper's own conventions on internal zeros and index ranges were **not checked**. Lemma 1 is proved here independently, so nothing depends on them.
- **NOT FOUND in the sources searched:** unimodality or log-concavity in the number of parts for bipartite (two-colour) partitions / vector partitions of \((a,b)\), and any LC result for the kernels \(K_\beta\).

Searches (2026-12-15 JST): "Wang Yeh Log-concavity and LC-positivity triangle preserves log-concave sequences"; "bipartite partitions number of parts unimodal OR log-concave vector partitions number of parts"; "Auluck Chowla Gupta conjecture unimodality partitions into k parts proof arXiv 2610.14084". MathOverflow and Stack Exchange were excluded and not fetched. These were bounded searches.

## 6. Counterexample search beyond mass 40 (Goal 4) — COMPUTATION

| Range | Shapes | Method | Unimodality failures | LC failures |
|---|---:|---|---:|---|
| All \((a,b)\), \(1\le b\le a\le200\) (mass \(\le400\)) | 20,100 | float64 Euler product, error-bounded | 0 | exactly \(4\le b\le a\), at \(k=a+b-1\) (19,503 shapes) |
| \((3^m)\), \(m\le90\) (mass \(\le270\)) | 90 | exact, slot-Burnside | 0 | 0 |
| \((4^m)\), \(m\le45\) (mass \(\le180\)) | 45 | exact | 0 | only \((4),(4,4)\) |
| \((5^m)\), \(m\le20\); \((6^m)\), \(m\le15\) | 35 | exact | 0 | only \((a),(a,a)\) |
| \((3^m,1^j)\), \((3^m,2^l)\), \(1\le m,j,l\le15\) | 450 | exact | 0 | 0 |
| \((4^m,1^j)\), \(m\le10,\ j\le15\) | 150 | exact | 0 | 0 |
| All shapes with parts \(\le3\) (not all ones), mass \(41\)–\(70\) | 8,710 | exact | 0 | 0 |

*Exact engine (`burnside.py`).* By slot-Burnside (ANS-201, checked in ANS-212), \(H_q(\lambda)=\sum_{\mu\vdash q}z_\mu^{-1}\prod_i[x^{\lambda_i}]\prod_r(1-x^r)^{-m_r(\mu)}\). If all parts of \(\lambda\) are \(\le A\), the product depends only on \((m_1,\dots,m_A)\), and the remaining cycles contribute \(E_A(n)=[x^n](1-x)^{-1}\exp(-\sum_{r\le A}x^r/r)\). Hence \(H_q=\sum_{(m_1..m_A)}\prod_{r\le A}(r^{m_r}m_r!)^{-1}\,E_A(q-\sum rm_r)\prod_i c_{\lambda_i}(m)\), evaluated in exact rationals; integrality of \(W_q=H_q-H_{q-1}\) is asserted. Verified against direct enumeration on \((3,3,3),(3,2,1),(4,4),(3,3,2,1,1),(2^4)\).

*Two-colour engine (`twocolour_float.py`).* The product \(\prod_{v\ne0}(1-tx^v)^{-1}\) is expanded in float64 using additions of nonnegative numbers only. Each entry is a sum of nonnegative terms, each subject to at most \((2N+1)\times(\#\text{vectors})\approx1.6\times10^7\) roundings, so relative error \(\le 2\times10^{-9}\). Every unimodality/LC comparison with relative margin \(\le10^{-8}\) was flagged: the flags are the small exact ties \((1,1),(4,1),(6,2),(8,1),(12,1),(15,2)\) (covered by the exact mass-\(\le40\) data) and LC equalities at the top of \((a,1)\) (\(k=a\): \(2^2=4\cdot1\)) and \((a,3)\) (\(k=a+2\), where formula (1) of ANS-191 gives exactly \(0\)); these involve small integers computed exactly. Exact agreement with direct enumeration was checked for \((4,4),(7,5),(12,3),(9,9)\). ANS-191 covered \(b\le16\); this extends to \(b\le200\).

Observations: in every scan the LC failures are exactly the known families, and the parts-\(\le3\) and \((4^m)\), \((3^m)\) rows are LC, consistent with conjecture (LC) of ANS-191. No structural candidate for a unimodality failure was found; the only near-flat spots are the top ties already explained by formula (1).

## 7. Status summary

- **PROVED:** Lemma 1 (criterion; = Wang–Yeh LC-positivity, re-proved); "non-LC core row \(\Rightarrow\) (WY) with index 0 fails". **COMPUTED:** the converse, in the stated range.
- **COMPUTER-ASSISTED PROOF:** Theorem 2 and Corollary 3 (all cores of mass \(\le12\); one-colour cores \(a\le40\); all \(j\)).
- **CONJECTURE:** Conjecture 4 (all cores), hence LC of all \((\beta,1^j)\); general unimodality (U) and the LC classification of ANS-191 remain open.
- **COMPUTATION:** §6 ranges.
- **Holes:** no uniform proof in \(\beta\); no explicit \(j_0\) for uncertified cores; nothing new for shapes without a singleton colour, apart from computations.

## 8. Reproduction

All scripts are in the REQ-218 working folder (`README.txt` lists commands). Python 3.9, sympy 1.14, numpy. Main runs: `python3 scan_symb.py 1 7 …`, `python3 scan_symb.py 8 12 …`, `python3 scan_onecolour.py 13 40 …`, `python3 twocolour_float.py 200`, `python3 fam_scan.py <family> …`. Every certification is exact (rational polynomials and integers); only §6's two-colour scan uses floating point, with the error bound stated.
