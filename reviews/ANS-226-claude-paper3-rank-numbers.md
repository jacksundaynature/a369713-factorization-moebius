# ANS-226: paper 3 (rank numbers): consolidated manuscript and independent verifier

**Provenance.** Written by Anthropic Claude (author role). No human has checked this manuscript, the verifier, or this report. The manuscript has not been refereed. Nothing was checked in Lean.

Package: `claude/REQ-226/rank-numbers/` (paper.md, README.md, inconsistencies.md, certificates/, certificate_manifest.json, verify/verify.py, verify/run_all.py, verification_summary.txt, verification_summary_full.txt).

## 1. Theorems in their final wording (labels as in the paper)

- **Theorem 2.4 (proved).** $W_k(\beta,1^j)=\sum_{r=1}^{j}S(j,r)K_\beta(k,r)$ for every shape $\beta$ and $j\ge1$, where $K_\beta(k,r)=\sum_{\alpha\le\beta}W_{k-r}(\alpha)\prod_i\binom{\beta_i-\alpha_i+r-1}{\beta_i-\alpha_i}$.
- **Lemma 2.5 (proved).** $K_\beta(k,r)=0$ unless $r\le k\le r+b$; $Q_i(r)=K_\beta(r+i,r)$ is positive and polynomial of degree $b-i$ on $r\ge1$; $K_\beta$ preserves interval support.
- **Lemma 3.1 (proved).** If $K\ge0$, $K(0,r)=0$ for $r\ge1$, and (WY) holds for every $k\ge2$, then $Kx$ is LC for every nonzero LC $x\ge0$ on $\mathbb Z_{\ge1}$ with interval support; for $K=K_\beta$ the class $\mathcal C$ is preserved.
- **Proposition 3.2.** (a) proved: interval support cannot be dropped ($\beta=(2)$, $x=e_1+e_5$ gives $(1,2,1,0,15,6,1)$). (b) proved one direction: with index $0$ adjoined, (WY) fails whenever the core row is not LC; the converse is computation only (138 cores of mass $\le10$, $k\le30$; failures exactly the 11 non-LC cores). (c) proved: column LC is necessary for preservation itself. (d) proved: real-rootedness is not preserved ($W_\bullet(3,1)=(1,3,2,1)$, discriminant $-23$).
- **Theorem 4.1 (proved).** $K_{(\beta',1)}=K_{\beta'}K_{(1)}$; $K_{(1)}$ satisfies (WY); hence $\mathrm{KP}(\beta')\Rightarrow\mathrm{KP}(\beta',1^s)$. **Proposition 4.2 (proved, explicit numbers):** fails for repeated colours ($K_{(2,2)}(\cdot,1)=(1,8,11,5,1)\ne(1,8,13,6,1)$).
- **Theorem 5.1 (computer-assisted; replayed).** (WY), hence $\mathrm{KP}(\beta)$, for all 271 shapes of mass $\le12$, all 925 cores with parts $\ge2$ of mass 13–22, and $(a)$ for $a\le120$ (fast mode covers everything except $(a)$, $81\le a\le120$, which needs `--full`).
- **Corollary 5.2 (computer-assisted; replayed).** If $\lambda$ has a simple colour and $\lvert c(\lambda)\rvert\le22$ or $c(\lambda)=(a)$, $a\le120$, then $W_\bullet(\lambda)$ is LC (and unimodal).
- **Conjecture 5.3.** (WY) certificate for every core.
- **Theorem 6.1 (proved).** $W_2^2\ge W_1W_3$ for every shape with $n\ge3$, strict for $d\ge2$.
- **Theorem 6.2 (proved).** $W_{n-1}^2-W_{n-2}W_n=\frac{d(d+1)(d+2)(3d-7)}{24}+(d-r)+d(r-s)+(r-u)$; fails exactly for $(a)$, $a\ge4$, and $(a,b)$, $a,b\ge4$.
- **Theorem 6.3 (computer-assisted; replayed).** LC at $k=n-2$ for every shape; at $k=n-3$ for every shape with $d\ge2$ (for $d=1$ exactly when $n\le7$).
- **Theorem 6.4 (computer-assisted; replayed).** LC at $k=3,4,5,6$ for every shape except $(4)$; $(5)$; $(6),(8)$; $(7),(9),(11),(13)$.
- **Corollary 6.5 (computer-assisted).** Complete exception list for $k\in\lbrace2,\ldots,6\rbrace\cup\lbrace n-3,n-2,n-1\rbrace$ (adds the $k=n-1$ and $k=n-3$ exceptions).
- **Conjecture 6.3b.** For every $m$ the only negative top coefficient is $M_m(u_{2m+2})=p(m)^2-p(m-1)p(m+1)$.
- **Theorem 7.1 (proved, no computer).** LC at $k$ for every shape with $d\ge\lceil\max\lbrace(k+1)\ln((k+1)!),k^2\ln16\rbrace\rceil$ ($=12,25,45,70,100$ for $k=2..6$).
- **Theorem 8.1.** (a) proved: failures for $(n)$, $n\ge4$, and $(a,b)$, $a,b\ge4$, at $k=n-1$. (b) proved (new here; uses DeSalvo–Pak/Nicolas): for $n\ge2r+2$, $p(n,\cdot)$ fails LC at $k=n-r$ iff $r$ is odd and $\le25$. (c) replayed: the complete one-colour failure table for $n\le2000$ (25,679 positions). (d) replayed: $(a,b)$, $a,b\le100$ (full), fails exactly for $b\ge4$ at $k=a+b-1$; no other failure for mass $\le30$ (full). (e) computation only: mass 40 etc.
- **Conjectures 9.1 (unimodality) and 9.2 (LC classification)**, with the replayed / not replayed range table.
- **Section 10 (proved / computation).** One-colour $q$-series form of the kernel; why repeated colours do not compose (no non-existence claim); seven false substitute statements (replayed).

## 2. Changes from the source reports

1. Interval support is part of the preserved class (ANS-212 counterexample); $K(0,\cdot)=0$ is an explicit hypothesis of Lemma 3.1 (ANS-220).
2. The index-0 statement is split into a proved direction and a computed converse (ANS-218 had labelled the whole PROVED).
3. The real-rootedness witness is the kernel output $W_\bullet(3,1)$, not a core row.
4. ANS-222's "no linear kernel for a doubled colour" is withdrawn; Section 10.2 states only that the construction does not carry over and explicitly makes no non-existence claim (ANS-224 GAP).
5. $M_1$ has 67 nonzero coefficients (not 68). Corollary 6.5 includes the $k=n-1$, $n-3$ exceptions.
6. Added Theorem 8.1(b) (upper half of one-colour rows, from $p(n,k)=p(n-k)$ and DeSalvo–Pak); it is new in this manuscript and unrefereed.
7. Corollary 5.2 is derived with $\beta=c(\lambda)$ directly; composition is kept for kernel statements.
8. Simplified the first inequality in the proof of Theorem 7.1 ($d/k\ge\ln((k+1)!)\ge\ln2+\ln k!$).
9. Literature: Lieb (1968), Harper (1967), DeSalvo–Pak (2015) / Nicolas, Wang–Yeh (abstract only), Ahmia–Belbachir (both authors), Sprittulla (2020, abstract only, probably contains Proposition 2.2), Hensley (1987), Griffiths (2010), Szekeres via secondary sources, Padhi arXiv:2610.14084 marked unrefereed and unaudited. No MathOverflow/Stack Exchange page fetched.
10. Type counts of the bottom engine are not compared (our engine's bookkeeping differs: 308/2,286/13,148/64,676 vs 281/2,059/12,021/59,849); thresholds, exactly decided shapes and exceptions agree.

Full list: `claude/REQ-226/rank-numbers/inconsistencies.md` (20 items).

## 3. Verification

The verifier is a single standard-library file written from scratch (no source program imported or executed). All decisions are exact (integers, `Fraction`).

Runs on 2026-12-15 JST, Python 3.9.6 (wall-clock; other jobs on the machine):

| Check | fast | full |
|---|---|---|
| rows | PASS 4.0 s: 4,507 shapes (mass ≤22), 83 failing shapes / 126 positions; brute force (66 shapes), Euler product (124), kernel identity, penultimate and $W_2,W_3$ formulas, Theorems 6.3/6.4 on rows | PASS 91.8 s: 28,628 shapes (mass ≤30), **171 failing shapes / 262 positions** (27 one-colour, 144 two-colour), matching ANS-201 |
| onecolour | PASS 0.6 s: 25,679 failed positions ($n\le2000$) = ANS-191 table; $p(r)$ non-LC exactly for odd $r\le25$ ($r\le999$) | same |
| twocolour | PASS 0.4 s: $a,b\le50$, failing exactly $b\ge4$ at $k=a+b-1$ | PASS 14.9 s: $a,b\le100$ (4,753 of 5,050) |
| top | PASS 3.5 s: 67 / 2,999 / 125,963 nonzero; negatives only $M_1(u_4)$, $M_3(u_8)$; SHA-256 equal to source tables computed by another method | same |
| bottom | PASS 19.0 s: thresholds 6,10,14,18; exact shapes 82, 624, 3,653, 18,246; exceptions as stated; $d_0=12,25,45,70,100$ | same |
| sharpness | PASS 0.8 s: Prop. 3.2(a)–(d) incl. 138-core computation, Thm 4.1 on 4,320 entries, Prop. 4.2, seven false substitutes | same |
| wy_small | PASS 9.7 s: 271 + 154 + 40 kernels | same |
| wy_mass | PASS 249 s: 771 cores (mass 17–22) | PASS 258 s |
| wy_onecolour | PASS 66 s: $(a)$, $41\le a\le80$ | PASS 799 s: $41\le a\le120$ |
| audit | PASS | PASS |
| **total** | **OVERALL PASS, 10/10, 353 s, peak 129 MB** | **OVERALL PASS, 10/10, 1,198 s, peak 129 MB** |

Prefix counts agree with the source records for all 1,294 certified kernels. A deliberately corrupted kernel was rejected by both stages of the certifier during development.

What is **not** recomputed: the mass-40 and mass-31/32 scans, two-colour scans beyond 100 (including the floating-point scan to 200), the family scans of Section 9, the asymptotic results and Sperner/characteristic-polynomial computations of ANS-191, the Proposition 3.2(b) converse beyond mass 10, and the referee's one-colour lists for $k=7,8$. Literature statements are not verified by any program.

Audit: no local absolute paths or personal names in the package (FORBIDDEN-pattern scan in `audit`, plus a final grep); package size 232 KB (limit 15 MB).

## 4. Line counts

| File | Lines |
|---|---:|
| paper.md | 584 |
| README.md | 60 |
| inconsistencies.md | 29 |
| verify/verify.py | 1,296 |
| verify/run_all.py | 62 |
| verification_summary.txt / _full.txt | 25 / 24 |
| certificates (3 JSON files) + manifest | 74 KB in all |

## 5. Where the referee should look hardest

1. **Lemma 3.1**: the monotonicity of $z_r=x_rx_{m-r}$ on $r\le m/2$ from interval support plus LC, and the summation by parts; the role of $K(0,\cdot)=0$ at $k=1$.
2. **Section 5.1 reduction**: that for $k\ge b+2$ every (WY) sum is exactly one of the finitely many polynomial prefixes $P_{\sigma,I}$, and that $2\le k\le b+4$ covers all boundary cases. In the verifier, `wy_certificate`: the slot-width bound $2(b+4)(b+1)K_{\max}^2$ for the Kronecker packing, and the slice-wise comparison of positive and negative parts.
3. **Theorem 6.3**: that the binomial-basis expansion (6.2) is a polynomial identity valid for every number of colours (support $\lvert c\rvert\le4m$, $T=2m+2$ classes).
4. **Theorem 6.4 engine** (`BottomEngine`): soundness of replacing factors of lower-bound coordinates by their value at $M$, and the monotonicity in $d$ of the uniform bound (the source had a key collision here; our implementation is independent but should be read).
5. **Theorem 8.1(b)**: unrefereed; check the index range $n\ge2r+2$ and the use of [DP15].
6. **Novelty**: Sprittulla (2020) and Wang–Yeh (2007) were read only at abstract level.
