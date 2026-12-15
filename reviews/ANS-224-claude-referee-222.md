# ANS-224: adversarial referee report on ANS-222 (rank numbers, round 2)

**Provenance.** This report was written by an AI system of the same model family as the author of ANS-222. **No human has checked this report or its computations.** All computations below use referee code written from scratch in the REQ-224 working folder. The author's programs were read, but never imported or executed. The author's output data files (`D_m*.json`, `cert_*.jsonl`) were read only to compare them with independently computed results.

## Summary table

| ANS-222 item (lines) | Verdict | Note |
|---|---|---|
| Lemma 1, top positions via blocks of size \(\ge2\) (L21–25) | **CORRECT** | |
| Binomial-basis expansion and product rule (L27–35) | **CORRECT** | Complete: \(M_m(c)=0\) for \(\lvert c\rvert>4m\), and the expansion is a polynomial identity in arbitrary \(e_v\ge0\). |
| Coefficient table (L39–45) | **CORRECT**, one count off by one | \(m=1\) has **67** nonzero coefficients, not 68 (the author's file stores one zero entry). \(m=2,3\): all 2,999 and 125,963 coefficients agree exactly with an independent computation by a different route. |
| Theorem A.1, \(W_{n-2}^2\ge W_{n-1}W_{n-3}\) for all shapes (L48) | **CORRECT** (computer-assisted) | |
| Theorem A.2 and its proof (L49–51) | **CORRECT** (computer-assisted) | Pair coefficients \(2,2,29,66,65,57,39\) and \(M_3(2u_8)=31\) reproduced. |
| §1 limit and conjecture (L57) | Properly labelled CONJECTURE | |
| Normalisation identity, \(\rho_k\), tail majorant (L61–80) | **CORRECT** | Each step re-derived. |
| Theorem B engine and conclusion (L82–91) | **CORRECT** (computer-assisted). The author's code has a defect that does **not** affect the result | `uniform_d0` in `bottomk.py` overwrites the suprema used for \(\mathrm{up}(k-1)\) with those normalised by \(m_k\). A dictionary key collision makes this bound too small, which would be unsound in general. A corrected bound gives the same thresholds \(6,10,14,18\), and a re-implementation reproduces the type counts, the directly checked shapes and the exception lists exactly. |
| `bottom3.py` variant (L93) | Not audited | Redundant given the above. |
| "first five and last three interior inequalities settled" (L95) | **CORRECT BUT INCOMPLETELY WRITTEN** | The exceptions at \(k=n-1\) (\(d=1\) with \(n\ge4\); \((a,b)\) with \(a,b\ge4\)) and at \(k=n-3\) (\(d=1\), \(n\ge8\)) are not part of "the stated exceptions" of Theorem B. |
| Theorem C, proof line by line (L99–121) | **CORRECT** | Constants, the direction of each inequality and \(d_0=12,25,45,70,100\) checked. \(d\) counts coordinates: equal multiplicities count separately, and colours with \(a_i=1\) count. |
| Theorem D, composition (L125) | **CORRECT** | Matrix identity checked on 940 entries; \((2,2)\) counterexample reproduced exactly. |
| Theorem E (L131–133) | **CORRECT** (computer-assisted; spot re-certified) | Coverage of the author's files checked: 925 cores and \(41\le a\le120\), all `ok`. Re-certified 14 cores independently, with identical prefix counts. |
| §6 one-colour \(q\)-series identity, stabilisation, quasi-polynomiality (L137) | **CORRECT** | |
| §6 "coarser criteria" (L138) | **CORRECT BUT INCOMPLETELY WRITTEN** | LC of all columns is necessary for kernel preservation itself (columns are the images of point masses \(e_r\)), not only for (WY). The sentence "no criterion weaker than … can work" should say this. |
| "There is no linear kernel for adding a doubled colour" (L13, L139) | **GAP** (an unproved negative statement stated as fact, under the label COMPUTATION) | Downgrade to a heuristic remark, or prove it. |
| §7 family computations (L141–154) | Not re-run in the stated ranges | A small spot check (51 shapes) agrees. |

No WRONG mathematical claim was found. The items needing action are: one unsupported negative assertion (GAP), one miscount, one incompletely stated exception list, and a latent code defect.

---

## 1. Theorem A: how a finite computation covers every shape

**Lemma 1.** A partition with \(n-m\) blocks has total excess \(\sum(|B|-1)=m\). Hence it has at most \(m\) non-singleton blocks, whose union \(\gamma\) satisfies \(|\gamma|\le2m\). The singletons are then forced. Correct. The edge cases are consistent: if \(n<m\), every \(g_m(\gamma)\) with \(\gamma\le\lambda\) vanishes, matching \(W_{n-m}=0\).

**Completeness of the basis expansion.** Since \(\gamma_i\le|\gamma|\le2j\), \(W_{n-j}\) depends only on the capacities \(\min(\lambda_i,T)\) for any \(T\ge2j\). Grouping by the set of colours carrying non-singleton blocks gives \(W_{n-j}=\sum_cN_j(c)\prod_v\binom{e_v}{c_v}\), with \(N_j(c)=0\) for \(|c|>2j\). The product rule \(\binom ea\binom eb=\sum_c\binom ca\binom a{a+b-c}\binom ec\) is the standard union count (choose \(C=A\cup B\), then \(A\subseteq C\), then \(B\supseteq C\setminus A\)). Hence \(\Delta_m\) has \(M_m(c)=0\) for \(|c|>4m\), and the identity holds for **all** \(e\in\mathbb Z_{\ge0}^T\), i.e. for every shape and every number of colours. With \(T=2m+2\) it covers \(W_{n-m-1}\). Because the binomial basis takes nonnegative values, "all \(M_m(c)\ge0\)" proves \(\Delta_m\ge0\). Nothing in the variable range is left out.

**Independent recomputation (different route).** `topA.py`:
1. computes \(N_j(c)\) by direct enumeration of \(\gamma\) and its own count of partitions into blocks of size \(\ge2\);
2. pushes these to values \(W_{n-j}(e)\) on the whole simplex \(|e|\le4m\) by an axis-wise binomial transform;
3. forms \(\Delta_m(e)\) pointwise;
4. recovers \(M_m(c)\) by the inverse transform (Möbius inversion).

This route uses no product rule. The values \(W_{n-j}(e)\) were checked against directly computed rows (1,008 checks for \(m=3\), 738 for \(m=2\), 0 mismatches). Results:

| \(m\) | simplex points | nonzero \(M_m\) | negative | comparison with author's `D_m*.json` |
|---:|---:|---:|---|---|
| 1 | 70 | **67** | \(M_1(u_4)=-1\) | identical (author's file has 68 entries, one of them 0) |
| 2 | 3,003 | 2,999 | none | identical, all entries |
| 3 | 125,970 | 125,963 | \(M_3(u_8)=-1\) | identical, all entries |

The pair coefficients with the top class are \(m=3\): \(2,2,29,66,65,57,39,31\) and \(m=1\): \(M_1(2u_4)=1\), as stated.

**Proof of A.2.** Write \(e_8\) for the number of colours with \(\lambda_i\ge8\). The only negative term is \(-e_8\). If some colour has class \(v\ne8\), the pair term gives at least \(2e_8e_v\ge2e_8\). If all \(d\ge2\) colours are in class 8, then \(31\binom{e_8}2\ge e_8\) because \(e_8\ge2\). For \(d=1\), \(\Delta_3=M_3(u_v)\), and \(M_3(0)=0\). Correct. This agrees with the one-colour formula: for \(n\ge8\), \(p(3)^2=9<10=p(2)p(4)\).

**Exhaustive direct check.** For all 1,211 shapes of mass \(\le17\) (`t_rows.py`): no failure of A.1. A.2 fails exactly for \((8),(9),\dots,(17)\).

## 2. Theorem B

**Analytic ingredients.** These were re-derived:
- the bounds on \(W_q/M_q\), from \(W_q=H_q-H_{q-1}\) and \(H_{q-1}\ge0\);
- \(m_{k-1}m_{k+1}/m_k^2=\frac{(a+k)(k-1)}{(a+k-1)k}\), which decreases in \(a\);
- the majorant \(b_\mu\le\binom{a+c-1}{c-1}/\binom{a+q-1}{q-1}=\prod_{j=c}^{q-1}\frac j{a+j}\le c/q\).

**Coverage by types.** In each split, "\(\ge M\)" becomes "\(=M\)" or "\(\ge M+1\)", which is exhaustive. Using the majorant at \(M\) and \(\rho_k(M)\) for "\(\ge M\)" coordinates is valid because both are decreasing. All-exact types that fail the bound are decided exactly. The uniform bound for \(d\ge d_0\) is monotone in \(d\), because every supremum is \(<1\).

**Defect in the author's code (`bottomk.py`, `uniform_d0`).** The dictionary `S` is first filled with \(\sup_a f_\mu/m_q\) for \(\mu\vdash q\), \(\mu\ne1^q\) (used in \(\mathrm{up}(q)\)). It is then updated with \(\sup_af_\mu/m_{q+1}\) under the **same key** \((\mu,q)\), for the lower bound. So \(\mathrm{up}(k-1)\) is evaluated with \(f_\mu/m_k<f_\mu/m_{k-1}\), which is too small. As written, the uniform step is therefore not a valid bound. Recomputed with the normalisations kept apart (`uniform.py`), the thresholds are still exactly \(6,10,14,18\) for \(k=3,4,5,6\), so the conclusion is unaffected. The fix should be made in the code and noted in the report.

**Independent re-run (`engine.py`).** This is the referee's own implementation of the types engine with the corrected uniform bound. It uses a **different** exact formula for \(W_k\): the cycle-index expansion with non-empty blocks, \(\sum_{\mu\vdash k}z_\mu^{-1}[x^\lambda]\prod_r(P_r-1)^{m_r}\), rather than \(H_q-H_{q-1}\). It was validated against direct rows (1,104 values).

| \(k\) | \(d_0\) | types | directly checked shapes | failing |
|---:|---:|---:|---:|---|
| 3 | 6 | 281 | 82 | \((4)\) |
| 4 | 10 | 2,059 | 624 | \((5)\) |
| 5 | 14 | 12,021 | 3,653 | \((6),(8)\) |
| 6 | 18 | 59,849 | 18,246 | \((7),(9),(11),(13)\) |

These are identical to the author's table.

**Completeness of the exception list.**
- Direct check of all 1,211 shapes of mass \(\le17\): the failures at \(k=3,4,5,6\) are exactly the listed ones.
- One colour, \(a\le6000\): \(k=3\): \(\{4\}\); \(k=4\): \(\{5\}\); \(k=5\): \(\{6,8\}\); \(k=6\): \(\{7,9,11,13\}\).
- For context (not claimed in the report): \(k=7\): \(\{8,10,12\}\); \(k=8\): \(\{9,11,13,15\}\).

**L95.** The list of positions "settled" includes \(k=n-1\) (formula (1) of ANS-191) and \(k=n-3\). Their exceptions are not contained in Theorem B's list and should be written out: at \(k=n-1\), one colour with \(n\ge4\) and \((a,b)\) with \(a,b\ge4\); at \(k=n-3\), one colour with \(n\ge8\).

## 3. Theorem C, line by line

- The bounds use \(b_\mu\le c/q\le(q-1)/q\) for every \(\mu\) that occurs (\(\mu\vdash q\), \(\mu\ne1^q\), normalised by \(m_q\); or \(\mu\vdash q-1\), normalised by \(m_q\)). Together with \(\sum z_\mu^{-1}\le1\), this gives the displayed bounds. For \(q=1\), \(W_1/M_1=1\) and \((0/1)^d=0\), so \(k=2\) is fine.
- \(\rho_k(1)=1-1/k^2\) and \(P\le e^{-d/k^2}\): correct.
- The four hypotheses:
  - \(e^{-d/k}\le1/(2k!)\) needs \(d\ge k\ln(2k!)\). This is implied by \(d\ge(k+1)\ln((k+1)!)\), because \(\ln k!+(k+1)\ln(k+1)\ge k\ln2\).
  - The \((k-2)/(k-1)\) step needs only \(d\ge(k-1)\ln((k-1)!)\).
  - The \(k/(k+1)\) step needs exactly \(d\ge(k+1)\ln((k+1)!)\).
  - \(P\le1/16\) needs exactly \(d\ge k^2\ln16\).
- The lower bound \(W_k/M_k\ge1/(2k!)>0\) justifies squaring. The upper bounds \(2/(k-1)!\) and \(2/(k+1)!\), together with \(W\ge0\), \(P\ge0\) and \((k-1)!(k+1)!=k!^2\frac{k+1}k\), give the final inequality. Directions are all correct.
- \(\lceil\cdot\rceil\) values \(12,25,45,70,100\) (and \(136,178,225\) for \(k=7,8,9\)) were checked numerically, as were the four steps at \(d=d_0(k)\) for \(k\le29\).
- "Colours": the products run over coordinates \(i\). Repeated multiplicities count separately, and \(a_i=1\) is allowed, since \(b_\mu(1)\le(q-1)/q\) also holds there.
- **Thresholds near \(d_0\)** (`t_C.py`): random shapes at \(d\in\{2,3,d_0-1,d_0,d_0+1\}\), \(k=2..8\), showed no failure. The only known failures at fixed \(k\) have \(d\le2\) (one colour, and \((a,b)\) at \(k=a+b-1\)), far below \(d_0\). So the threshold is valid but very far from sharp. The report says so implicitly ("the engine gives much smaller thresholds").

## 4. Theorem D

- \(S(j+1,s)=sS(j,s)+S(j,s-1)=\sum_rK_{(1)}(s,r)S(j,r)\) is correct, and \(K_{(1)}\) as given equals \(K_\beta\) for \(\beta=(1)\).
- Unitriangularity of \((S(j,r))\) yields the matrix identity column by column, by induction on \(j\).
- Inputs supported on \([1,s]\) are mapped by \(K_{(1)}\) to support \([1,s+1]\). So composition stays inside the class that the WY criterion handles.
- The empty core gives the identity kernel, so \((1^s)\) is also covered.
- Checked numerically: \(K_{(\beta',1)}=K_{\beta'}K_{(1)}\) on 940 entries for 11 cores \(\beta'\), with 0 mismatches.
- \((2,2)\) reproduced: \(K_{(2,2)}(\cdot,1)=(1,8,11,5,1)\) and \((K_{(2)}K_{(2)})(\cdot,1)=(1,8,13,6,1)\).

## 5. Theorem E

- **Coverage.** The author's files contain 1,008 records, all `ok`: per mass 24, 34, 41, 55, 66, 88, 105, 137, 165, 210 cores (\(=p(n)-p(n-1)\), \(n=13..22\)), minimum part 2, and every \(a\in[41,120]\).
- **Re-certification** with the referee's ANS-220 certifier (integer polynomials in \(h\), exact small-\(k\) check, consistency of the polynomials with the integers at \(k=b+2..b+4\)):
  - cores \((13),(7,6),(5,4,4),(3,3,3,2,2),(2^7),(8,8),(6,5,5),(4^4),(2^8)\);
  - one-colour cores \((41),(45),(50),(55),(60)\).
  - Result: no negative coefficient, no failure, and prefix counts identical to the author's (e.g. \((2^8)\): 183, \((60)\): 1,980).
- The reduction "every core of mass \(\le22\)" = ANS-218 (mass \(\le12\)) + Theorem E (parts \(\ge2\)) + Theorem D (singletons) is valid.

## 6. Labels and overstatements

1. **L13, L139 (GAP).** "There is no linear kernel for adding a doubled colour" is an unproved negative statement, and the label COMPUTATION does not support it. The argument offered (blocks of the \(2^l\)-part can coincide) explains why the ANS-218 construction does not carry over. It does not exclude every linear representation, e.g. one indexed by a richer structure than \(r\). Rephrase as "the method of ANS-218 does not extend directly".
2. **L41.** The table should say 67, not 68.
3. **L95.** Add the exceptions at \(k=n-1\) and \(k=n-3\).
4. **L82.** Fix the dictionary collision in `uniform_d0`. Note that the corrected thresholds are unchanged.
5. **L138.** State that "LC of all columns" is necessary for kernel preservation itself.
6. The table labels in L7–L13 are otherwise appropriate: Theorems A, B and E are COMPUTER-ASSISTED, and C and D are PROVED without a computer.

## 7. Reproduction (referee scripts, REQ-224)

| Script | Purpose |
|---|---|
| `ref.py`, `t3_cert.py` | own DP, kernel, certifier (copied from the referee's ANS-220 work) |
| `t_rows.py N` | all shapes of mass \(\le N\): A and B directly |
| `t_onecolour.py A` | one-colour bottom positions |
| `topA.py m`, `t_cmpA.py` | \(M_m(c)\) by Möbius inversion; full comparison and value validation |
| `uniform.py`, `engine.py k` | corrected uniform bound; independent types engine with a different exact formula |
| `t_C.py`, `t_D.py`, `t_E.py`, `t_fam.py` | Theorem C, D, E checks and the §7 spot check |
