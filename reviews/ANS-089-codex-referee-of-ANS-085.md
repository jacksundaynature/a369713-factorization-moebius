VERDICT: no error found

All items labeled **PROVED**, including the conditional implications, are correct in the intended transverse-column setting: \(p\nmid m\), and \(p\ne q\) in the two-prime formulas. The uniformity statements concern the exponential rate or a fixed core-length bound; they do not assert an \(m\)-independent prefactor for whole columns.

Line references below refer to `ANS-085.md`. I extracted the statements and displayed formulas first, recorded independent deductions, and ran a program constructed from the defining refinement order before reading the proofs. I did not read `the private project state file` or `the author working directory`.

**Verdict table**

| Location | Claim or step | Verdict | Reason |
|---|---|---|---|
| Lines 1, 3; 300–397 | Fixed-core estimates \(D_L6^s\) and \(D_L^*(5.22)^s\), uniform in exponents and prime support | **CORRECT** | The survivor count depends only on core length. Applying the weighted walk sum before counting endpoints removes the polynomial factor. The explicit constants are valid. |
| Lines 399–412 | Uniform fixed-length rate \(C_*=\inf_{x>1}(1+(x-1)^{-1}+x^2)\) | **CORRECT** | For every \(R>C_*\), choose \(x\) with \(C_x<R\). The resulting constant is uniform over all cores of length at most \(L\). Taking roots and then \(R\downarrow C_*\) proves the displayed limsup. |
| Line 4; 414–423 | Bottom values have rate at most \(C_*\), independently of fixed \(m\) | **CORRECT** | The bottom has core length \(\Omega(m)\). The rate bound is independent of \(m\); the prefactor is not. |
| Lines 56–68 | Pointed-factorization formula (2.1), including a marked factor containing a higher prime power | **CORRECT** | The split/absorb operation is a well-defined sign-reversing involution on ordered unmarked coarsenings. It does not require the marked coordinate to equal one. |
| Line 5; 70–121 | \(a(p^a q)=2^a\), its generating function, and the simple-prime quadratic bound | **CORRECT** | Summation counts compositions. The restriction \(N>1\) in \(a(qN)=2H(N)\), and the exceptional \(a=0\) case, are explicitly handled. |
| Line 6; 124–166 | Rational generating function and rate exactly \(2\) when fixed \(m\) has a simple prime factor | **CORRECT** | Expanding the ordered-factorization generating function gives (2.6). Its highest-order pole at \(1/2\) has positive coefficient. The correction in (2.7) handles \(m=q,a=0\). |
| Line 7; 170–283 | Homogeneous two-marked-factor formulas, Fibonacci bottom values, and rational generating functions | **CORRECT** | The survivor classification gives (3.5), including both collision indicators. The displayed rational functions satisfy the resulting equations and initial conditions. |
| Lines 287–295 | One-marked-factor sector has mass \(2^a\); consequently \(a(p^a m)\ge2^a\) | **CORRECT** | Retaining all transverse factors in one marked factor reduces this sector to the pointed calculation. |
| Lines 429–501 | Exact core recurrence and generating-function system (5.1)–(5.4) | **CORRECT** | Subtracting the auxiliary upper-column identity gives the survivor recurrence. The initial-term corrections are correct, and the column decomposition is coefficientwise finite. |
| Line 8; 512–594 | Equivalence of exponential bounds for the column, the no-singleton maximum, and the residual maximum | **CORRECT** | First-coordinate doubling preserves upper intervals and removes singleton \(p\)'s. The number of factorizations is subexponential for fixed transverse exponents. The residual equivalence follows from assembly and \(B_{e,u}\le A(e)\). |
| Lines 596–629 | Conditional consequences of (T2), including (6.8)–(6.9) | **CORRECT** | The remaining terminal sector is controlled by the pointed formula. The restriction \(a\ge1\) before (6.9) is necessary and is present. The homogeneous case admits a uniform exponential bound. |
| Line 9; 633–703 | Mixed-radix embedding and consequences of the scalar exponential or terminal hypotheses | **CORRECT** | The encoding identifies the vector poset with a full scalar upper interval. All grouped vectors remain inside the injectivity box, so grouping is reflected as well as preserved. |
| Line 10; 705–712 | Impossibility of one bound \(a(p^a m)\le C^a\) for all \(m,a\ge1\), without a prefactor | **CORRECT** | At \(a=1\), squarefree cores with \(r\) distinct primes give a bottom summand of magnitude \(r!\). |
| Lines 716–779 | Two-color implications from (CT2), (VT2), and (RM2) | **CORRECT** | The shuffle bound, first-coordinate dilation, and assembly respectively give the stated bases \(2C\), \(4D^2\), and \(56D\). These are implications, not proofs of their hypotheses. |
| Lines 791–801 | Coatom obstruction to a linear-size scalar upper-interval realization | **CORRECT** | Comparing \(\lceil\tau(n)/2\rceil-1\) with \(\lfloor M/2\rfloor\) gives exactly the stated lower bounds on \(M\). |
| Line 11; 805–853 | (SP) and (CT) imply \(a(n)\le n^{2+\log_2 C}\), and fixed-column rate at most \(C\) | **CORRECT** | The multinomial estimate gives \(\operatorname{Sh}(e)\le n^2\). For fixed transverse exponents, the shuffle factor is polynomial in \(a\). |
| Line 11; 855–887 | Weighted vector-terminal implication and failure of an unweighted dimension-independent estimate | **CORRECT** | Doubling all coordinates preserves both the upper interval and \(\operatorname{ord}(x)\). The disjoint-support example has Möbius magnitude \((r-1)!\), excluding any fixed unweighted base. |
| Lines 997–1021 | Sign counterexample and rejection of the signed replacement for the absolute sum | **CORRECT** | Independent computation reproduced the unique violation at \(a=14\), its value \(-208\), and the stated upper-interval histogram. |

No mathematical **GAP** or **WRONG** item was found among these claims.

**Details of the principal checks**

1. **The fixed-core estimate is genuinely uniform in the stated parameters.**

   Write
   \[
   c_\nu(s)=\mu\bigl(\nu\sqcup u^{[s]},\mathrm{top}\bigr),
   \]
   with \(\nu\) nonempty and containing no \(u\). For \(s\ge2\), merge two singleton units to form the auxiliary factorization.

   A surviving coarsening cannot have a bin made entirely from at least two units, or a bin receiving at least two additional units alongside original core items: either would accommodate the auxiliary \(2u\). Consequently every survivor comes from grouping the original core items and adding zero or one unit to each group.

   For core length at most \(L\), this gives at most
   \[
   N_L=2^L\operatorname{Bell}(L)
   \]
   distinct merged survivors. Each has fewer core parts. This count is independent of vector dimension, coordinate sizes, and prime support.

   A terminal endpoint has at most \(L+1\) factors. Lifting chains to labeled set partitions bounds its Möbius magnitude by
   \[
   T_L=(L+1)!L!.
   \]
   Chain lifting is used only to bound the number of chains; it does not assume that Möbius values survive quotienting.

   I also checked the imported directional assembly and weighted-walk argument in `ANS-077.md`, lines 183–332. Ordering transverse fibers contiguously preserves the cancellation argument without introducing a dimension factor. The proof applies to nonempty pure scalar cores as well.

   At an endpoint reached after consuming \(h\) units, induction bounds the merge correction or terminal value by
   \[
   E_LR^{s-h},
   \qquad
   E_L=\max\{T_L,N_LD_{L-1}\}.
   \]
   Therefore
   \[
   |c_\nu(s)|
   \le E_LR^s
      \sum_y|W(\nu,y)|R^{-h}
   \le E_LR^sQ_{x,R}^{d(\nu)}
   \le E_LR^sQ_{x,R}^{L}.
   \]
   This verifies the crucial removal of the endpoint-count factor.

   The constants were checked exactly:
   \[
   Q_{3/2,6}=14,
   \]
   and, for the parameters actually used in ANS-085,
   \[
   C_{39/25}=\frac{45669}{8750}<\frac{261}{50},
   \qquad
   Q_{39/25,261/50}=\frac{28301}{2}<14151.
   \]

   **Proved:** \(C_*\) is attained at the unique \(x>1\) satisfying
   \[
   2x(x-1)^2=1.
   \]
   **Numerical:** independent high-precision evaluation gave
   \[
   x\approx1.5651977173836393964,\qquad
   C_*\approx5.2191362487415865193.
   \]

2. **“Independently of \(m\)” does not mean a common prefactor.**

   The bottom-value conclusion is
   \[
   \forall\,m>1\text{ fixed},\qquad
   \limsup_{a\to\infty}
   |\mu_{\mathrm{bottom}}(p^a m)|^{1/a}\le C_*.
   \]
   Its proof uses a constant depending on \(\Omega(m)\). It does not interchange the limit with a supremum over unrestricted \(m\).

   Likewise, rate exactly \(2\) for simple-prime cores does not assert
   \(a(p^a m)\le K_m2^a\). For example, (2.8) gives
   \[
   a(p^a qr)=(a+2)2^a,
   \]
   whose ratio to \(2^a\) is unbounded. It does give an exponential bound with an \(m\)-dependent prefactor for every base greater than \(2\).

   Lines 705–712 correctly distinguish these statements from the impossible bound with one constant \(C\), no prefactor, and all \(m,a\ge1\).

3. **There is no conflict between \(2^a\) and \(2H(p^a)\).**

   With \(H(1)=1\),
   \[
   H(p^a)=2^{a-1}\quad(a\ge1).
   \]
   Thus
   \[
   2H(p^a)=2^a\quad(a\ge1).
   \]
   At \(a=0\), \(a(q)=1\), whereas \(2H(1)=2\). ANS-085 explicitly excludes this use of \(2H\) at lines 99–103 and includes the correct generating-function correction at line 155.

   The restriction \(N>1\) also appears in Corollary 7 of the cited [Mirzavaziri–Yaqubi paper](https://arxiv.org/html/2611.18194v1).

4. **The no-singleton maximum really suffices without a separate merge hypothesis.**

   For every \(x\in V(a,\beta)\), doubling its first coordinates gives
   \[
   [x,\mathrm{top}]\cong[D_px,\mathrm{top}],
   \]
   and \(D_px\) has no singleton first-coordinate unit. Hence
   \[
   |\mu(x,\mathrm{top})|\le T_\beta(2a).
   \]
   Summing gives
   \[
   A(a,\beta)
   \le N_\beta(a+1)^B p(a)\,T_\beta(2a).
   \]
   The prefactor has logarithm \(o(a)\) for fixed \(\beta\), so an exponential terminal bound implies an exponential column bound. The converse follows from \(T_\beta(a)\le A(a,\beta)\).

   This argument independently establishes the main equivalence; the residual formulation is an additional equivalent description.

   The homogeneous case of (T2) also has a direct uniform bound. From (3.5), induction gives
   \[
   |f(u,v;s,h)|\le3^h:
   \]
   the initial magnitudes are at most \(1,2\), and the recurrence has at most two terms at \(h-1\) and one at \(h-2\). Since \(u+v+sh\ge h\), the homogeneous sector satisfies (T2) with \(D=3\).

5. **The conditional scalar and global transfers use their hypotheses correctly.**

   Mixed-radix encoding is valid because every grouped vector remains componentwise bounded by the original exponent vector. Consequently,
   \[
   A(e)\le S\!\left(\prod_i(e_i+1)-1\right).
   \]
   For \(p\nmid m\), this yields exactly (7.2), and the exponent comparison in (7.3) follows.

   Under (CT),
   \[
   \operatorname{Sh}(e)n^{-2}
   \le\left(\sum_i p_i^{-2}\right)^K\le1.
   \]
   Combining this with \(C^K\le n^{\log_2C}\) proves (9.1).

   Under (WVT), doubling every coordinate removes all coordinate-unit vectors while preserving the upper interval and ordering count. Summation therefore gives
   \[
   A(e)\le D^{2K}H(n)\le n^{2+2\log_2D}.
   \]
   None of these arguments establishes (SP), (CT), or (WVT), and ANS-085 does not claim otherwise.

**Numerical checks performed**

All computations used exact integers or rational numbers, except the explicitly identified decimal evaluation of \(C_*\).

The main program independently enumerated vector partitions, generated binary merges, formed their transitive upper sets, and evaluated
\[
\mu(x,\mathrm{top})=-\sum_{y>x}\mu(y,\mathrm{top}).
\]
A separate recursive bin-assignment predicate tested refinement without using merge reachability.

The main and extended full-column sweeps covered the union of:

| Exponent vectors | Range |
|---|---|
| \((a,1)\) | \(0\le a\le10\) |
| \((a,2)\) | \(0\le a\le20\) |
| \((a,3)\) | \(0\le a\le12\) |
| \((a,4)\) | \(0\le a\le5\) |
| \((a,a)\) | \(1\le a\le9\) |
| \((a,1,1)\), \((a,1,2)\) | \(0\le a\le6\) |
| \((a,2,2)\) | \(0\le a\le5\) |
| \((1,\ldots,1)\), with \(r\) coordinates | \(1\le r\le7\) |
| Scalar \((k)\) | \(1\le k\le15\) |

After removing duplicate exponent vectors, this is **95 complete posets containing 80,654 Möbius values**.

| Check | Scope | Result |
|---|---|---|
| Simple-prime pointwise formula | 2,517 values in the initial sweep | No failures |
| Explicit \(D_L6^s\) inequality | 7,656 values with nonempty directional core | No failures |
| Homogeneous two-marked formulas | All 2,285 eligible factorizations in \((a,2)\), \(0\le a\le20\) | No failures |
| First-coordinate dilation | 609 values with both ambient posets in the initial sweep | No failures |
| Mixed-radix Möbius preservation | 78 values across \((1,1),(2,1),(2,2),(3,2),(3,3),(1,1,1),(2,1,1)\) | No failures |
| Independent bin-assignment upper identities | 98,255 order tests and 897 upper-column identities; \(1\le a\le6\), \(1\le b\le\min(a,4)\), \(a+b\le9\) | No failures |
| Directional survivor classification and recurrence | 213 nonterminal states and 532 allowed edges | No failures |
| Discounted weighted-walk inequality | 715 nonempty-core starting states | No failures |
| Published \(q^2\)-strip and diagonal tables | All 30 rows at lines 907–927 and 933–941, including sizes, absolute sums, and bottom values | Exact agreement |

The directional checks used scalar totals \(2\le k\le9\); two-coordinate totals \(1\le a\le6\), \(1\le b\le3\), \(a+b\le8\); and \((a,1,1)\) for \(1\le a\le4\), \((a,2,1)\) for \(1\le a\le3\). These finite checks supplement the proof; they do not establish uniformity.

The complete \((a,3)\) totals for \(3\le a\le12\) also reproduced the sequence at line 945.

For the sign counterexample,
\[
x=\{q,q\}\sqcup p^{[8]}\sqcup(p^2)^{[3]},
\]
independent bin assignment found **1,474** elements in its upper interval. The strict-upper sums by factor count were
\[
1,-22,196,-1043,3736,-9545,17956,-25180,
26051,-18849,8190,-1283.
\]
Their sum is \(208\), so
\[
\mu(x,p^{14}q^2)=-208.
\]
There were no sign violations for \(0\le a\le13\), and exactly one for \(a=14\).

Reproduction files in the assigned working folder are `referee_check.py`, `extended_check.py`, `directional_check.py`, their logs and JSON results, `independent_reasoning.txt`, and `final_audit.json`.

**Limitations and unverified matters**

- I did not prove the hypotheses (SP), (CT), (CT2), (T2) for arbitrary pure-part partitions, (VT2), (RM2), or (WVT). Their conditional implications were checked.
- I did not obtain an unconditional exponential bound for the entire \(p^a q^2\) column or arbitrary fixed powerful cores.
- I did not reproduce the additional recurrence-only bottom computations through \(a=30\), or the displayed \((19,4)\) and \((20,4)\) values at lines 955–956.
- I checked the imported assembly and walk proof in ANS-077, but did not independently audit every historical source judgment in the table at lines 1027–1034.
- I read the cited arXiv paper and the Left to Solve problem page. Direct retrieval of OEIS A369713 failed. I did not conduct a comprehensive novelty search or verify the author's historical search log; no novelty claim is made here.
- No Lean verification was performed. No outward write was made.
- `nice -n 15` reported `setpriority: Operation not permitted`; the initial process nevertheless produced results. As expressly authorized by the columns-referee request, subsequent checks ran without `nice`.

Final verification was recorded at **2026-12-06 21:01:58 JST**, using the prescribed system-clock command.