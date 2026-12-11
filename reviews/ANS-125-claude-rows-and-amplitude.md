VERDICT: errors found: none WRONG; two GAPs — (i) the claim Gamma_b <= 3^(1-1/b) is not supported by the argument given (the stated weight gives only <= 3); (ii) the exact-rate identity Gamma_b = max_c rho(T_c)^(1/c) and the fixed-row rationality proof (R3-R4 polyhedral part) are sketches. The uniform row bound |nu(a,b)| <= D_b(R) R^a (R>3), hence limsup_a |nu(a,b)|^(1/a) <= 3, is CORRECT.

Referee report on [`rows_analytic.md`](ANS-119-codex-rows-draft.md) (Codex, interrupted, unrefereed) and an attempt at the amplitude.
Written 2026-12-11; start 11:24 JST, report 11:29 JST (times from `TZ=Asia/Tokyo date`).
Folder: the referee's working folder (not published). No Lean, no git, no outward writes.

**Independence caveat.** I had already read `rows_analytic.md` in full while writing ANS-123 part 2 (it was cited there as
background), before this referee request. So the rule "derive before reading" was not met for this file. To compensate,
every check below uses my own definition-level code (`upper.py`: upper-interval Mobius values in V computed from
binary merges only), and the two load-bearing steps (R1 and the reduction to the scalar theorem) are re-derived below
in my own words.

## Part 1. Judgement table

| Item (rows_analytic.md) | Verdict | Basis |
|---|---|---|
| §1 R1: sum_{(q,h) in S(p)} x^h F_q = 1_{j=1} | CORRECT | Own derivation (below). Numerically: 40 identities (8 core states, a=0..4) with S(p) built literally from the stated rule and f from `upper.py`. |
| F_p = 1/(1+x) for one core | CORRECT | f_{(i,t)}(a) = (-1)^a for i<=3, t<=2, a<=5 from the definition. |
| §1 same-length survival criterion ("nonconsecutive bump sites within each tag class") | CORRECT via reduction | It is the scalar criterion of ANS-102 §2 (refereed CORRECT in ANS-105) after the embedding below; tags play the role of residues. Not re-derived directly. |
| §2 R2: three cores, tags not all equal: F_p = (2 - [two equal vectors])/(1+x)^3 | CORRECT (numerical, proof read but C_d table not re-derived) | 540 cases from the definition: tags (1,1,2),(1,2,2),(1,2,3),(1,1,3),(2,2,1), first coordinates 0..2, a=0..3. |
| §3 R3 operator expression F_b = sum over length chains of (-1)^t H M H ... | CORRECT | Formal consequence of R1: K_j = I + O(x) is invertible on power series and the strict part lowers j. Implemented (`majorant.py`, function f): reproduces nu(a,b) for b<=4, a<=10 (and the table of ANS-122). |
| §3 rationality of every fixed row (polyhedral decomposition, R4) | GAP (sketch) | Plausible, but the cell decomposition and the claim "every nonzero ray has positive H-slope" are asserted, not written. Not needed for any bound below. Row 3 formula F_3 agrees with ANS-122's table for a<=60; row 4 certificate not re-checked here. |
| §4 N(p,q) <= 3^h, sum_{cost h} N <= 3^h C(h+j-1,j-1), sign H=(-x)^h N | CORRECT | Via the embedding below this is ANS-098 Thms 3-4 (refereed CORRECT in ANS-101). Numerically for the vector kernel itself: 306 entries H_j(p,q)[x^h], 7 start states, j<=4, h<=7: all have sign (-1)^h, 0<=N<=3^h, and the endpoint-sum bound holds (`checkH.py`). |
| §4 R5 and |f_p(a)| <= D_j(R) R^a, uniform in vector coordinates | CORRECT | Own proof of the "elementary transfer" (below) reduces it to ANS-102 (10) (refereed CORRECT, ANS-105 §2). Numerically no violation of |nu(a,b)| <= D_b(R)R^a on all 2068 table entries for R=3.5,4,5. |
| Consequences |nu| <= 4^k(k!)^2(4k+3)^M, <= 10^{k^2}4^M, 40^{a+b} when k^2<=M | CORRECT | Same as ANS-102/ANS-105 §4 algebra with D_k; not re-derived line by line. |
| "Gamma_b = max_{c<=b} rho(T_c)^{1/c}" as an upper bound on the row rate | GAP | One sentence ("polynomial endpoint counts and finitely many strict merges preserve the maximum exponential rate"); the interaction of marked sites with the H-inverse is not written. Numerically consistent: the measured rates of rows 3-6 in ANS-122 equal the stated rho(T_c)^{1/c} brackets. |
| "The universal weight gives Gamma_b <= 3^{1-1/b} < 3" | GAP | The stated local inequality (weight factor <= 2^a (3/2)^b at a site with a incoming, b outgoing crossings) gives rho(T_c) <= 3^c, i.e. rate <= 3, not 3^{1-1/c}. No extra argument is given. Numerically rho(T_c)^{1/c} = 1.27, 1.48, 1.63, 1.75, 1.85 (c=2..6) are below 3^{1-1/c} = 1.73, 2.08, 2.28, 2.41, 2.50, so the claim is not contradicted. What is proved: limsup_a |nu(a,b)|^{1/a} <= 3 for every b (from R5 with any R>3). |
| §5 more colours | not checked | |

### Own derivations

*R1.* For a>=2 subtract the upper-set identities sum_{y>=pi} mu(y,top) = [pi=top] at pi = p+U^a and
pi' = p+(2,0)+U^{a-2}; up(pi') ⊂ up(pi). A survivor y is >= p+U^a but admits no grouping with two U's in one bin.
Any bin of y consisting of U's only is therefore a single U; every other bin contains cores (tags t>0) and at most one
U. Hence y = q + U^{a-h} with q a grouping of the cores with h bumps, and (q,h) is recovered from y (U-blocks of y are
exactly the unbumped U's, because a bin containing a core has t>0). y lies in up(pi') iff some assignment of the
original cores to the bins of q leaves residuals (r,0), r>=0, with some r>=2 (fill those residuals with U's; the
singleton-U bins have residual 1). That is the deletion rule. A deleted candidate needs >=2 units of U in one bin, so
h>=2, and the a=0,1 coefficients are the complete upper-set identities. Dedup is automatic since we sum over endpoints y.

*Embedding into the scalar theorem.* Fix a. Put M > a + (sum of first coordinates of p) and phi(i,t) = i + M t.
Every block of every y >= p+U^a has first coordinate <= a + sum_i < M, so phi is injective on all blocks that occur,
and a scalar group sum equal to phi(z_k) forces the vector group sum to equal z_k. Thus y -> phi(y) is an isomorphism
of the upper interval above p+U^a onto the scalar upper interval above phi(p)+1^a. In the semigroup of positive
integers, u=1 is indecomposable and every phi(v) >= M >= 2, so ANS-102 (10) applies: |f_p(a)| <= D_j(R)R^a, uniformly
in the scalar cores and hence in M. Since nu(a,b) = f_{(0,1)^b}(a), |nu(a,b)| <= D_b(R) R^a for all R>3.

## Part 2. The amplitude

Target: sup_a |nu(a,b)| Gamma^{-a} <= B^b for some fixed Gamma >= 3.

### 2.0 Two remarks (PROVED, elementary)
1. With symmetry nu(a,b)=nu(b,a), the amplitude statement for some Gamma is **equivalent** to the target
   (if |nu| <= A^{a+b} take Gamma=B=A; conversely |nu(a,b)| <= B^b Gamma^a <= max(B,Gamma)^{a+b}). So no gain in
   difficulty comes from separating rate and amplitude; the amplitude is the whole problem.
2. Numerically the supremum over a is attained near a=b: for b=9..16 the maximiser of |nu(a,b)|/3^a in the table is
   a=b or b+1, and A_b(3)^{1/b} = 1.01, 1.07, 1.13, 1.20, 1.30, 1.40, 1.48, 1.54 (b=9..16), i.e. A_b(3) is essentially
   |nu(b,b)|/3^b. (NUMERICAL, `amp.py`.)

### 2.1 State-level positive majorant of the row transfer (NUMERICAL)
I implemented the exact row transfer on vector core states (`majorant.py`: f reproduces nu) and the best positive
majorant that keeps every proved ingredient exact:
  B_p = |H_j| ( sum over deduplicated strict endpoints (r,t) of x^t B_r ),  |H_j| = K_j(-x)^{-1} (exact |N|, by the sign rule),
with endpoints counted as distinct states (no Stirling count S(j,l)). Results:

| b | a=0 | a=5 | a=10 | true |nu(10,b)| |
|---:|---:|---:|---:|---:|
| 2 | 1 | 20 | 105 | 15 |
| 3 | 2 | 430 | 8,176 | 60 |
| 4 | 6 | 9,673 | 698,906 | 134 |

At a=0 the majorant equals the number of chains from 1^b to (b) in the integer-partition coarsening poset (all
same-length terms carry h>=1, and no unbumped candidate can be deleted). That count is
1, 2, 6, 18, 74, 314, 1614, 8650, 52794, 337410, 2373822, 17327770, 136539154, 1115206818 for b=2..15, with
b-th roots rising steadily (2.97 at b=10, 4.01 at b=15) (`chains.py`), while the true value is nu(0,b)=0 for b>=3.

The same happens for ANS-120's core recurrence: the majorant Wm(P) = sum |c(P,Q)| Wm(Q) gives at (k,k), k=2..8:
3, 13, 210, 4482, 142088, 6071882, 335558728 versus |nu| = 1, 3, 8, 18, 4, 344, 3250; successive ratios 21, 21, 32,
43, 55 are increasing (`coremaj.py`).

**Conclusion (NUMERICAL, with a proved mechanism).** Replacing the signed strict-merge sum by absolute values — even
with exact homogeneous inverses, exact endpoints, and deduplication by state — makes the bound a sum over merge
histories (chains) of the tag poset, and those chain counts grow faster than any exponential in the computed range.
Dedup by states removes the Stirling factor S(j,l) but not the history count. So no positive linear inequality system
of this form (in either one or two variables) can give B^b; the amplitude requires **cancellation between different
merge histories of the second colour**. This is the exact failing line:

  |F_j| <= |H_j| sum_{l<j} |M_{jl}| |F_l|    (rows_analytic (R5) / ANS-102 (9)-(10)).

The factor (j!)^2 in D_j has two sources: S(j,l) (removable by state counting) and the chain sum over l (not removable
without signs). The exp(O(b^2)) factor (1-3/R)^{-j} per level is a third, also from summing levels in absolute value.

### 2.2 Where the cancellation is exactly known
At a=0 the tag-only system is the integer-partition poset, whose relevant Mobius values vanish (nu(0,b)=0 for b>=3,
by ANS-120 Thm 2). In the core recurrence the same vanishing is the support theorem: pure blocks of size >=3 and
repeated size-2 blocks are already eliminated *with signs*. The remaining chains are over mixed cores, where no
analogous vanishing is known, and the majorant above shows they still have superexponential absolute count.

### 2.3 Smallest statements that would close the problem (none proved)
(P1) **Signed strict-merge bound.** There are B, Gamma such that for every j and every core state p of length j with
tags summing to b, the vector G_p = sum_{l<j} M_{jl}F_l (signed, before applying H_j) satisfies
sum_a |[x^a]G_p| Gamma^{-a} <= B^{b}. Combined with the proved |H_j| bound (1-3/Gamma)^{-j} this gives
|nu(a,b)| <= (1-3/Gamma)^{-b} B^b Gamma^a, i.e. the target. (Here B must absorb only one H-level, not b of them.)
(P2) Equivalent single-level form: the generating function of the right side of R1 summed over strict merges of
(0,1)^b, which by R1 equals K_b F_b, has coefficients bounded by B^b Gamma^a. Since K_b has nonnegative coefficients
bounded by 2^b per degree, (P2) is equivalent to the target up to the factor 2^b, i.e. it is a reformulation, not a
reduction. I record it because it isolates exactly where signs must be used.
(P3) A combinatorial route: an exponential bound on the reduced Euler characteristic of the order complex of mixed
cores below (a,b) via a Morse matching (discrete Morse theory) with exponentially many critical cells. The support
theorem is already such a matching for pure and size-2 blocks; extending it to mixed cores is the missing step.

### 2.4 Correction to my ANS-123 report
In ANS-123 §2.3 I guessed a diagonal rate of about 3.2-3.3 per unit of a+b from data up to k=15. The longer data of
ANS-122 (k<=19, windowed rate about 2.80, oscillation period 8-10) supersede that guess; the k=13-15 ratios I used were
at a peak of the oscillation.

## Files (all in the working folder, not published)
`upper.py` (definition-level upper intervals), `check_rows.py` (F_1, R2), `check_R1.py` (R1), `checkH.py` (sign rule
and 3^h), `majorant.py` (exact transfer and state-level majorant), `chains.py`, `coremaj.py`, `amp.py`, `f3.py`.
Not checked: §5 (more colours); the row-4 rational certificate; the exact values rho(T_c) (taken from the file and
compared only with ANS-122 rates).
