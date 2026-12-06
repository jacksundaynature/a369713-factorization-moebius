VERDICT: no error found

I independently derived every item marked **PROVED** in `ANS-086.md`, tested the principal identities and inequalities from the definition, and then read the author’s proofs. All proved items are correct. The numerical checks described below also agree with the reported results.

The unrestricted exponential bound remains **conjectural**; neither the residue transform nor the finite computations establish it.

All line references below refer to `ANS-086.md`.

**Verdict table**

| Item | Lines | Verdict | Assessment |
|---|---:|---|---|
| Definition and upper Möbius recurrence | 24–41 | **CORRECT** | Each distinct coarsening must be counted once, independently of the number of packings producing it. |
| Lemma 1: descending closure identity | 45–73 | **CORRECT** | The equivalence \(u\le f(x)\iff u\le x\) for fixed \(u\) gives the claimed triangular equations. |
| Lemma 2: residue parametrization | 79–108 | **CORRECT** | Congruences determine the residues, and all representations correspond exactly to \(u,v\ge0\), \(u+v=t(k)\). |
| Theorem 3: two-inequality packing criterion | 110–143 | **CORRECT** | The total-weight equation supplies the required divisibility conditions; the remaining allocation is feasible whenever both inequalities hold. |
| Scaling by a common divisor | 145 | **CORRECT** | Scaling preserves and reflects merging, hence gives an isomorphism of the relevant intervals. |
| Lemma 4: normalization is a descending closure operator | 149–175 | **CORRECT** | Descent, idempotence, and the two independent carry operations are valid. |
| Theorem 5: two-generator polynomial transform | 179–208 | **CORRECT** | The semigroup subposet is closed upward. Only weights \(p,q,pq\) have fixed singleton tops, giving exactly the five stated monomials. |
| Specialization to \(2,3\), including equations (9) and (10) | 212–246 | **CORRECT** | The positive parts with \(t=0\) are exactly \(2,3,4,5,7\); coefficient extraction gives both identities. |
| Theorem 6: transform using residues modulo \(b\) | 250–267 | **CORRECT** | The normalization has one carry operation, and the fixed-top contributions are \(u+v-u^b\). |
| Theorem 7: factorial bound | 275–296 | **CORRECT** | Saturated-chain counting and extension of strict chains give the stated factor \(1/2\). |
| Corollary 8: bounded-multiplicity subexponential bound | 300–319 | **CORRECT** | The length estimate and factorial bound establish the stated asymptotic bound, with fixed \(M\) essential to the subexponential conclusion. |
| Theorem 9: \(\mu(p^a,q)=(-1)^a\) when \(p\nmid q\) | 323–352 | **CORRECT** | The exceptional bin is identifiable, the intersection of the two atom filters is as stated, and induction applies. |
| Failure of blockwise multiplicativity | 425–440 | **CORRECT** | The displayed interval is a three-element chain, whose endpoint Möbius value is \(0\), whereas the proposed product is \(1\). |
| Noninjectivity of the transform | 549–563 | **CORRECT** | \(X_4-X_2^2\) belongs to the kernel for \(p=2,q=3\); the transform alone cannot bound individual coefficients. |
| Tree count, sufficient matching statement, and conditional \(D=5\) implication | 567–595 | **CORRECT** | The tree count and conditional implication are valid. The required matching and inequality (17) remain explicitly conjectural. |

**Independent proof checks**

For clarity, write \(H=\langle p,q\rangle\) for the semigroup, avoiding confusion with the statistic \(S(\lambda)\).

For coprime \(p,q\ge2\), define
\[
0\le r(k)<q,\qquad pr(k)\equiv k\pmod q,
\]
\[
0\le s(k)<p,\qquad qs(k)\equiv k\pmod p,
\qquad
t(k)=\frac{k-pr(k)-qs(k)}{pq}.
\]
For partitions with positive parts in \(H\), put
\[
R(\lambda)=\sum_i r(\lambda_i),\qquad
S(\lambda)=\sum_i s(\lambda_i),\qquad
T(\lambda)=\sum_i t(\lambda_i).
\]

1. **PROVED: representation and packing criterion.**

   Any nonnegative solution of \(pi+qj=k\) necessarily has
   \[
   i=r(k)+qu,\qquad j=s(k)+pv
   \]
   with nonnegative integers \(u,v\). Substitution gives \(u+v=t(k)\). Conversely, every such pair produces a representation. This proves Lemma 2, including \(k\in H\iff t(k)\ge0\).

   Suppose \(|\lambda|=pa+qb\), every part belongs to \(H\), and \(R\le a,\ S\le b\). Then
   \[
   p(a-R)+q(b-S)=pqT.
   \]
   Reduction modulo \(q\) and \(p\) gives integers
   \[
   U=\frac{a-R}{q}\ge0,\qquad V=\frac{b-S}{p}\ge0,
   \qquad U+V=T.
   \]
   Choose \(0\le u_i\le t(\lambda_i)\) with \(\sum_i u_i=U\), which is possible because these integer capacities permit every total from \(0\) to \(T\). Setting \(v_i=t(\lambda_i)-u_i\) produces a packing using exactly \(a\) copies of \(p\) and \(b\) copies of \(q\). Necessity follows by summing the corresponding representations of the bins.

2. **PROVED: closure operator and polynomial transform.**

   The normalization
   \[
   f(\lambda)=\bigl(p^{R(\lambda)},q^{S(\lambda)},(pq)^{T(\lambda)}\bigr)
   \]
   refines \(\lambda\) and fixes precisely the partitions with parts in \(\{p,q,pq\}\).

   For a binary merge \(k,l\mapsto k+l\), write
   \[
   r(k)+r(l)=r(k+l)+q\epsilon,\qquad
   s(k)+s(l)=s(k+l)+p\delta,
   \]
   where \(\epsilon,\delta\in\{0,1\}\). Weight comparison gives
   \[
   t(k+l)=t(k)+t(l)+\epsilon+\delta.
   \]
   Thus the normalized merge is realized by merging \(q\) copies of \(p\), or \(p\) copies of \(q\), into copies of \(pq\). The two operations use disjoint part types. This proves monotonicity.

   For any descending closure operator and fixed point \(u\),
   \[
   u\le f(x)\iff u\le x.
   \]
   Consequently, the upper sums of the fiber sums are \(\mathbf1_{\{u=1\}}\). Inverting this finite triangular system gives Lemma 1.

   Apply it separately at each weight. The semigroup subposet is closed under coarsening, so its upper Möbius values agree with those in the full integer-partition poset. The singleton top is fixed only at weights \(p,q,pq\). At weight \(pq\), the fixed-point poset consists of
   \[
   (p^q),\quad(q^p),\quad(pq),
   \]
   with upper Möbius values \(-1,-1,1\). Hence
   \[
   \sum_{\lambda:\lambda_i\in H\setminus\{0\}}
   \mu(\lambda)x^{R(\lambda)}y^{S(\lambda)}w^{T(\lambda)}
   =x+y+w-x^q-y^p.
   \]
   The identity is well-defined as a formal series: each monomial determines the finite weight \(pR+qS+pqT\). Weights outside \(H\) contribute nothing.

3. **PROVED: the additional specializations.**

   For \(p=2,q=3\), the positive possibilities with \(t(k)=0\) are precisely
   \[
   k=2r+3s,\qquad 0\le r<3,\quad0\le s<2,
   \]
   namely \(2,3,4,5,7\). Extracting \(w^0\), then \(x^a y^b\) for \(a,b\ge1\), proves equations (9) and (10). A summand indexed by \(c,d,e\) in (10) has length
   \[
   a+b-c-d-2e<a+b.
   \]

   For Theorem 6, replacing each part \(k\) by \(k\bmod b\) ones and \(\lfloor k/b\rfloor\) copies of \(b\) gives the analogous closure operator. Its fixed singleton tops occur only at weights \(1\) and \(b\), yielding \(u+v-u^b\).

4. **PROVED: factorial and bounded-multiplicity bounds.**

   With \(k\) current parts, there are at most \(\binom{k}{2}\) possible next binary merges. Every saturated chain from an \(\ell\)-part partition to the top has \(\ell-1\) merges. Therefore there are at most
   \[
   \prod_{k=2}^{\ell}\binom{k}{2}
   =\frac{\ell!(\ell-1)!}{2^{\ell-1}}
   \]
   saturated chains.

   Every strict endpoint chain extends to a saturated chain. Each saturated chain has \(\ell-2\) internal elements and thus \(2^{\ell-2}\) endpoint-preserving subchains. The alternating-chain formula consequently gives
   \[
   |\mu(z)|\le
   2^{\ell-2}\frac{\ell!(\ell-1)!}{2^{\ell-1}}
   =\frac{\ell!(\ell-1)!}{2}.
   \]
   No injectivity of the map from labelled partitions is required.

   If multiplicities are at most \(M\), the \(i\)-th smallest part is at least \(\lceil i/M\rceil\), whence
   \[
   n\ge\frac{\ell(\ell+1)}{2M}.
   \]
   Combining this with the factorial estimate proves
   \[
   \log\max(1,|\mu(z)|)
   =O\!\left(\sqrt{Mn}\log(Mn+2)\right).
   \]
   The singleton case is immediate. For fixed \(M\), the bound is \(o(n)\).

5. **PROVED: the exceptional-part formula.**

   When \(p\nmid q\), every coarsening of \((p^a,q)\) has exactly one part not divisible by \(p\): the bin containing \(q\). For \(a\ge2\), the two atoms are
   \[
   A=(p^{a-2},2p,q),\qquad B=(p^{a-1},p+q).
   \]
   Every strict coarsening lies above one of these atoms. Moreover, \(B\not\succeq A\), while every strict coarsening of \(B\) lies above \(A\). Thus
   \[
   \uparrow A\cap\uparrow B=\uparrow B\setminus\{B\}.
   \]
   Both principal filters have Möbius sum zero. Inclusion–exclusion gives
   \[
   \mu(p^a,q)=-\mu(p^{a-1},p+q).
   \]
   Since \(p\nmid p+q\), induction from \(a=0,1\) proves \((-1)^a\). Coprimality is unnecessary here.

6. **PROVED, conditional: the proposed tree bound implies \(D=5\).**

   The number
   \[
   B(z)=C_{\ell-1}\frac{\ell!}{\prod_jm_j!}
   \]
   counts the stated plane binary trees with multiset leaf labels. A sign-reversing matching with the proposed injection of unmatched chains would imply \(|\mu(z)|\le B(z)\).

   Distinct orderings of the parts inject into compositions of \(n\) into \(\ell\) positive parts. Therefore
   \[
   B(z)\le4^{\ell-1}\binom{n-1}{\ell-1}
   \le\sum_{j=0}^{n-1}4^j\binom{n-1}{j}
   =5^{n-1}.
   \]
   The implication is correct; existence of the matching is not proved.

**Numerical checks**

I wrote independent programs from the merging definition. The primary computation enumerates partitions, constructs distinct binary merges, takes unions of their upper sets, and evaluates the upper Möbius recurrence using exact integers. A separate recursive bin-assignment algorithm checks reachability without using merge-generated upper sets.

| Check | Independently verified range or count | Result |
|---|---|---|
| Upper Möbius values | Every partition of \(1\le n\le30\): **28,628 partitions** | Completed |
| Independent bin-assignment comparison | Every equal-weight ordered pair for \(1\le n\le14\): **41,073 pairs** | No disagreement |
| Two-generator transforms | All **22 ordered coprime pairs** \(2\le p,q\le7\), at every weight \(1\le n\le30\): **660 pair–weight tests** | All coefficient identities hold |
| Semigroup partitions in those tests | **26,010 pair–partition incidences** | All included |
| Residue parametrization | Every \(0\le k\le30\), for every tested pair, against direct enumeration of \(pi+qj=k\) | No disagreement |
| Closure operator | Descent and idempotence on every relevant partition; monotonicity on **111,266 binary-merge covers** | All pass |
| Packing criterion | Every \(a,b\ge0\) with \(1\le pa+qb\le30\), against every partition of that weight, for all 22 pairs: **1,249,242 comparisons** | No disagreement |
| Theorem 6 | All \(2\le b\le31\), through weight \(30\): **900 base–weight tests** | All coefficient identities hold |
| Exceptional-part formula | All **730 cases** with \(a\ge1\), positive \(p,q\), \(p\nmid q\), and \(pa+q\le30\) | All agree with \((-1)^a\) |
| Factorial bound | Every partition through weight \(30\) with at least two parts | No violation |
| Multiplicity–length inequality | Every partition through weight \(30\), using its actual maximum multiplicity | No violation |
| Conjectural inequality (17) | All **28,628 partitions** through weight \(30\) | No violation; finite evidence only |

The 11 unordered generator pairs, each tested in both orders, were
\[
(2,3),(2,5),(2,7),(3,4),(3,5),(3,7),
(4,5),(4,7),(5,6),(5,7),(6,7).
\]

I also reproduced every entry of the maximum-value table at lines 478–507 and checked the displayed maximizers:
\[
\mu(1^{12},2^6,3^2)=22{,}529{,}406,\qquad
\mu(2^3,3^3,4,5,6)=899.
\]
The maximum absolute value in the family with both part types \(2,3\) present, through weight \(30\), is \(91\), attained at \((2^9,3^4)\).

The three counterexample intervals were independently reconstructed and their Möbius values recomputed using bin assignments:

| Bottom partition | Upper-interval size | Möbius value |
|---|---:|---:|
| \((1,2,3,4,5)\) | 36 | 26 |
| \((3^5,4^2)\) | 47 | 4 |
| \((1^6,2^2,3^4)\) | 691 | 148 |

The rank aggregates printed in Sections 6.1 and 6.2 agree exactly.

For the fixed-point averaging example, I generated all **877 labelled set partitions of seven elements** and evaluated the fixed-poset Möbius value for **every one of the 240 elements of \(S_5\times S_2\)**. The identity gives \(720\); all other 239 elements give \(0\). Thus the average is exactly \(3\), whereas the quotient-poset value is \(4\), confirming the counterexample.

The programs and logs are retained in the designated working folder as `referee_checks.py`, `supplementary_checks.py`, `check_results.json`, `supplementary_results.json`, and their run logs. Both programs exited successfully. The requested `nice -n 15` priority change was refused with `setpriority: Operation not permitted`; computation continued at ordinary priority, as expressly permitted by the residue-transform-referee request.

**Scope and what was not verified**

- I did not read `the private project state file` or anything in `the author working directory`. Statements were extracted first; independent derivations and the primary numerical checks preceded reading the author’s proofs.
- I did not inspect the author’s original programs or execution logs. The numerical results above come from independently written programs.
- Numerical verification stops at weight \(30\). In particular, when \(pq>30\), the coefficient at weight \(pq\) is covered by the general proof, not by the finite computation.
- I did not perform a formal proof-assistant verification.
- I did not audit the literature-search history or bibliographic claims in Section 9, and make no novelty claim.
- I did not prove inequality (17), construct its proposed sign-reversing matching, or resolve the unrestricted exponential-bound conjecture. These are correctly identified as unresolved in `ANS-086.md`.