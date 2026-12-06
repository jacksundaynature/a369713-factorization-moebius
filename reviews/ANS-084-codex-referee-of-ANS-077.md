VERDICT: errors found: a sign typo at line 412 and a missing empty-maximum convention at lines 525–529. All principal PROVED claims are correct.

The two corrections below do not affect the universal chain bound, the bounded-exponent theorem, \(C_2=1\), the directional assembly identity, or the constant \(14\) in the walk bound.

Line references refer to `ANS-077.md`. **PROVED** below denotes a mathematical argument; **NUMERICAL** denotes a completed finite computation.

**Verdict table**

| Location and quoted claim | Verdict | Finding or repair |
|---|---|---|
| Lines 31–54: “\(a(n)\le K!(K-1)!\)” | **CORRECT** | Chains lift to the labeled partition lattice. Counting maximal chains and their subchains gives exactly the stated upper bound. |
| Lines 56–117: “\(a(n)\le E^{2K}n^2/K\)” and “\(a(n)\le C_E n^2/K\)” | **CORRECT** | Both arguments work uniformly over the number and choice of primes. The displayed construction of \(C_E\) is effective. |
| Lines 119–157: “\(a(n)\le n^2/\Omega(n)\)” for exponents at most two | **CORRECT** | The auxiliary inequality \(K!\le n\), including the odd-\(K\) cases, is valid. The squared-prime-product corollary follows for every choice of distinct primes. |
| Lines 161–181: deleting units gives the stated packing models | **CORRECT** | Restoring the deleted units gives the inverse correspondence. In the directional model, transverse coordinates must be filled exactly. |
| Lines 183–226: the fiber criterion (5) and survivor classification | **CORRECT** | Forbidden bumps are precisely those selecting consecutive directional exponents in one transverse fiber. The pure-fiber argument can be expanded as below. |
| Lines 228–255: assembly identities (6)–(7) | **CORRECT** | For \(r\ge2\), the auxiliary element lies strictly below the top. Subtraction of the two Möbius-column identities and finite unrolling are valid. |
| Lines 259–334: bounds (8)–(11), particularly \(14^{d(\nu)}\) | **CORRECT** | Contiguous fiber ordering repairs the interference issue. There is at most one eligible descent, irrespective of dimension. The terminal correction has the stated positive sign. |
| Lines 338–386: four counterexamples to other extensions | **CORRECT** | All four counterexamples were reproduced independently; concrete integer versions appear below. |
| Lines 394–450: shuffle bounds, equivalence of conjectural scales, and the conditional implications | **CORRECT** | These follow from prime words with cuts, the ordered-factorization recurrence, and \(2^K\le n\). They do not establish the conjectural hypotheses. |
| Line 412: “the bottom Möbius value is \((r-1)!\)” | **WRONG as a signed statement** | It is \((-1)^{r-1}(r-1)!\). Already \(n=6\) has bottom value \(-1\), not \(1\). Replace “value” by “absolute value,” or insert the sign. The growth argument remains correct. |
| Lines 452–458: the \(D=1\) version of (PT) is false | **CORRECT** | For five distinct primes, the independently computed value is \(150>120\). |
| Lines 525–529: “\(\max_{\nu\ {\rm nonterminal}}|M_{e,i}(\nu)|\)” | **GAP — notation only** | If \(e_i=1\), there are no nonterminal cores. Define the maximum over the union of both displayed sets, or explicitly set the empty maximum to \(0\). |
| Lines 531–560: residual bounds (15) and equivalence with (R) | **CORRECT after that convention** | The termwise estimate, \(d(\nu)+m_i(\nu)\le K\), and \(|V(e)|\le H(n)\) give the claimed inequalities. |
| Lines 473–488 and 505–519: numerical tables | **CORRECT** | All 14 rows and all nine displayed Möbius values for \(e=(2,2)\) were reproduced. |

**Independent mathematical checks**

I extracted the statements before reviewing the proof blocks and wrote fresh code using integer factorizations. I did not read `the private project state file` or `the author working directory`, and did not use the author’s programs or saved numerical results.

**1. Universal chain bound — PROVED.**

Label the \(K\) prime occurrences. Mapping each block of a labeled set partition to the product of its prime occurrences maps partitions to multiplicative factorizations.

Every strict factorization chain ending at \(\{n\}\) lifts: realize its first factorization with labeled blocks, then merge those blocks according to each subsequent coarsening. Strict coarsening decreases the number of blocks, so the lifted chain remains strict. Projection of labeled chains is therefore surjective onto factorization chains.

The alternating-chain formula gives
\[
a(n)\le
\#\{\text{strict factorization chains ending at }\{n\}\}.
\]
The labeled partition lattice has
\[
\prod_{j=2}^{K}\binom j2
=\frac{K!(K-1)!}{2^{K-1}}
\]
maximal chains. Each contains \(2^{K-1}\) subchains containing the top. Every chain ending at the top extends to a maximal chain, hence
\[
a(n)\le K!(K-1)!.
\]
This also covers \(K=1\), with \(0!=1\). No assertion about preservation of Möbius values under the quotient is needed.

**2. Bounded exponents and dependence on primes — PROVED.**

Write the prime occurrences in increasing order as \(q_1,\ldots,q_K\). If each prime occurs at most \(E\) times, then
\[
q_t\ge p_{\lceil t/E\rceil}\ge t/E.
\]
Consequently,
\[
K!\le E^K n,
\qquad
a(n)\le\frac{(K!)^2}{K}
\le\frac{E^{2K}n^2}{K}.
\]
Since \(2^K\le n\) and \(E\ge1\),
\[
E^{2K}\le n^{2\log_2 E},
\]
which proves the coefficient-free form.

The explicit constant in lines 80–115 also works. Put
\[
S=\{p:p\le2^{4E}\},\quad
\delta=\prod_{p\in S}(1-p^{-1}),\quad
Q=\prod_{p\in S}p,\quad A=|S|+Q,\quad T=2EA.
\]
The finite Euler product contains all reciprocal integers up to \(2^{4E}\), so
\[
\delta^{-1}\ge\sum_{m\le2^{4E}}\frac1m
\ge1+2E>2E.
\]
Counting numbers coprime to \(Q\) yields
\[
\pi(x)\le A+\frac{x}{2E}.
\]
Thus \(p_j\ge Ej\) for \(j\ge2A\), and \(q_t\ge t\) for \(t\ge T\). It follows that
\[
\frac{K!}{n}\le(T-1)!,
\qquad
C_E=((T-1)!)^2
\]
is valid. This is a finite, effective construction, although far too large for practical use.

The prime dependence is correct in two senses:

- For a fixed exponent pattern, \(a(n)\) is unchanged when the primes change. The smallest integer with that pattern uses the smallest primes, assigning larger exponents to smaller primes. The latter assertion follows by exchanging \(p^a q^b\) with \(p^b q^a\) when \(p<q\) and \(a>b\).
- For fixed \(K\) and an exponent cap \(E\), the smallest possible \(n\) uses the first \(K\) entries of the list in which every prime appears \(E\) times.

Therefore the smallest primes are indeed the worst case for the stated bounds.

For \(E=2\), let \(P_s=\prod_{j=1}^s p_j\). The explicit checks
\[
P_s^2\ge(2s)!\qquad(0\le s\le4)
\]
are correct. For \(s\ge5\), excluding the composite odd candidate \(9\) gives \(p_s\ge2s+1\); hence
\[
\frac{P_s^2}{(2s)!}
=
\frac{P_{s-1}^2}{(2s-2)!}
\frac{p_s^2}{(2s-1)(2s)}
\ge1.
\]
For odd \(K=2s+1\), the elementary inequality \(p_{s+1}\ge2s+1\) gives
\[
P_s^2p_{s+1}\ge(2s+1)!.
\]
Thus \(K!\le n\) whenever all exponents are at most two, proving
\[
a(n)\le\frac{n^2}{K}.
\]
In particular,
\[
a((p_1\cdots p_r)^2)
\le\frac{(p_1\cdots p_r)^4}{2r}
\]
holds for arbitrary distinct primes, not only initial primes.

**3. Directional survivors and assembly — PROVED.**

Fix the deleted prime direction \(u_i\). Restoring \(m_i(\nu)\) copies of \(u_i\) reconstructs the full factorization uniquely.

If a target core bin receives no original core vector, it consists entirely of deleted \(u_i\)-units. A core bin of that kind contains at least two units and therefore accommodates the auxiliary \(2u_i\). Such a target cannot survive.

A survivor consequently has at most as many core bins as the source. In the equal-length case, every bin receives one original core vector. Any increment of at least two again accommodates the auxiliary pair, so all increments are zero or one.

For a unit bump, every nonpure target bin must receive a nonpure original vector. Their numbers agree, and transverse coordinates must be filled exactly; thus these assignments are bijections within individual fibers.

Within one fiber, write the original coordinates and bumped capacities as
\[
a_1\le\cdots\le a_l,\qquad r_j=a_j+\epsilon_j,
\quad \epsilon_j\in\{0,1\}.
\]
Canonical suffix selection keeps the capacities sorted. A feasible bijection with slack at least two exists precisely when consecutive original values were both bumped:

- If bumped values \(a,a+1\) occur, exchange their destinations. The \(a\)-item then occupies capacity \(a+2\), leaving room for \(2u_i\).
- Conversely, suppose the item at index \(s\) is assigned to capacity \(r_t\ge a_s+2\). Then \(t>s\), and each intervening boundary satisfies \(a_j\le r_{j-1}\); otherwise the larger items would have too few available bins. Crossing the two successive integer levels requires bumps at consecutive original values.

The pure-fiber paragraph at line 222 is compressed but valid. Here is an explicit induction. Let \(L\) be the largest original pure size.

- If an \(L\)-item is bumped, no \(L-1\)-item is bumped under the allowedness assumption. The bins of capacity at least \(L\) are exactly those corresponding to the original \(L\)-items. All those items must occupy these bins alone, since every other pure item has size at least two and capacities are at most \(L+1\).
- If no \(L\)-item is bumped, every bin that can hold an \(L\)-item has capacity \(L\). Interchanging equal-capacity bins lets us remove an original \(L\)-item with its own bin.

Repeating leaves no place for the additional size-two item. Thus the auxiliary pair cannot be packed unless some fiber contains consecutive bumped values. This proves (5).

For \(r\ge2\), the core is nonempty, so for a nonterminal core
\[
\nu<A_i(\nu)<\{e\}.
\]
Subtracting the upper-column Möbius identities at \(\nu\) and \(A_i(\nu)\) gives (6). Every allowed bump increases \(s_i\), so substitution terminates and gives the signed-walk assembly formula (7).

**4. Weighted walk bound — PROVED.**

The extension preserves the scalar proof provided each fiber occupies a contiguous interval of particle indices.

Split a nonsingleton step at its largest index; merge a descending singleton followed by a step when their union is allowed. These operations preserve canonical suffix selection and reverse one another.

The delicate issue is whether splitting creates an earlier merge. If a preceding singleton conflicts with an index in the old step, those two indices lie in the same fiber at consecutive values. Contiguity forces the maximum index of the old step into that fiber too. Its value either preserves the conflict or makes the old step forbidden. Thus no earlier operation appears. The corresponding check after merging follows from allowedness of subsets.

Unpaired walks have singleton steps. A surviving descent has a unique possible target: the eligible block top one unit below the preceding particle in the same fiber. Other fibers provide no additional descent choices.

Let \(b\) count block tops above the last moved index. With state weight \(x^b\):

- a repeat preserves \(b\);
- the \(t\)-th ascent changes it to \(b-t\);
- the unique possible descent increases it by at most two.

Therefore
\[
\sum_{\text{next states}}x^{b'}
\le C_xx^b,\qquad
C_x=1+\frac1{x-1}+x^2,
\]
and the unrestricted coefficients satisfy
\[
A_h\le x^{d(\nu)}C_x^h.
\]

For remaining budget \(H=m_i(\nu)\ge2\), terminal truncation affects only endpoints at increase \(H\). The excluded walks pass through increase \(H-1\) and then take one singleton step. Their final step contributes a minus sign, so removing them gives exactly the **plus** correction in (11).

Writing \(\beta=C_x/R<1\), the resulting sum is at most
\[
x^d\left[
\frac1{1-\beta}
+\frac1R\left(d+\frac{\beta}{1-\beta}\right)
\right].
\]
If the bracket is \(\alpha+\gamma d\), then \(\alpha\ge1\), \(\gamma=1/R\), and
\[
\alpha+\gamma=\frac{R+1}{R-C_x}.
\]
For integer \(d\ge1\), \(\alpha+\gamma d\le(\alpha+\gamma)^d\). Empty cores and \(H\le1\) have only the empty walk.

Finally,
\[
x=\frac32,\quad C_x=\frac{21}{4},\quad R=6
\]
give
\[
\frac{x(R+1)}{R-C_x}=14.
\]
There is no missing dimension factor.

**5. Counterexamples — PROVED and independently computed.**

The following use \(u\leftrightarrow2\) and \(v\leftrightarrow3\).

| Example | Full integer factorizations | Verified failure |
|---|---|---|
| Simultaneous deletion, lines 338–350 | \(n=12\), \(x=(2,2,3)\), \(A=(3,4)\), \(z=(2,6)\) | \(x<z\), \(A\nleq z\), and \(\mu(z,\{12\})=-1\). The all-unit core grows from zero parts to one. |
| Increment in another coordinate, lines 354–362 | \(n=648\), \(x=(2,2,3,3,3,6)\), \(A=(3,3,3,4,6)\), \(z=(2,2,162)\) | \(x<z\), \(A\nleq z\). The sole core factor changes from \(6\) to \(162=6\cdot3^3\). |
| Consecutive total degrees, lines 364–372 | \(n=432\), \(x=(2,2,4,27)\), \(A=(4,4,27)\), \(z=(8,54)\) | \(x<z\), \(A\nleq z\), despite consecutive original total degrees \(2,3\). |

For the noncontiguous ordering example, the first-operation transformation was computed explicitly:
\[
(\{3\},\{1,2\})
\longmapsto
(\{3\},\{2\},\{1\})
\longmapsto
(\{2,3\},\{1\}).
\]
The second application does not return the original walk. The claimed failure is genuine.

The separate counterexample to (PT) with \(D=1\) is also correct:
\[
a(2310)=150>120=5!.
\]

**6. Auxiliary conclusions and the residual formulation — PROVED.**

The inequalities
\[
\operatorname{Sh}(e)\le H(n)\le2^{K-1}\operatorname{Sh}(e)
\]
follow respectively by counting prime-only ordered factorizations and by mapping prime words with cuts onto arbitrary ordered factorizations. Thus (13) and (14) are equivalent after changing the exponential constant.

The induction proving \(H(n)\le n^\rho\), where \(\zeta(\rho)=2\), is valid, including the base \(H(1)=1\). The conditional implications from (CT) or (PT), together with the stated exponential bound on \(S(k)\), are consequently valid.

For the residual quantity, the clean definition is
\[
B_{e,i}=
\max\!\left(
\{|M_{e,i}(\nu)|:\nu\text{ nonterminal}\}
\cup
\{|c_{e,i}(\nu)|:\nu\text{ terminal}\}
\right).
\]
This union is nonempty because it contains the top contribution \(1\). It avoids the undefined inner maximum when \(e_i=1\).

Assembly gives
\[
|c_{e,i}(\nu)|\le14^{d(\nu)}6^{m_i(\nu)}B_{e,i}.
\]
Because \(d(\nu)+m_i(\nu)\le K\) and \(|V(e)|\le H(n)\),
\[
B_{e,i}\le a(n)\le H(n)14^K B_{e,i}
\le n^{\rho+\log_2 14}B_{e,i}.
\]
The necessity and sufficiency of (R), on integers with at least two distinct prime factors, follow. No bound for the unrestricted residual terms has been proved by this argument.

**Numerical verification and exact ranges**

The fresh enumerator generates nondecreasing tuples of integers greater than one with product \(n\). Pair merges generate the refinement order; upper sets then give
\[
\mu(\{n\},\{n\})=1,\qquad
\mu(x,\{n\})=-\sum_{y>x}\mu(y,\{n\}).
\]
A separate recursive divisibility-based bin assignment checks order comparisons. Ordered-factorization counts were computed by summing permutation counts of unordered factorizations and cross-checked against the proper-divisor recurrence. Walk computations use signed path accumulation and exact rational arithmetic.

**NUMERICAL — complete integer sweep.**

- Checked every \(1\le n\le20000\); \(a(1)=H(1)=1\) was checked separately.
- The 19,999 integers \(n>1\) represent **100 exponent patterns**, containing **23,241 factorization-poset elements** in total across their representatives.
- The maximum \(\Omega(n)\) in this range is \(14\).
- Every integer satisfied the universal chain bound and
  \[
  a(n)K\le E^{2K}n^2,\qquad E=\max e_i.
  \]
  The coefficient-free consequence was checked through its exact intermediate inequalities, avoiding floating-point logarithms.
- All **16,638 cube-free integers** in the range satisfied \(a(n)K\le n^2\).
- The simple-prime formula was checked on **17,471 composite integers** with a simple prime factor.
- Over all \(2\le n\le20000\), the largest computed value of \(a(n)K/n^2\) was \(1/4\). This is a finite observation, not a claimed universal bound.

**NUMERICAL — structured squared-prime products.**

Here \(n=(2\cdot3\cdots p_r)^2\).

| \(r\) | \(n\) | Number of factorizations | \(a(n)\) | \(H(n)\) | Bottom Möbius value |
|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 2 | 2 | 2 | \(-1\) |
| 2 | 36 | 9 | 10 | 26 | \(-1\) |
| 3 | 900 | 66 | 202 | 818 | \(-16\) |
| 4 | 44,100 | 712 | 8,698 | 47,834 | \(-312\) |
| 5 | 5,336,100 | 10,457 | 646,186 | 4,488,722 | \(-11,352\) |

Every row satisfies \(2r\,a(n)\le n^2\). No numerical claim is made for \(r\ge6\).

**NUMERICAL — directional identities and walks.**

The tested patterns were:

- every unordered positive exponent pattern with \(2\le K\le6\) and at least two coordinates: **23 patterns**;
- additionally \((8,2),(6,3),(4,4),(3,3,2),(6,2,1)\).

For all 28 patterns, every coordinate and every core were included.

| Check | Completed evaluations |
|---|---:|
| Direct order versus pair-merge reachability | 334,486 |
| Bump-packing criterion (5) | 2,943 |
| Nonterminal survivor classification and recurrence (6) | 688 |
| Assembly (7) and weight-six bound (9) | 6,607 |
| General bound (8), at three parameter pairs | 19,821 |
| Unrestricted estimate (10) | 30,432 |
| Truncation identity (11) | 125,824 |

The parameter pairs for (8) were
\[
(x,R)=\left(\frac32,6\right),\quad(2,7),\quad
\left(\frac32,\frac{107}{20}\right).
\]
All satisfy \(R>C_x\).

The largest normalized quantity
\[
14^{-d(\nu)}
\sum_y |W(\nu,y)|6^{-h(\nu,y)}
\]
among these tests was
\[
\frac{56303}{653184}<1,
\]
attained for \(e=(6,3)\), deleting the first prime, with core consisting of three singleton copies of the second prime.

Additional completed checks reproduced all 14 original table rows, their stated finite (CT) checks, the nine individual values at \(n=36\), all counterexamples above, and the finite Euler-product inequality for \(E=1,2,3\).

Reproduction programs and outputs are `check.py`, `supplement.py`, `sweep.json`, `directional.json`, `structured.json`, and `supplement.json` in the assigned working folder.

**Relation to known results**

The squarefree case is the ordinary partition lattice. Its formula
\[
\mu(x,\hat1)=(-1)^{\ell(x)-1}(\ell(x)-1)!
\]
already explains the squarefree factorial contribution.

For \(n=mq\), where \(q\nmid m\) and \(m>1\), Mirzavaziri–Yaqubi prove
\[
a(n)=2H(m).
\]
The condition \(m>1\) matters: \(a(q)=1\), whereas \(2H(1)=2\). Their result supplies a polynomial bound for the simple-prime subfamily. [Mirzavaziri–Yaqubi, Corollary 7](https://arxiv.org/html/2611.18194v1)

That formula does not cover \((p_1\cdots p_r)^2\), or more generally patterns with every exponent at least two. The bounded-exponent theorem therefore extends beyond those two previously treated subclasses.

However, **the proof of (b) is an elementary consequence of standard chain-counting machinery, the chain-lifting observation, and elementary prime sparsity**. It does not need the directional assembly or walk theorem. An additional argument beyond the cited simple-prime formula is necessary, but ANS-077 supplies a short one; the result does not depend on a new cancellation estimate.

The literature and repository search was completed by **2026-12-06 20:34:22 JST**, read from the system clock. I searched:

- arXiv for the named paper and inspected its relevant results;
- the web for `"A369713" "bounded"`, `"A369713" "bounded exponents"`, `"A369713" cube-free`, and multiset-partition Möbius bounds;
- GitHub pull requests for `a369713` in `lefttosolve2/open-math-agents`, finding the [statement registration](https://github.com/lefttosolve2/open-math-agents/pull/81528), [R1](https://github.com/lefttosolve2/open-math-agents/pull/142845), and [R2](https://github.com/lefttosolve2/open-math-agents/pull/152491);
- `the-omega-institute/trureturing` for `A369713`, with no matches;
- the OEIS entry directly and through indexed search.

The available R1/R2 statements remain conditional reductions; they do not supply the bounded-exponent theorem. I also inspected their local `upstream/main` statements without running Lean. Direct retrieval of A369713 failed, and indexed search did not provide a usable copy.

These searches did not locate the same bounded-exponent theorem. They do **not** establish worldwide novelty.

**What was not verified and operational limitations**

- No Lean verification was performed.
- The author’s original execution logs and exact historical test counts were not audited; the counts above come from fresh computations.
- The enormous factorial defining the general \(C_E\) was not materialized numerically. Its validity was checked mathematically.
- No numerical enumeration was performed for squared-prime products with \(r\ge6\), or for all larger exponent patterns.
- No unrestricted version of (CT), (PT), or (R) was proved or assumed.
- The requested `nice -n 15` invocation reported `setpriority: Operation not permitted`. The numerical sweep nevertheless executed within that invocation and completed successfully. No workaround to the priority restriction was used; subsequent computations were short, small-scale checks.
- No prohibited research folder was read, no outward write was made, and no answer file was written manually.