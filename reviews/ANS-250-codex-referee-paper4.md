# Referee report on paper 4 — REQ-250

**Overall verdict: ACCEPT AFTER LISTED EDITS.**

I found no error in the argument establishing the main automorphism and reconstruction theorems. The repaired existence statement, the reduction to all comparison shapes in the one-colour case, and the simultaneous induction are correct. My independent recomputations reproduce all six certificates, all nine pairs with \(X=Y\), and the multicolour residual results at masses 9 and 10.

There is, however, an incorrect designation of an already-settled question as an open problem, a discrepancy between one computational claim and what its verifier asserts, and stale provenance wording. These require edits but do not invalidate the main results.

References below use line numbers of `paper.md`, version 2, dated 2026-12-16. **CORRECT—computer-assisted** means that the mathematical reduction and relevant verifier were audited; it does not imply that I reran the entire computation. Fresh computations are identified separately.

## 1. Verdicts per claim

| Claim | Lines | Verdict | Assessment |
|---|---:|---|---|
| Theorem 1.1(a): automorphisms and faithfulness at mass \(\ge6\) | 39–40, 337 | **CORRECT—computer-assisted** | Follows from Theorem 7.2 and Proposition 2.3. |
| Theorem 1.1(b): five small exceptions and their groups | 41–51, 337 | **CORRECT—computer-assisted** | The finite verifier tests the required group orders and involutions. The displayed exceptional swaps are correct by hand. |
| Theorem 1.2: reconstruction | 53, 339 | **CORRECT—computer-assisted** | Different masses are separated by rank; the base and induction handle equal masses. |
| Corollary 1.3: one-colour rigidity | 55, 341 | **CORRECT—computer-assisted** | Its induction closes using only the one-colour base, Theorem 5.2, and the one-colour restriction of Theorem 4.2. |
| Corollary 1.4: factorization-poset formulation | 57, 343 | **CORRECT** | The prime-exponent translation preserves refinement and the colour action. |
| Proposition 1.5: self-duality and rank symmetry | 63–65 | **CORRECT** | I independently checked the atom–coatom inequality underlying the cited argument; see below. |
| Proposition 2.1: grading and binary merges | 81–83 | **CORRECT** | A strict refinement with a block-count difference exceeding one admits an intermediate binary merge. |
| Proposition 2.2(a): atoms | 85–86 | **CORRECT** | Different unordered colour pairs, including permitted repetitions, give different atoms. |
| Proposition 2.2(b): split count | 87–94 | **CORRECT** | Complementation pairs proper subvectors; the only possible fixed point is \(v/2\). |
| Proposition 2.2(c): distinct singleton coatoms | 95 | **CORRECT** | The only collision between distinct colours occurs at \((1,1)\), of mass two. |
| Proposition 2.3: faithfulness | 97–99 | **CORRECT** | The action on distinct singleton coatoms detects every moved colour for mass \(\ge3\). |
| Proposition 2.4: one atom | 101–103 | **CORRECT** | The excluded two-colour solution is exactly \((1,1)\). |
| Lemma 3.1(a), (b): singleton interval | 109–114 | **CORRECT** | Deleting one singleton is well-defined and reflects refinement, including repeated copies. |
| Lemma 3.1(c): intersection | 112–114 | **CORRECT** | The mass-three boundary works; distinctness of the smaller singleton coatoms is not asserted here. |
| Lemma 3.2: determination from singleton-containing elements | 116–118 | **CORRECT** | The minimum-block argument gives a strict inequality in opposite directions unless the partitions coincide. |
| Corollary 3.3 | 120–124 | **CORRECT** | Pointwise fixation of \(W\), together with rank preservation, supplies precisely Lemma 3.2’s hypotheses. |
| Lemma 4.1: \((C')\Rightarrow(C)\) and isomorphism invariance | 130–135 | **CORRECT** | The characterization quantifies over all shapes of the required mass. |
| Theorem 4.2, Step 1 | 137–139 | **CORRECT** | Equality of deletion shapes implies equality of deleted multiplicities via sums of squares. |
| Theorem 4.2, Step 2 | 141 | **CORRECT** | Intersections fix every remaining colour; loss of a colour of multiplicity one causes no gap. |
| Theorem 4.2, Step 3 | 143 | **CORRECT** | The fixed intervals cover \(W\), so Corollary 3.3 applies. |
| Lemma 4.3: recovery from deletions | 145–153 | **CORRECT** | \(T_v=(d-1)m_v+m_{v+1}\); repeated deletion shapes must, and do, retain multiplicity. |
| Theorem 4.4: reconstruction reduction | 155–157 | **CORRECT** | Uses only \(H2(N-1)\) and \((C')(N)\). |
| One-colour reduction to (5.1) | 163–175 | **CORRECT** | The interval has exactly one atom, excluding every multicolour comparison shape of mass \(n-1\ge3\). |
| Fact 5.1: \(p_3\) formula and error bound | 177–179 | **CORRECT** | The recurrence, initial values, and four residue-class errors are correct. |
| Section 5.1: \(X>Y\) | 185–205 | **CORRECT** | Disjointness, injectivity, the lower bound, and endpoint inequalities all hold. |
| Section 5.2: \(X<Y\) | 209–215 | **CORRECT** | An upper bound suffices; uniqueness of the two-pair decomposition is unnecessary. |
| Section 5.3 and Table 5.1 | 219–241 | **CORRECT—independently recomputed** | All nine equality pairs and every element and invariant in all six rows agree. |
| Theorem 5.2 | 181, 243 | **CORRECT—computer-assisted** | The analytic and finite ranges cover all stated cases. |
| Remark 5.3: small genuine isomorphisms | 245 | **CORRECT** | The intervals for \((4,2)\) and \((5,2)\) are respectively a three-element chain and a four-element diamond. |
| Definition 6.1 and Lemma 6.2 | 251–261 | **CORRECT** | Two upper covers occur exactly for \(\{x,x,z\}\), \(z\ne x\); at most three repeated blocks can contribute below a fixed coatom. |
| Hand counts in Section 6.1 | 263 | **CORRECT** | The repeated-block lists and their incidences give the displayed totals and \(D\)-multisets. |
| Lemma 6.3(a): existence | 267–275 | **CORRECT** | The sole exceptional orientation is \((3e_i,2e_i)\), necessarily in shape \((5)\). |
| Lemma 6.3(a): lower bound | 277 | **CORRECT** | All ways a crossed merge can remain in the interval are accounted for. At most three splits are discarded. |
| Lemma 6.3(b): equal blocks | 271, 279 | **CORRECT** | A crossed merge can contribute only for the excluded identical split. |
| Theorem 6.4 | 283–290 | **CORRECT** | Orienting the pair so that \(s(\beta)\ge7\) excludes the existence exception. |
| Residual classification: 22 shapes, mass \(\le26\), at most six colours | 294–300 | **CORRECT** | The product bounds and support-overlap description are exhaustive. |
| Proposition 6.5 | 302–310 | **CORRECT—computer-assisted** | Full enumeration audited; the mass-nine and mass-ten portions independently recomputed. |
| Corollary 6.6 | 312–314 | **CORRECT—computer-assisted** | Explicitly covers both residual branches, \(\max D\ge4\) and \(\max D\le3\). |
| Proposition 7.1(a), (b) | 322–329 | **CORRECT—computer-assisted** | The verifier tests all 29 base shapes, all required group comparisons, and the rank-vector collisions. Not rerun here. |
| Theorem 7.2: simultaneous induction | 333–335 | **CORRECT—computer-assisted** | No circular dependency and no use of \(H1(5)\) or \(H2(5)\). |
| Section 8.2: exact enumeration and upper bound | 368–370 | **CORRECT** | Refinement pruning preserves every automorphism; the stabilizer-chain product is a valid upper bound. |
| Remark 7.3: direct group confirmations | 347 | **CORRECT as group-order claims; verification GAP for “already discrete”** | Part (6) checks an upper bound of one, not initial discreteness. |
| Section 9: illustrative failures of simpler methods | 383–385 | **CORRECT** | The twin example and the family \((m,1)\), \(m\ge4\), have the stated properties. |
| Section 10, problem 3 | 391 | **WRONG as an open-problem designation** | Sections 5.1–5.3 already prove that only finitely many such pairs exist and identify them. |

## 2. Errors and gaps requiring edits

### 1. Section 10 asks a question already answered by the paper

**Location:** line 391.

**Exact sentence:**

> Are there infinitely many $(n,a)$ with $[\hat0,\lbrace a,n-a\rbrace]$ and $V_{(n-1)}$ having equal rank vectors?

**Verdict:** **WRONG as an unresolved question**, under the intended non-singleton restriction \(2\le a\le n/2\).

For \(n\ge27\), Sections 5.1 and 5.2 give unequal entries at rank \(n-4\). For \(13\le n\le26\), the finite computation gives the same conclusion. Among the nine remaining pairs with \(n\ge6\), three have unequal coatom counts and exactly the six pairs in Table 5.1 have equal rank vectors. Thus the answer is already proved to be no.

If \(a=1\) were allowed, there would instead be a trivial infinite family by Lemma 3.1. The intended domain should therefore be explicit.

**Proposed replacement sentence:**

> For $n\ge6$ and $2\le a\le n/2$, the interval $[\hat0,\lbrace a,n-a\rbrace]$ and $V_{(n-1)}$ have equal rank vectors exactly for $(n,a)\in\lbrace(7,2),(7,3),(8,3),(9,4),(10,3),(12,5)\rbrace$, by Sections 5.1–5.3.

Move this statement out of the open-problem list. If the range is extended to \(n\ge4\), add the genuine isomorphisms \((4,2)\) and \((5,2)\).

### 2. The direct one-colour verifier does not assert initial discreteness

**Location:** line 347; `check_onecolour.py`, lines 183–190.

**Exact sentence:**

> For one colour, the refined rank colouring of $V_{(n)}$ is already discrete, hence $\operatorname{Aut}(V_{(n)})=1$, for $6\le n\le30$ (`check_onecolour` part (6)); the source referee [ANS-243] found the same for $6\le n\le46$.

**Verdict:** **GAP in verification coverage**, not a gap in rigidity.

The code obtains `ub, lev = aut_upper_bound(...)`, but asserts only `ub == 1`. It neither asserts nor records `lev == 0`. A graph can have a nondiscrete initial refined colouring yet receive upper bound one after individualization. Consequently the implemented test proves rigidity but does not specifically test “already discrete.”

I did not recompute this additional range, as the request limits fresh computations to other items.

**Proposed replacement sentence:**

> For one colour, the upper bound of Section 8.2 equals one for $6\le n\le30$, proving $\operatorname{Aut}(V_{(n)})=1$ (`check_onecolour` part (6)); the source referee [ANS-243] reported discreteness of the refined rank colouring for $6\le n\le46$.

Alternatively, retain the original claim after adding and successfully running an explicit initial-discreteness assertion. Neither repair changes a premise of the main proof.

### 3. The provenance paragraph retains an obsolete “checked by no referee” claim

**Location:** line 408.

**Exact sentence:**

> Added in this manuscript (checked by no referee): the inductive proof of Fact 5.1 via $p_3(m)-p_3(m-6)=m-3$; the observation that the exception of Lemma 6.3(a) occurs only in $V_{(5)}$; the use of Proposition 2.4 to reduce (C′) for one colour to (5.1) (stated in ANS-244 §3 without the mass condition); the light upper-bound method of Section 8.2 for masses 7–9; and the presentation of H1 and H2 as one simultaneous induction.

**Verdict:** **WRONG as a current provenance statement.**

ANS-249 explicitly examines these additions. In particular, its Sections 2.1–2.4 examine the exception, \(p_3\), the reduction, and the induction; its verifier audit discusses the upper-bound method. This sentence was already stale in version 2, independently of the present review.

**Proposed replacement sentence:**

> Additions in this manuscript include the recurrence proof of Fact 5.1, localization of the Lemma 6.3(a) exception to $V_{(5)}$, the explicit use of Proposition 2.4 in the one-colour reduction, the upper-bound method of Section 8.2, and the simultaneous induction; these additions have now been examined in the AI referee reports [ANS-249] and [ANS-250], without human verification.

Related maintenance:

- `inconsistencies.md`, line 38, still says that the consolidated manuscript has not been refereed; this was already obsolete after ANS-249.
- Its opening “not refereed” description should likewise be updated.
- After incorporating this report, the front matter and README should record a cross-family AI review while retaining the explicit statement that no human has checked the work.

### 4. The verification-premise table understates a range by three pairs

**Location:** line 359.

**Exact table row:**

> | coatom counts for $(6,2),(6,3),(8,4)$; Table 5.1 | Theorem 5.2, Section 5.3 | six pairs (hand-checkable) | `check_onecolour` (3), (4) |

**Verdict:** **WRONG range description**, with no missing computation.

The row includes three coatom-count comparisons and six further certificates: nine distinct pairs.

**Proposed replacement row:**

> | coatom counts for $(6,2),(6,3),(8,4)$; Table 5.1 | Theorem 5.2, Section 5.3 | nine pairs: three coatom-count comparisons and six hand-checkable certificates | `check_onecolour` (3), (4) |

## 3. Detailed proof and boundary audit

### 3.1. Small masses, one atom, and singleton intervals

**Proved.** The equation
\[
\binom d2+a=1
\]
has only the possibilities \(d=1,a=1\) and \(d=2,a=0\). The second is precisely \((1,1)\), of mass two. Proposition 2.4 therefore has the correct mass restriction.

For the interval below \(\{a,n-a\}\), \(a\ge2\), the unique ambient atom belongs to the interval: merge two singletons inside the block of size \(a\), leaving the other blocks singleton. Since the interval is a down-set, it has no additional atoms. Hence every possible comparison \(V_\mu\), not merely the one-colour comparison, is addressed.

At mass two, Lemma 3.1(a), (b) still works:

- For \((2)\), its singleton coatom is the bottom element.
- For \((1,1)\), both colour-indexed singleton coatoms are that same bottom element.
- Removing the specified singleton gives a one-element poset.

At mass three, Lemma 3.1(c) is valid even when the smaller shape is \((1,1)\) and its two singleton coatoms coincide. The lemma asserts equality of intervals, not distinctness of those smaller coatoms. Theorem 4.2 uses distinctness only at smaller mass at least six.

**Small exceptional automorphisms, checked by hand.**

- \(V_{(2,1)}\) is a four-element diamond, giving the displayed atom swap.
- In \(V_{(3,1)}\), the displayed two rank-two elements have identical lower covers and the same upper cover; the third rank-two element is distinguished.
- In \(V_{(4)}\), \(1+3\) and \(2+2\) are twins.
- In \(V_{(5)}\), the two rank-two elements and the two rank-three elements are independently interchangeable; all remaining ranks are singletons. Thus the group is exactly \(S_2\times S_2\).
- In \(V_{(1,1)}\), the colour swap fixes both elements.

For Remark 5.3, the interval below \(2+2\) in \(V_{(4)}\) is
\[
1+1+1+1<1+1+2<2+2,
\]
and the interval below \(2+3\) in \(V_{(5)}\) consists of
\[
1^5,\quad 2+1^3,\quad 2+2+1,\quad 3+1+1,\quad 2+3.
\]
The first is \(V_{(3)}\); the second has the same order as \(V_{(4)}\). In particular, the lower bound \(n\ge6\) in Theorem 5.2 cannot simply be removed.

### 3.2. Lemma 3.2 and every arrow in Theorem 4.2

**Proved.** In Lemma 3.2, splitting a smallest block \(B_0\) into singletons leaves \(k-1\) nonsingleton blocks. Any grouping into \(k\) target blocks therefore has a group containing none of those \(k-1\) blocks.

If its singleton-only groups do not reconstruct \(B_0\) as a single group using all its singletons, at least one target block has mass strictly below \(|B_0|\). If they do reconstruct it, every remaining group contains exactly one unchanged block and no singleton, giving the original partition. Thus distinct partitions would force both
\[
m(\pi')<m(\pi)\quad\text{and}\quad m(\pi)<m(\pi'),
\]
which is impossible. The equal-rank assumption is essential and is used correctly.

The reduction theorem has the following valid chain:

1. Preserving singleton coatoms gives a permutation \(i\mapsto\pi(i)\), because those coatoms are distinct.
2. The corresponding lower intervals are isomorphic.
3. Lemma 3.1 identifies them with the deletion posets.
4. \(H2(N-1)\) identifies their shapes.
5. Deleting from a part \(u\) changes the sum of squares by \(2u-1\); therefore \(\lambda_i=\lambda_{\pi(i)}\).
6. Composing with the inverse colour permutation fixes every singleton coatom.
7. Restriction to a singleton interval, followed by \(H1(N-1)\), gives a colour permutation of the deletion vector.
8. Intersections with the other singleton intervals fix every colour \(j\ne i\).
9. If \(\lambda_i=1\), those are all remaining colours. If \(\lambda_i>1\), a permutation fixing all other colours must fix \(i\) too.
10. Every singleton interval is fixed pointwise; their union is \(W\); Corollary 3.3 fixes the rest.

Coincident deletion shapes cause no failure. For example, deleting either part of \((2,2)\) gives \((2,1)\), but the sum-of-squares argument needs only equality of the deleted multiplicities. Reconstruction uses the **multiset** of deletion shapes, so their multiplicities are retained.

### 3.3. Fact 5.1 and the one-colour inequalities

**Proved.** For \(m\ge6\), separating the least part into the cases \(1\), \(2\), and at least \(3\) gives
\[
p_3(m)-p_3(m-6)
=\left\lfloor\frac{m-1}{2}\right\rfloor+
 \left\lfloor\frac{m-2}{2}\right\rfloor-1
=m-3.
\]
The subtraction-of-two bijection preserves positivity and ordering. The six initial values are \(0,0,0,1,1,2\). The floor formula satisfies the same recurrence. Its errors relative to \(m^2/12\) are exactly
\[
0,\quad-\frac1{12},\quad-\frac13,\quad\frac14.
\]

For Section 5.1:

- The three families are disjoint for the reasons stated.
- Alternative pairings of four positions cannot change the two-part multiset of sum \(a\) when the two prescribed sums differ.
- Removing the possibilities \(s=a\) and \(s=n-2a\) discards at most two values of \(s\); an upper bound on discarded values is sufficient.
- The expansion gives exactly
  \[
  12(L-Y)\ge a(n-a)-12a-n+2.
  \]
- Both endpoint arguments are valid, including \(n=27\), where the lower endpoint value is \(1\).

For Section 5.2, the displayed strict inequality is equivalent to
\[
3n^2-28n-56>0.
\]
It equals \(40\) at \(n=12\) and increases thereafter. Possible nonuniqueness of a representation as two pairs does not matter because only an upper bound is used.

### 3.4. The existence exception and crossed merges

**Proved.** If \(s(\alpha)\ge2\), at most one split contains \(\beta\), so an admissible split exists. If \(s(\alpha)=1\), the possible shapes are exactly
\[
(2),\quad(1,1),\quad(3).
\]

The mass-two cases split into singleton blocks, neither equal to a block \(\beta\) of mass at least two. For \(\alpha=3e_i\), the unique split is \(\{e_i,2e_i\}\); it fails precisely when \(\beta=2e_i\).

Because \(\alpha+\beta=\lambda\), this forces \(\lambda=5e_i\). No additional colour can be present: every coordinate outside \(i\) is zero in both coatom blocks. The opposite orientation \((2e_i,3e_i)\) is admissible.

For the lower bound, the excluded split parts
\[
\alpha_1,\quad\alpha_2,\quad\alpha
\]
cover every way a crossed merge can introduce an \(\alpha\)- or \(\beta\)-block. Each excluded value occurs in at most one unordered split of \(\beta\). The two intended upper covers are distinct because \(\alpha\ne\beta\) and neither proper part of \(\alpha\) equals \(\alpha\).

When \(\alpha=\beta\), the separate proof is necessary and correct. A crossed sum equal to \(\alpha\) forces the second split to equal the chosen first split. For \(s(\alpha)=1\), the lower bound is zero; the proof does not assert that a second split exists.

### 3.5. Completeness of the residue and Corollary 6.6

**Proved.** The split formula can also be written
\[
s(v)=\left\lfloor\frac{P(v)-1}{2}\right\rfloor.
\]
Indeed, \(P(v)\) is odd exactly when all coordinates of \(v\) are even. Thus the two product thresholds in Section 6.3 are correct.

The 22 shapes comprise 12 one-colour, eight two-colour, and two three-colour shapes. Since
\[
P(v)=\prod_i(1+v_i)\ge1+|v|,
\]
each block has mass at most 13. Two such supports have at most six colours. An injective partial matching of their supports describes every possible overlap; repeated coordinate values cause duplicate representations, not omitted cases.

As a hand check on the distinction between total and multicolour pairs, the one-colour residue has
\[
\binom{12}{2}+8=74
\]
pairs: distinct block sizes from \(2,\ldots,13\), and equal sizes \(2,\ldots,9\). This agrees with \(778-704\).

Corollary 6.6 correctly handles all three alternatives:

1. Theorem 6.4 applies.
2. The pair is residual but has some coatom with \(D\ge4\), excluding every \(V_\nu\) by Lemma 6.2.
3. The pair is residual with all \(D\le3\); for mass at least seven, Proposition 6.5 separates it from **every** shape of mass \(N-1\) by rank vectors.

There is no assumption here that a residual pair must survive the \(D\)-test.

### 3.6. Simultaneous induction and its base

The dependency structure is:

| Conclusion at mass \(N\ge7\) | Required inputs |
|---|---|
| \((C')(N)\) | Sections 5–6 and their finite computations; no induction hypothesis |
| \(H2(N)\) | \((C')(N)\), \(H2(N-1)\), Theorem 4.4 |
| \((C)(N)\) | \((C')(N)\), Lemma 4.1 |
| \(H1(N)\) | \((C)(N)\), \(H1(N-1)\), \(H2(N-1)\), Theorem 4.2 |
| Faithful action | Proposition 2.3 |

In particular, \(H1(N)\) does **not** depend on \(H2(N)\).

The base supplies both hypotheses for all 11 shapes of mass six. No reduction from mass six to mass five is attempted, and no \((C')\) assertion at mass six is needed. The small exceptional automorphisms therefore do not undermine the induction.

### 3.7. Proposition 1.5

**Proved independently.** Write \(A=\binom d2+a\) for the atom count and \(S=\lfloor(P-1)/2\rfloor\) for the coatom count.

- For \(d=1\), mass at least four gives \(S=\lfloor N/2\rfloor>1=A\).
- For \(d=2\), shapes \((m,1)\) with \(m\ge3\) have \(S=m>2=A\); if both parts are at least two, \(S\ge4>3=A\).
- For \(d\ge3\),
  \[
  P\ge2^{d-a}3^a\ge2^d+a2^{d-1}.
  \]
  At \(d=3\), mass at least four forces \(a\ge1\), giving \(S\ge3+2a>3+a=A\). At \(d\ge4\), already \(2^{d-1}-1>\binom d2\), and the additional term preserves strictness.

Thus rank symmetry fails at every mass at least four. At mass at most three, the poset has rank at most two and is self-dual. This verifies the cited proposition without relying on the source reports.

## 4. Audit of every bundled verification script

| Script or component | What it actually tests | Coverage assessment |
|---|---|---|
| `common.py`: shape and partition enumeration | Integer shapes; multiset partitions; fixed-block-count partitions; binary merges | Exhaustive recursions. Nonzero blocks and canonical block ordering are enforced. |
| `common.py`: Hasse construction | All elements reached from the singleton partition by binary merges | Complete by Proposition 2.1. Duplicate merge outcomes are removed. |
| `common.py`: exact automorphisms | Individualization/refinement search; edge checks at discrete leaves | Correct. Every true automorphism survives trace pruning, and each appears on a unique branch. |
| `common.py`: automorphism upper bound | Products of candidate orbit sizes along one stabilizer chain | Correct upper bound, not generally an exact enumeration. The final discrete colouring has trivial stabilizer. |
| `check_base.py` | All 29 shapes of masses 1–6; automorphism enumeration versus upper bound; colour-group images; five exceptions; involutions; rank-vector collisions | Tests the full base premises. Moved-element lists are emitted rather than compared against a hard-coded transcription of the manuscript table. |
| `check_lemmas.py` (1) | Singleton insertion bijection and cover equivalence for masses 2–7; distinct singleton coatoms for mass \(\ge3\) | Directly tests Lemma 3.1(a), (b). It does not separately test the intersection identity in (c); that identity is proved in the paper. |
| `check_lemmas.py` (2) | Injectivity of \((r(\pi),L(\pi))\) on singleton-free elements through mass eight | Tests the actual assertion of Lemma 3.2, including all eligible elements. |
| `check_lemmas.py` (3), (4) | Deletion recovery through mass 30; the indicated colour-generator actions through mass eight; the \((1,1)\) exception | Appropriate finite sanity checks. These are not premises of the infinite proofs. |
| `check_onecolour.py` (1) | \(p_3\) formula for \(0\le m\le600\) | Direct enumeration, not comparison of two copies of the formula. |
| `check_onecolour.py` (2) | Every \(6\le n\le26,\ 2\le a\le n/2\) | Tests all 142 pairs and asserts the exact nine-pair list. |
| `check_onecolour.py` (3), (4) | Three coatom-count comparisons; six certificate invariant multisets; agreement of lower-cover counts with the formula; equality of the six rank vectors | Tests the required finite separations. Element lists are generated and printed; the invariant multisets are asserted. |
| `check_onecolour.py` (5) | Inequalities through \(n=300\); exact four-part comparisons through \(n=80\) | Covers its stated finite sanity-check ranges. |
| `check_onecolour.py` (6) | Upper bounds \(2,4\) at \(n=4,5\), and \(1\) for \(6\le n\le30\) | Proves the reported rigidity computationally; does not assert initial discreteness. |
| `check_D.py` (1) | Combinatorial \(D\) versus Hasse-diagram \(D\) on every coatom interval at masses 2–8, and on the ambient posets | Tests all such intervals, including singleton coatoms; the recorded total is 1,340. |
| `check_D.py` (2) | \(D\le3\) for all shapes through mass twelve; the three displayed hand-count examples | Covers the advertised range. |
| `check_D.py` (3) | Lower bounds for every admissible split in both orientations through mass ten | Correctly tests the conditional bounds, but alone would not test existence. |
| `check_D.py` (4) | Existence for both unequal-block orientations through mass twelve, including exact equivalence between failure and the exceptional orientation | **Directly tests existence.** The earlier “eligible cases only” defect is repaired. |
| `check_residual.py` (1) | Regeneration of the 22 shapes and finite checks of the split thresholds | Complete for the relevant product bounds: \(P(v)\le14\) implies mass \(\le13\). |
| `check_residual.py` (2) | All ordered shape pairs and injective partial support matchings, followed by colour/block canonicalization; \(D\) for every multicolour residual orbit | Exhaustive for the complement of Theorem 6.4. Equal-block cases are excluded only at the correct threshold. |
| `check_residual.py` (3) | Rank vectors of all 25 survivors versus every shape of mass \(N-1\); singleton positive controls | Does not restrict comparisons to deletion shapes or one-colour shapes. Dictionary collisions among target vectors cannot hide a match. |
| `check_residual.py` (4) | Every multicolour non-singleton coatom at masses 7–9, without quotienting colour permutations | An appropriate additional cross-check. It does not claim to cover mass ten. |
| `check_aut_direct.py` | Every shape of masses 7–9; colour generators checked on edges and all singleton coatoms; upper bound compared with \(|G_\lambda|\) | Supports the direct automorphism claim for all 67 shapes. |
| `check_audit.py` | Specified path/email patterns, initial docstrings, and folder size | A limited hygiene check, not a mathematical or general privacy certification; its own pattern-containing source is exempted. |
| `run_all.py` | Sequential execution, return-code aggregation, timing and memory reporting | Suitable runner. Resource targets are reported, not enforced as hard limits. It writes the summary file, so I did not execute it in the read-only source folder. |

The full computational premises are genuinely tested by the supplied code. The important distinction is that the bound test in `check_D` (3) is supplemented by the separate existence test in (4).

## 5. Independent recomputation results

The new standard-library program is `independent_checks.py`; its saved output is `independent_results.json`, both in the designated working folder. It imports no manuscript or source-report code.

For multicolour intervals, I used a different construction: repeatedly **split** blocks starting at the interval top. The three-block level gives all coatoms of the interval. Splitting those elements produces the four-block level and its complete upper-incidence relation. Thus \(D\) is counted directly without the manuscript’s union-of-two-partitions implementation.

### 5.1. All nine pairs with \(X=Y\)

**Numerical result:** all 142 pairs in the requested range were examined.

| \((n,a)\) | \(X(n,a)=Y(n)\) |
|---|---:|
| \((6,2)\) | 2 |
| \((6,3)\) | 2 |
| \((7,2)\) | 3 |
| \((7,3)\) | 3 |
| \((8,3)\) | 4 |
| \((8,4)\) | 4 |
| \((9,4)\) | 5 |
| \((10,3)\) | 7 |
| \((12,5)\) | 10 |

There were no other equality pairs for \(6\le n\le26\).

### 5.2. Table 5.1

**Numerical result:** every element list agrees with the printed table. The following invariants are in the printed element order, not sorted order.

| Pair | Rank | Interval invariants | Target invariants |
|---|---:|---|---|
| \((7,2)\) | 4 | \(2,3,2\) | \(2,3,1\) |
| \((7,3)\) | 3 | \((2,1),(2,3),(1,2)\) | \((2,2),(2,3),(1,1)\) |
| \((8,3)\) | 5 | \(3,3,2\) | \(3,3,3\) |
| \((9,4)\) | 5 | \(3,3,3,2,2\) | \(3,3,3,3,2\) |
| \((10,3)\) | 7 | \(4,4,4,3\) | \(4,4,4,4\) |
| \((12,5)\) | 9 | \(5,5,5,3,5\) | \(5,5,5,5,5\) |

All six pairs have equal full rank vectors, as asserted.

For a hand recount of the only row requiring upper covers, the three interval elements at \((7,3)\) have upper-cover sets
\[
\begin{aligned}
1114&:\ \{124\},\\
1123&:\ \{133,223,124\},\\
1222&:\ \{223,124\}.
\end{aligned}
\]
The corresponding target elements have upper-cover sets
\[
114:\{24,15\},\qquad
123:\{33,24,15\},\qquad
222:\{24\}.
\]
Their lower-cover counts are respectively \(2,2,1\) on both sides. This confirms exactly the printed \((\ell,u)\) separation.

### 5.3. Multicolour residue at masses 9 and 10

Candidate pairs were obtained directly by splitting every ambient shape of the specified mass, then quotienting by colour permutations and exchange of the two blocks. I did not use the author’s 22-shape overlap generator.

| Quantity | Mass 9 | Mass 10 |
|---|---:|---:|
| All multicolour non-singleton coatoms before quotienting | 1,649 | 3,862 |
| Residual coatoms before quotienting | 118 | 101 |
| Residual orbits | 83 | 79 |
| Residual orbits with \(\max D\le3\) | **4** | **1** |
| Comparison shapes of mass \(N-1\) | 22 | 30 |
| Surviving rank-vector matches | **0** | **0** |

Only the residual candidates were subjected to the independent \(D\)-calculation; I did not numerically retest Theorem 6.4 on the discarded candidates.

The surviving intervals are exactly:

| \(N\) | \(\lambda\) | \(\{\alpha,\beta\}\) | Sorted \(D\)-values | Rank vector from bottom upward |
|---:|---|---|---|---|
| 9 | \((6,3)\) | \(\{(0,3),(6,0)\}\) | \(1,2,2,3\) | \(1,2,4,6,8,7,4,1\) |
| 9 | \((7,1,1)\) | \(\{(0,1,1),(7,0,0)\}\) | \(3,3,3,3\) | \(1,2,3,5,7,7,4,1\) |
| 9 | \((7,2)\) | \(\{(0,2),(7,0)\}\) | \(3,3,3,3\) | \(1,2,3,5,7,7,4,1\) |
| 9 | \((8,1)\) | \(\{(1,1),(7,0)\}\) | \(3,3,3,3\) | \(1,2,3,5,7,7,4,1\) |
| 10 | \((7,3)\) | \(\{(0,3),(7,0)\}\) | \(3,3,3,3\) | \(1,2,4,6,9,10,8,4,1\) |

Every row was compared with every target shape of the required mass.

There is also a short **proved** separation for these five intervals once their atom and coatom counts are established. Each has two atoms and four coatoms. A shape of mass at least three with exactly two atoms must have two colours and exactly one multiplicity exceeding one, hence be \((M-1,1)\). At target masses eight and nine, these shapes have seven and eight coatoms respectively, not four. This observation removes the need for full rank-vector comparisons for these five survivors, although those comparisons were performed.

The combined independent computation reported approximately **0.495 seconds** and **43,204,608 bytes** peak resident memory, below the requested limits. The priority adjustment was refused, but the command continued and the computation completed; no permission workaround was attempted.

## 6. Front matter and provenance

The front matter and README adequately disclose:

- AI authorship and AI refereeing;
- the absence of human verification;
- the distinction between same-family and cross-family review;
- the previously missed false existence claim;
- bounded literature searches rather than established novelty;
- failure to obtain Ziegler’s full text;
- the unverified citation passage concerning \(\operatorname{Aut}(\Pi_n)\).

Those disclosures should remain. The current mathematical argument does not rely on either the unopened Ziegler paper or the unverified partition-lattice citation.

The present exceptions are the stale provenance wording identified above. The assertion that no cross-family referee had read the consolidated manuscript was appropriate before this review and should now be updated.

I formed my mathematical assessment and completed the independent computations before reading ANS-249. Afterward, I compared its conclusions with mine. I agree with its main mathematical verdict; its report does not identify the already-resolved “open problem” or the initial-discreteness verification discrepancy.

## 7. What I did not check

- I did **not** rerun `verify/run_all.py` or any author verification script.
- I did **not** independently recompute the mass-six automorphism base, the full 778/704/74/25 enumeration, or the mass-seven and mass-eight residual counts in this task. I audited the implementing code and read the recorded output.
- I did **not** rerun direct automorphism computations at masses 7–9, one-colour computations through 30 or 46, or the wider source computations quoted through mass 14 and \(n=150\).
- I did **not** rerun the full finite sanity-check ranges for Lemmas 3.1, 3.2, 6.2, or 6.3.
- I did **not** obtain Ziegler’s paper, verify the JAC citation passage, or conduct a new literature or novelty search. No novelty claim is made here.
- This was not a proof-blind review: the manuscript proofs and verifier were read before all independent derivations and implementation work were completed. The fresh program is an independent implementation from the definitions, but that is a narrower independence claim than a blind reconstruction.
- No Lean verification was attempted.
- No source, review, or publication file was modified; no outward write was made.