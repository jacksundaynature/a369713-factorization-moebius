# ANS-385 — Referee report on `moveW.md`

**Verdict: Proposition W.1 and its proof are CORRECT.** Its added source-side exclusivity assumption excludes the 15/17 counterexample from ANS-383. Under the stated design, that assumption is **strictly weaker than (D4)**, so W.1 gives a stronger minimality statement than the repair in ANS-383.

Section 1 correctly preserves V.1 and V.2 using the completed Step 1. Its additional diagram-isomorphism assumption is sufficient but redundant when **all defining conditions** of the extended moves are retained. The exclusion of (R+) also survives.

The frozen file reviewed has SHA-256:

```text
36e7193f63aac3b3c7b408bd830ce07a7b5562ff6ad49db18d5681c54f4f61be
```

All `W` line references below concern the version of the working note `moveW.md` that was submitted for this review (not included; its results are now in Section 38 of [`moves.md`](../papers/general-intervals/moves.md): W.1 is Proposition 38.7, and Section 1 is in 38.3 and 38.6); `V` references concern the note `moveV.md` that was submitted for ANS-383.

## 1. Findings by location

| Location | Verdict |
|---|---|
| W, lines 9–12: dependencies of completed Step 1 | **CORRECT** |
| W, line 14: correction to the class count in V.1(2) | **CORRECT** |
| W, line 16: exclusion of (R+) | **CORRECT**, with the full defining conditions retained |
| W, line 20: diagnosis of the “all copies” inference | **CORRECT**; the original inference is **WRONG** |
| W, line 22: missing possibility \(pp\in R'_0\) | **CORRECT** diagnosis of a **GAP** |
| W, line 24: missing unit exclusivity | **CORRECT** diagnosis of a **GAP** |
| W, lines 28–30: strengthened hypothesis and W.1 | **CORRECT** |
| W, line 32: exclusivity and disjoint partners | **CORRECT** |
| W, line 34: no expanded class in \(R_0\) | **CORRECT** |
| W, lines 36–38: exclusion of \(pp\in R'_0\) | **CORRECT** |
| W, lines 40–49: seven classes and an eighth | **CORRECT**, including the stated value-coincidence cases |
| W, line 51: cardinality bounds | **CORRECT** |
| W, lines 55–57: scope and computation limits | **CORRECT**, with the wording and computational qualifications below |

No mathematical gap remains in W.1. The following arguments make its implicit dependencies explicit.

## 2. Proposition W.1

Write
\[
g=u^3v,\qquad h=x^4y,\qquad
\mathcal X=\{u^3,u^3v\},\qquad
U'=\{X^2,X^3Y\}.
\]
Here \(\mathcal X\) denotes the expansion set, while \(X\) denotes the target value.

### 2.1. Exclusivity and the size difference

**CORRECT — W, lines 32–34.**

The assumptions give
\[
g\in R_1,\quad g\notin R_0,\qquad
h\in R_0,\quad h\notin R_1.
\]

By (A), \(R_1\) contains exactly one expanded class, namely \(g\). Its other classes contain \(u\) at most once, so none is \(u^3\) or another copy of \(g\).

The rewritten \(R_1\) contains no source unit: \(h\notin R_1\), and no expansion produces a five-element member. Consequently its target \(R'_1\) contains no \(U'\). By (U1), no class of \(R'_1\) overlaps either member of \(U'\).

For a precise counting justification, put
\[
a=|y_A|,\qquad b=|y_B|.
\]
Mapping \(R_1\) increases its number of classes by exactly one: \(g\) becomes two classes, and no unit is exchanged. Thus \(b=a+1\).

If \(R_0\) has \(t\) expanded classes, its image has \(a+t+1\) classes: the expansions contribute \(t\), and replacing \(h\) by \(U'\) contributes one. Hence
\[
a+t+1=b=a+1,
\]
so \(t=0\).

Finally, rank preservation gives
\[
|W_B|-b=|W_A|-a,
\]
and therefore
\[
|W_B|=|W_A|+1.
\]

This proves both assertions used at W, line 34 without assuming that all copies of the target value \(X\) belong to \(U'\).

### 2.2. Disjoint partners

**CORRECT — W, line 32, referring to V, line 52.**

Let \(E\in U'\), and let \(F\in R'_1\) have the same sum. Suppose \(E\) and \(F\) share an element \(t\).

Replace \(F\) by \(F-t\) in \(R'_1\), and \(E\) by \(E-t\) in \(R'_0\), dropping singleton members from the resulting families. These are equivalent nonrealization families: both represent the output obtained by replacing \(\sigma(E)\) with \(\sigma(E)-t,t\).

The first family has empty restriction to \(U'\), by (U1) and exclusivity. The second has restriction either
\[
\{X^3Y\}
\quad\text{or}\quad
\{X^2,X^3Y-t\}.
\]
Each is nonempty and different from \(U'\). This contradicts (U2).

Thus the partners of \(X^2\) and \(X^3Y\) in \(R'_1\) are disjoint from their respective unit classes.

### 2.3. Excluding \(pp\in R'_0\)

**CORRECT — W, lines 36–38.**

Suppose \(pp\in R'_0\). Since \(R_0\) contains no expanded class and \(pp=\psi(uu)\) is a kernel group, \(uu\) is a class of \(R_0\).

There is therefore a class \(F_0\in R_1\) with
\[
\sigma(F_0)=2u.
\]
It differs from \(g\), whose sum is \(3u+v>2u\). Condition (A) implies that \(F_0\) contains \(u\) at most once.

The exchange
\[
R^*=R_1-\{u^3v,F_0\}
       +\{u^2,F_0+u+v\}
\]
preserves content and class sums. In particular,
\[
\sigma(F_0+u+v)=3u+v.
\]
Thus \(R^*\) is a realization.

It contains no \(g\): no unchanged class is a second copy of \(g\), and \(F_0+u+v\) contains \(u\) at most twice. Since there are exactly two realizations, \(R^*=R_0\).

Now \(h\) occurs in \(R_0\) and not in \(R_1\), so
\[
h=F_0+u+v.
\]
Because \(u\ne v\) and \(h=x^4y\), this forces
\[
\{u,v\}=\{x,y\},\qquad F_0=x^3.
\]

- If \(u=x\), then \(F_0\) contains three copies of \(u\), contradicting (A).
- If \(u=y\) and \(v=x\), then \(F_0=x^3\) is unchanged by the expansion set \(\{y^3,y^3x\}\). It remains in the rewritten \(R_1\), where it overlaps the source unit \(x^4y\). By (U1), that unit must be present, contradicting \(h\notin R_1\).

Therefore
\[
pp\notin R'_0.
\]

This argument permits \(F_0\) to contain one copy of \(u\); the stronger restriction used in `chkW.py` is unnecessary.

### 2.4. Eight classes and the final bounds

**CORRECT — W, lines 40–51.**

By (U1) and exclusivity, every class of \(R'_1\) contains \(X\) at most once and cannot contain both \(X\) and \(Y\). Also \(p\ne X\), since otherwise the class \(pp\) would overlap \(X^2\).

If \(q\ne X\), the five or more copies of \(X\) require at least five distinct classes, separate from \(pp\) and \(ppq\). This gives seven classes.

If \(q=X\), the class containing the kernel pair \(pq\) in \(R'_0\) lies outside \(U'\). It supplies a sixth copy of \(X\). Thus \(R'_1\) has at least six \(X\)-classes, one being \(ppq\), and also \(pp\): again seven.

The eighth class follows exactly as stated:

- If \(Y\notin\{p,q\}\), a class containing \(Y\) is outside the list.
- If \(Y=p\), the disjoint partner of \(X^3Y\) contains neither \(X\) nor \(p\), so is outside the list.
- If \(Y=q\), then \(q\ne X\). There are at least two copies of \(q\), one in \(X^3Y\) and another in the class containing \(pq\). A copy outside \(ppq\) occupies a further class, which cannot contain \(X\).

Both target realizations consequently have at least eight classes.

In \(R'_0\), (U1) permits exactly one class \(X^2\), and the preceding argument excludes \(pp\). By (D3), all other classes have at least three elements. Accounting separately for \(X^3Y\),
\[
|W_B|\ge 2+4+6\cdot3=24.
\]
Since \(|W_B|-|W_A|=1\),
\[
|W_A|\ge23.
\]

Example U.2 attains both bounds.

## 3. Comparison with (D4)

### 3.1. The 15/17 counterexample is excluded

**PROVED.**

In the ANS-383 counterexample,
\[
u^3v\in R_0\cap R_1,\qquad
x^4z\in R_0\cap R_1.
\]
With \(y=z\) in W.1’s notation, it violates **both** added clauses of (D2′).

Its transformations add two elements in every realization, which explains why the original assertion \(|W_B|-|W_A|=1\) failed there.

### 3.2. (D4) implies (D2′)

**PROVED under (D1)–(D3).**

Recall
\[
\text{(D4): }R'_1\text{ and }R'_0\text{ have no common class}.
\]

If \(u^3v\) belonged to both source realizations, its kernel expansion classes \(pp,ppq\) would occur in both target realizations. This contradicts (D4).

If \(x^4y\) belonged to both source realizations, both targets would contain \(U'\), again contradicting (D4).

Thus (D4) implies the added source-side exclusivity conditions.

### 3.3. The converse fails

**PROVED by a construction satisfying the stated design.**

Start with Example U.2. On both sides append the common class
\[
T=\{M,M^2,M^3\},\qquad M=10^6,
\]
and append its sum to the respective output multiset.

Every old target sum is smaller than \(M\), and the total old content sum is smaller than \(M\). Consequently the old target classes use exactly the old content, and the added target class is forced to be \(T\). Each enlarged pair therefore still has exactly two realizations.

The enlarged pairs remain reduced and sum-free. They introduce no new two-element realization class, and preserve both exclusions in (D2′).

The specified move (R) extends by the identity on the new factor. Indeed, packing separates over the disjoint supports. In numerical family equivalence, all old output entries are below \(M\), while the new factor’s entries are at least \(M\); its distinct subset sums make that factor value-injective. Thus equivalence also separates, and the unit and kernel conditions persist.

But \(T\) is now common to both target realizations. Hence (D4) fails.

The enlarged sizes are
\[
|W_A|=26,\qquad |W_B|=27.
\]
Their complete realization lists were also independently enumerated.

Therefore, under the actual hypotheses of W.1,
\[
\boxed{\text{(D4) is strictly stronger than the additional clauses of (D2′).}}
\]

### 3.4. Recommended published formulation

Use **(D2′)** in the minimality proposition. It expresses the required exclusivity directly and allows unrelated common kernel classes.

The text can add:

> The stronger condition that the target realizations have no common class implies these exclusivity conditions, but is not required.

State the conclusion as minimality **within (D1), (D2′), and (D3)**. It does not establish global minimality among all pairs requiring (R).

## 4. Section 1: V.1, V.2, and (R+)

### 4.1. Completed Step 1

**CORRECT — W, lines 9–12.**

The completed classification uses the two branch isomorphisms as restrictions of one diagram isomorphism and the compatibility of their common atom.

The common atom lies in a squarefree triple in the second branch. The P5 gluing description therefore makes its image a pair of distinct values. This excludes the alternative first normalized component
\[
\{wt,wwt\},
\]
which would send that common atom to the repeated pair \(ww\).

This argument uses neither numerical sum-freeness nor reducedness. Reducedness enters only when identifying the nonsingleton content with all of \(W_C\).

For V.1, the singleton-exchange argument replaces that last use: the two realizations have identical singleton multisets, so their nonsingleton contents have equal cardinality, either 23 or 24.

The correction at W, line 14 is exact. There are **seven or eight nonsingleton classes**, rather than seven or eight classes of size at least three. Removing two leaves a common subfamily with at least five members, whose rank exceeds one. It therefore cannot lie below both branches.

### 4.2. Diagram preservation without sum-freeness

W’s additional assumption is sufficient. **It is redundant when the extended definitions retain every defining condition and use actual family equivalence.**

For an arbitrary positive-integer pair, define
\[
\Delta(f)=
\sum_{g\in f}e_{\sigma(g)}
-\sum_{a\in C(f)}e_a
\]
in the free abelian group on numerical values. Then
\[
[f]=W+\Delta(f),\qquad
f\approx g\iff\Delta(f)=\Delta(g).
\]
Since \(\Delta\) is additive, adding or removing a common subfamily preserves equivalence without sum-freeness.

This supplies the cancellation needed in Theorem 19.3 for (B′). Its order argument uses packing, (U1), and conditions (a), (b); (U2) and (c) complete equivalence preservation.

For (N*), admissible rewriting and decoding are combinatorial order isomorphisms. Condition (b) handles realizations, and condition (c) handles nonrealizations. T4a causes no additional dependence on sum-freeness.

For the extension of (R+), Theorem 32.4 likewise uses packing and the common-member conditions for its order argument, followed by \((c_{\mathrm{full}})\) for equivalence. These arguments also apply to arbitrary positive-integer pairs.

Accordingly, the published statement can retain all defining conditions and omit the separate diagram-isomorphism assumption. If only the displayed map formulas are retained, that omission is unjustified.

This extends the move arguments; it does not extend Theorem 9.84 beyond its hypotheses.

### 4.3. Excluding (R+)

**CORRECT — W, line 16.**

On its common-member side, an (R+) move requires a five-element class \(a^4b\) in every rewritten realization. No allowed expansion produces a five-element member, so this is a common class of the original realizations as well.

A type I presentation has no common nonsingleton class. A type II presentation has no five-element realization class. Thus neither type can supply the common-member side.

This excludes (R+) in either direction, including intermediates with common singleton classes.

## 5. Computations and their limits

### 5.1. Audit of `chkW.py`

**NUMERICAL — reproduced successfully.**

The inspected program has SHA-256:

```text
dbf4649051a322e7614ddabbf54e86727f804f84633b671d47ae8b9099e175e8
```

Its seeded run makes **200,000 random draws**, accepting **3,141** cases for the exchange identity. Its ranges are:

- \(3\le u\le40\);
- \(1\le v\le60\), with \(v\ne u\);
- \(2\le |F|\le4\);
- \(\sigma(F)=2u\);
- **no occurrence of \(u\) in \(F\)**.

Thus it does not test every case allowed by the proof, which permits one occurrence of \(u\).

On the explicitly supplied target realizations of U.2, it confirms:

| Check | Result |
|---|---|
| Equal content and class-sum multisets | Yes |
| Relevant (U1) overlap exclusions | Yes |
| Copies of \(X\) | 5 |
| Classes of \(R'_1\) containing \(X\) | 5 |
| \(pp\in R'_0\) | No |
| Partner of \(X^2\) | \(\{20,100,147,305\}\), disjoint |
| Partner of \(X^3Y\) | \(\{269,269,340\}\), disjoint |

The program supplies the realization lists directly. It does not enumerate all realizations, verify (U2), or verify the full move conditions.

Its U.2 instance has
\[
q\ne X,\qquad Y\notin\{p,q\}.
\]
It supplies no example for \(q=X\), \(Y=p\), or \(Y=q\), as W, line 56 correctly states. Those branches are justified by the proof.

The docstring’s references to “W.2” and “W.3” should be updated to the current exchange argument and Proposition W.1.

### 5.2. Independent checks

The independent program enumerates submultisets of each prescribed sum and all compatible partitions of the full content, including singleton classes.

**NUMERICAL — exhaustive for these explicit pairs:**

| Pair | \(|W_A|,|W_B|\) | Realizations on each side | Classes per realization |
|---|---:|---:|---:|
| U.2 | 23, 24 | 2 | 7, 8 |
| U.2 with the added common triple | 26, 27 | 2 | 8, 9 |
| ANS-383 counterexample | 15, 17 | 2 | 4, 6 |

Reducedness and sum-freeness were checked for all six presentations. The U.2 overlap, partner, and counting checks were also independently reproduced.

A separate exhaustive exchange check covered **72,789 cases** with
\[
1\le u,v\le20,\quad u\ne v,\quad
2\le|F_0|\le4,\quad \sigma(F_0)=2u,
\]
and at most one occurrence of \(u\) in \(F_0\). Of these, **6,403** contained exactly one occurrence of \(u\). Every case preserved content and class sums and removed \(u^3v\) from the exchanged pair.

These bounded computations support the algebraic argument; they do not establish its universal conclusion.

## 6. Final disposition and scope

**Accept Proposition W.1 and its proof.** Publish the weaker source-side condition (D2′), with the comparison to (D4) explained above.

For Section 1, retain the completed Step 1 and the corrected nonsingleton-class wording. The diagram-isomorphism assumption may be removed when all defining conditions of the extended moves are retained.

At W, line 55, replace “Classes with two elements” by **“Additional two-element classes beyond the permitted \(pp\) and \(XX\)”**.

Verification artifacts are [checks.py](../scripts/general-intervals/v32/referee/ans385/checks.py) and [checks.json](../scripts/general-intervals/v32/referee/ans385/checks.json). The final verification exited successfully; completion time was read as **2026-12-24 07:44:49 JST**.

P5’s structural results were treated as established inputs, rather than re-audited in full. The complete U.2 family-map verification from ANS-381 was not repeated. No network access, Lean run, outward write, or parallel computation was used. Programs and scratch output were written only in the assigned working folder.