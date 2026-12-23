# ANS-383 — Referee report on `moveV.md`

**Verdict:** Proposition V.1 is **CORRECT**, and Corollary V.2 is **CORRECT**. With the full defining conditions of (B′) and (N*) retained, their diagram-isomorphism assumption is redundant. Proposition V.3 is **WRONG under the stated conditions (D1)–(D3)**: a counterexample has \(|W_A|=15\) and \(|W_B|=17\). Its intended minimality conclusion becomes **CORRECT** after adding a condition excluding common realization classes on side \(B\), and repairing the counting argument.

Line references below refer to the version of the working note `moveV.md` that was submitted for this review (not included; its results are now in Section 38 of [`moves.md`](../papers/general-intervals/moves.md): V.1 is Proposition 38.3 for Example 37.3, V.2 is Theorem 38.6 (1), V.3 is corrected in Proposition 38.7; U.x refers to the note `moveU.md` of ANS-381, now Section 37 of [`moves.md`](../papers/general-intervals/moves.md), where U.2 is Example 37.3 and U.3 is Theorem 37.4), except where another file is named.

## 1. Findings by location

| Location | Verdict |
|---|---|
| Diagram and rank description, line 12 | **CORRECT** |
| Proposition V.1, lines 14–28 | **CORRECT**, using the completed Step 1 from ANS-381 |
| Common singleton exchange, lines 24–26 | **CORRECT** |
| Corollary V.2, lines 30–32 | **CORRECT** |
| Claimed need for the additional assumption, line 34 | **WRONG justification**: the diagram-preservation proofs do not require (E) |
| Proposition V.3 under (D1)–(D3), lines 40–56 | **WRONG**, counterexample below |
| “\(U'\) lies in \(R'_0\) only,” line 50 | **GAP**: exclusivity is not among the stated hypotheses |
| Disjointness of matched partners from \(U'\), line 52 | **CORRECT once that exclusivity is supplied** |
| “all copies of \(X\) … lie in \(U'\) by (U1),” line 54 | **WRONG inference**: (U1) permits one \(X\) in another class |
| Final size count, line 56 | **GAP**: (D3) also permits a class \(pp\) in \(R'_0\) |
| `exCA.py` search statement, line 62 | **CORRECT within its documented limits**, strengthened by exhaustive matching verification below |
| `exCB.py` run figures, line 36 | **Documentation GAP** for the precise historical counts; the code reports a truncated realization count |

The counterexample to V.3 does not affect U.3 or the actual data of Example U.2.

## 2. Proposition V.1

### 2.1. Maximal families and the P5 inputs

**CORRECT — lines 12 and 20.**

For an arbitrary positive-integer pair, a family determines its remaining singleton classes by subtracting its content from \(W\). Its rank is
\[
\operatorname{rk}(f)=\sum_{g\in f}(|g|-1).
\]
Every realization family has rank \(|W|-|y|\), and any family of that rank is a realization. Consequently an isomorphism with \(\mathcal Q\) gives exactly two realizations and the asserted branch isomorphisms.

**CORRECT — line 22, with the ANS-381 completion explicitly retained.**

P5 concerns the packing poset of multisets of colours. Neither numerical sum-freeness nor reducedness is a hypothesis of its relevant structural results:

- deleting singleton classes gives precisely its non-unit model;
- its normal-form rewritings are combinatorial;
- Theorem 1.2 and Proposition 3.7 apply to the resulting lower packing intervals.

In particular, the argument in ANS-381 §5 that the common atom is a pair of **distinct values** survives unchanged:

1. In the second original branch, the common atom lies in a squarefree triple.
2. Its normalized branch has no exceptional component from P5, Theorem 1.2. Thus the isomorphism there is induced by a gluing.
3. Proposition 3.7 maps that triple by a colour bijection, so the image of the common atom has two distinct values.
4. Normalization fixes atoms as underlying pair groups.
5. In the first normalized branch, the component
   \[
   \{ww,wwt\}
   \]
   has distinguishable atoms: \(ww\) lies below three rank-two elements, whereas \(wt\) lies below two.
6. The alternative gluing placement \(\{wt,wwt\}\) would send the common atom to \(ww\), contradicting step 3.

This argument uses the common atom as an actual shared family element. It does not infer distinctness from sum-freeness.

The resulting nonsingleton-class multisets are therefore:
\[
\begin{array}{c|c|c}
&n_i=23&n_i=24\\ \hline
S_1&\{w^3t\}+F_4+5F_3&
      \{ww,wwt\}+F_4+5F_3\\
S_0&\{r^4s\}+6F_3&
      \{rr,rrrs\}+6F_3 ,
\end{array}
\]
where each \(F_j\) denotes a squarefree class of size \(j\), in its indicated component.

Reducedness was used in ANS-381 only to identify these active contents with all of \(W\). V.1 supplies a replacement for that use.

### 2.2. The singleton exchange

**CORRECT — lines 24–28.**

Suppose \(a_0(w)>a_1(w)\). Equality of the output multiplicities gives a nonsingleton class \(K\in S_1\) with \(\sigma(K)=w\). Some copy of \(w\) is nonsingleton in \(S_1\), in a class \(C_1\).

Positivity gives \(w\notin K\), hence \(C_1\ne K\). The replacement
\[
S_1^*=S_1-\{C_1,K\}
       +\{C_1-\{w\}+K,\{w\}\}
\]
preserves content and the multiset of class sums, because
\[
\sigma(C_1-\{w\}+K)=\sigma(C_1).
\]
It is therefore a realization.

It differs from \(S_1\), since its singleton multiplicity at \(w\) increases by one. It also differs from \(S_0\): removing two classes leaves an unchanged class \(H\) of size at least three, so
\[
\langle H\rangle\preceq S_1,S_1^*
\]
has rank at least two. If \(S_1^*=S_0\), this contradicts
\[
\downarrow S_1\cap\downarrow S_0=\{\varnothing,b\},
\]
where \(b\) is an atom.

Thus the singleton multisets agree. Subtracting their common cardinality from \(|W|\) gives \(n_1=n_0\), proving the two asserted types.

A minor correction at line 26: the displayed shapes have **seven** classes of size at least three in each branch. The total number of nonsingleton classes is seven or eight. Only the existence of a surviving class of size at least three is needed.

## 3. Corollary V.2 and its precise category

### 3.1. The extended obstruction

**CORRECT — lines 30–32.**

The branch classification above applies to every finite pair of positive integers whose diagram is \(\mathcal Q\), including pairs with common singleton classes.

Those singleton classes do not affect the crossing obstruction:

- A local gluing preserves the sizes and multiplicities of nonsingleton realization classes, hence preserves active content \(23\) versus \(24\).
- A replacement (ii) needs a common nonsingleton class. Type I has none.
- The (B′) argument uses the class \(w^3t\), the location of the common atom, and (U1). These remain valid.
- The (N*) argument uses the five-element class \(r^4s\), which cannot be expanded and must have a simple rank-four image. Type II has no five-element realization class.
- The interval remains directly indecomposable because its diagram is \(\mathcal Q\). Trivial list factors add no active groups.
- The nontrivial factor has two realizations, so the value-injective exchange (iv) is unavailable.

For type II, a common nonsingleton class would have to be the common atom. But its pair classes are repeated pairs, whereas the common atom has distinct values. Thus type II also has no common nonsingleton class.

### 3.2. The additional isomorphism assumption is redundant

The statement at line 34 that diagram preservation needs sum-freeness through (E) does not describe the proofs of the cited moves.

**For (B′):** Steps 1–3 of the proof of moves.md, Theorem 19.3, use packing, (U1), and conditions (a), (b). They establish the order isomorphism for arbitrary pairs.

Step 4 uses cancellation of a common subfamily. That cancellation also holds for arbitrary pairs. In the free abelian group on numerical values, put
\[
\Delta(f)=
\sum_{g\in f}e_{\sigma(g)}
-\sum_{a\in C(f)}e_a.
\]
Then, without sum-freeness,
\[
f\approx g\iff\Delta(f)=\Delta(g).
\]
Since \(\Delta\) is additive, removing or adding the same subfamily preserves equivalence. This is all the cancellation needed in that proof. The stronger assertion (E), which separately identifies content and group sums, is unnecessary.

Conditions (U2) and (c) then complete equivalence preservation exactly as in Theorem 19.3.

**For (N*):** moves.md, Lemmas 25.4–25.5 and Proposition 25.6, use admissibility and packing, together with P5’s combinatorial rewritings. Their arguments do not require numerical sum-freeness or reducedness. Condition (c) supplies equivalence preservation for nonrealizations; condition (b) handles realizations.

For arbitrary pairs, the fact used here remains valid:
\[
[f]=y\quad\Longleftrightarrow\quad f
\text{ is a realization family}.
\]
Indeed, the equality implies maximal rank, and a family packing into a realization with equal rank must equal it.

The same conclusion covers T4a through Proposition 29.1.

### 3.3. Category in which U.3 is proved

The following is therefore **PROVED**, conditional on the established structural inputs and Example U.2 data already used in ANS-381:

> Objects may be arbitrary finite positive-integer pairs \((W,y)\), with \(y\) obtainable by grouping \(W\), including nonreduced and non-sum-free pairs. Extend (B′) and (N*) by retaining **all** their defining conditions and using the actual family equivalence of these pairs. Keep (i)–(iv) on their originally defined domain. Then the two presentations of Example U.2 are not connected by a finite chain of these moves.

No additional diagram-isomorphism assumption is needed under this interpretation. If “the same formulas” means only the displayed map formulas, with defining conditions omitted, the assumption must be retained.

This removes the scope limitation recorded in ANS-381 §7 by an additional argument; it does not extend Theorem 9.84 beyond its hypotheses. No extension of the statements about marks is asserted here.

## 4. Proposition V.3 is false under (D1)–(D3)

### 4.1. Explicit counterexample

Let
\[
u=1000,\quad v=10000,\quad x=100000,\quad z=1000000,
\]
and define
\[
\begin{aligned}
P_1&=\{\{101,103,113\},\{107,109,127\}\},\\
P_0&=\{\{101,107,109\},\{103,113,127\}\}.
\end{aligned}
\]
Both have class-sum multiset \(\{317,343\}\).

Take
\[
\begin{aligned}
W_A&=\{101,103,107,109,113,127,u^3,v,x^4,z\},\\
y_A&=\{317,343,13000,1400000\},\\
W_B&=\{101,103,107,109,113,127,u^4,v,x^5,z\},\\
y_B&=\{317,343,2000,12000,200000,1300000\}.
\end{aligned}
\]
Their realizations are exactly
\[
R_i=P_i+\{u^3v,x^4z\},
\qquad
R'_i=P_i+\{u^2,u^2v,x^2,x^3z\},
\quad i=0,1.
\]

To see completeness, targets \(317,343\) must use the six small values. Their classes must be triples, and the only triples summing to \(317\) are the two displayed choices. After consuming those values, the remaining target classes are forced by the separated numerical scales.

Both pairs are reduced and sum-free. This follows directly by inspecting subgroups of the displayed classes: no nonsingleton subgroup has a sum equal to an entry of its respective \(W\).

Use
\[
X_{\mathrm{exp}}=\{u^3,u^3v\},\qquad X'_{\mathrm{exp}}=\varnothing,
\]
the identity kernel map, and the single unit
\[
\{x^4z\}\longleftrightarrow\{x^2,x^3z\}.
\]
This is a move (R). Admissibility follows from the displayed classes. The unit supports are disjoint from the kernel supports. Their numerical value ranges are separated, and the unit factors are value-injective, so (U2) and \((c_{\mathrm{full}})\) hold. The unit map is P5’s rule R2.

Set
\[
p=u,\quad q=v,\quad X=x,\quad Y=z.
\]
Then:

- **(D1)** holds: each pair is reduced and sum-free with exactly two realizations.
- **(D2)** holds literally: \(u^3v\in R_1\), \(uv\) is contained in a class of \(R_0\), and \(x^4z\in R_0\), with exactly the specified expansion and unit.
- **(D3)** holds: the only two-element realization classes are \(pp\) and \(XX\).

Nevertheless,
\[
|W_A|=15,\qquad |W_B|=17,
\]
and the target realizations have six classes.

The defect is that **both special source classes are common to both realizations**. Conditions (D1)–(D3) do not exclude this. Here the two transformations add two elements in every realization, invalidating line 56’s claimed difference of one.

### 4.2. Independent finite verification

The independently written checker verified the complete finite presentations:

| Quantity | Result |
|---|---:|
| Realizations on each side | 2 |
| Classes per realization, \(A,B\) | 4, 6 |
| Families on each side | 3,864 |
| Interval elements on each side | 3,612 |
| Lower-cover incidences checked | 22,348 |

It also verified admissibility, rewritten-system units, the identity kernel bijection, and bijectivity and preservation/reflection of covers and equivalence for the specified map.

These are **exhaustive numerical checks of these two explicit pairs**, corroborating the construction above.

## 5. A repaired minimality proposition

A sufficient repair is to add:

> **(D4)** The two realizations \(R'_1,R'_0\) of \(B\) have no common class.

Example U.2 satisfies this condition. Under (D1)–(D4), the claimed bounds are **PROVED**, with the following replacement for the counting argument.

First, (D4) makes \(U'=\{XX,XXXY\}\) exclusive to \(R'_0\), justifying line 50. It also excludes \(pp\) from \(R'_0\).

The argument at line 52 is then correct: a class \(F\in R'_1\) matched in sum with \(E\in U'\) cannot share an element \(t\) with it. Removing \(t\) from the two matched classes gives equivalent nonrealization families whose restrictions contradict (U2).

It remains to correct line 54. Let \(m\) be the multiplicity of \(X\) in \(W_B\). We know \(m\ge5\), rather than necessarily \(m=5\). By (U1), these copies occupy \(m\) distinct classes of \(R'_1\), and none of those classes contains \(Y\). Also \(p\ne X\).

**Case \(q\ne X\).** At least five \(X\)-classes, together with \(pp\) and \(ppq\), give seven distinct classes.

- If \(Y\notin\{p,q\}\), a class containing \(Y\) is an eighth.
- If \(Y=p\), the partner of \(XXXY\) contains neither \(X\) nor \(p\), so it is an eighth.
- If \(Y=q\), \(R'_0\) uses one \(q\) in \(XXXY\) and another in the class containing \(pq\), which lies outside \(U'\). Thus \(W_B\) contains at least two \(q\)’s. A copy outside \(ppq\) occupies an eighth class of \(R'_1\).

**Case \(q=X\).** Here \(p\ne Y\), because otherwise \(ppq\) would contain both \(X,Y\), contrary to (U1). The class of \(R'_0\) containing \(pq=pX\) lies outside \(U'\), so \(m\ge6\). The \(m\) distinct \(X\)-classes, the class \(pp\), and a class containing \(Y\) are distinct. Hence there are at least eight classes.

Therefore both target realizations have at least eight classes. In \(R'_0\), (D4) excludes \(pp\), so (D3) makes every class other than \(XX,XXXY\) have at least three elements. Consequently
\[
|W_B|\ge2+4+6\cdot3=24.
\]

Finally, \(R_1\) contains no source unit, since its presence would put \(U'\) in \(R'_1\). Exactly its class \(u^3v\) is split into two classes. Thus the realization class count increases by one. Rank preservation gives
\[
|W_B|=|W_A|+1,
\]
and hence \(|W_A|\ge23\).

Example U.2 attains both bounds. Accordingly:

> Example U.2 is minimal within **(D1)–(D4)**.

The summary at line 8 should use this strengthened design. Its present suggestion that smaller examples necessarily require further pair classes or different units is not justified by (D1)–(D3).

## 6. Computation audit and limits

### 6.1. `exCA.py`

The saved `exCA_B.log` records:
```text
B {'matched classes share a letter': 9803134} 40.0
```
Thus the stated approximately 9.8 million random tries are documented. Every draw was rejected by the shared-letter filter; none reached the linear-equation solver.

I independently enumerated all \(7!=5,040\) matchings and found **zero** with disjoint matched supports. There is also a direct proof: every prescribed class of \(R'_1\) contains \(X\) or \(p\), so none can be the disjoint partner required for \(XXXp\).

The random count concerns repeated draws from a finite matching set, not 9.8 million distinct systems or tested value sets. The exhaustive matching check establishes the obstruction for this prescribed design.

The program remains a randomized construction search in general. It does not enumerate all smaller presentations.

### 6.2. `exCB.py`

Its realization enumerator does allow singleton classes. However, the call
```python
fastreals(W, y, 3)
```
stops after finding four distinct realizations. A counter labelled `realizations 4` means **at least four**, not exactly four.

The counters have further limits:

- `usable` counts sampled matching occurrences, including repetitions.
- Positive feasibility uses floating-point linear programming.
- Integer candidates are sampled in a limited neighbourhood of a chosen feasible direction.
- Accepted integer candidates satisfy the matching equations through an exact integer nullspace basis.
- The search does not verify the full diagram \(\mathcal Q\).

No saved `exCB` run log accompanied the inspected program files. I therefore did **not** independently establish the precise historical figures of 2,560 usable occurrences and 1,045 tested value sets at line 36.

For its prescribed candidate shape, a stronger conclusion is available without searching. The five copies of \(X\) in \(S_1\) lie in five distinct classes. If \(\sigma(K)=X\), exchanging \(K\) with the singleton \(X\) taken from each of those five classes produces five distinct additional realizations. They differ from both prescribed realizations. Thus every positive candidate with distinct letter values has **at least seven realizations**. The program’s cutoff conceals this stronger lower bound.

## 7. Verification scope

The independent program is [referee_checks.py](../scripts/general-intervals/v32/referee/ans383/referee_checks.py), with saved output in [referee_checks.json](../scripts/general-intervals/v32/referee/ans383/referee_checks.json). Its final run completed successfully.

No author program was imported or executed. No network access, Lean run, outward write, or parallel computation was used. Programs and scratch output were written only in the assigned working folder.

P5’s structural results were treated as established inputs; their complete proofs were not re-audited. Example U.2’s original finite data were taken from the independent verification documented in ANS-381, rather than recomputed here. No claim of global minimality or priority is made.