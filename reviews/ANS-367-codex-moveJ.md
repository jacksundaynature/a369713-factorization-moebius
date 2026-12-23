# Referee report for REQ-367: `moveJ.md`

**Verdict.** Proposition J.1 and Lemma J.2 are **CORRECT**. The main consequence is also **CORRECT**: for a one-sided move (R) with only shapes T2/T3a, Theorem I.7 applies for arbitrary \(|X|\), with (K) as its only additional hypothesis.

Two qualifications are required. Corollary J.3(2), interpreted for all four shapes, confuses members of \(X\) with members that actually occur as realization classes. The computational assertion in line 86 that \((*)\) held in every tested case is **WRONG as written**: the program tests a restricted predicate.

There is also a further **PROVED** conclusion: J.2 yields \((*)\) for every T4a member of \(X\). For T3b, \((*)\) is false in general, including for an actual realization class.

References below are to the version of the working note `moveJ.md` that was submitted for this review (not included; its results are now in Section 33 of [`moves.md`](../papers/general-intervals/moves.md): J.1 is contained in Proposition 33.14, J.2 is Lemma 33.12), except where another file is named. Multiset deletions remove one occurrence.

| Item | Verdict |
|---|---|
| ANS-365 correction, line 9 | **CORRECT** |
| Proposition J.1, lines 13–35 | **CORRECT**, including Steps D and F and T3a multiplicities |
| Lemma J.2, Step 1, lines 62–63 | **CORRECT** |
| Lemma J.2, Step 2, lines 65–67 | **CORRECT** |
| Lemma J.2, Step 3, lines 69–74 | **CORRECT** for all four shapes |
| Corollary J.3(1), lines 77 and 81 | **CORRECT**; its all-shape proof needs one additional case |
| Corollary J.3(2), line 78 | **CORRECT** for T2/T3a; **WRONG** if asserted for every member of \(X\) with all four shapes allowed |
| Corollary J.3(3), line 79 | **CORRECT** |
| Comparison with ANS-366 | Its deletion lemma replaces J.2 Step 1; its theorem replaces the T2/T3a route to \((**)\) |
| Computational assertion, line 86 | **WRONG as written**; repair below |
| Open items, lines 90–92 | (K) remains open here; T3b has counterexamples; T4a is settled below |

**1. Correction to ANS-365**

**CORRECT — PROVED.** Line 9 accurately summarizes ANS-365. In particular, that report accepts Theorem I.7 as a statement about the **given map** \(\alpha\): it is a single move (B′). Replacing “the simplest pair” by “a small pair” correctly removes the unsupported minimality assertion.

**2. Proposition J.1**

**CORRECT — PROVED.** The standing restriction to T2/T3a is essential. Under that restriction, (N2) ensures that every \(g\in X\) occurs as a class of some realization: its only permitted proper containment would require a T3b class in \(X\).

The overlap classification in line 17 is exhaustive. Every pair subgroup of a T2 or T3a group occurs in its expansion. Thus two overlapping groups of these shapes share an expansion member.

Steps A–C, lines 21–25, are correct:

- **Step A:** Proposition I.1(2) excludes an expansion member being a realization class when \(X'=\varnothing\).
- **Step B:** An overlapping class contains a pair \(h\in\varepsilon(g)\), and Step A makes the containment proper.
- **Step C:** The applications of (U1) correctly exclude both \(C\) and \(h\) from units. Lemma 0.1 then makes them kernel groups.

**Step D, line 27, is correct.** If \(H=\psi(h)\) were a class of \(R'_0\), its kernel status and condition (b) would force \(h\) to be a member of \(e_X(R_0)\). Step A excludes an unchanged realization class, so it must come from an expanded class \(g_1\in X\cap R_0\).

The resulting violation of (A) is exhaustive:

- If \(h=pp\), or \(h=uu\), every possible \(g_1\) producing that pair has the corresponding repeated value as apex. The different class \(C\) contains this apex twice.
- If \(g=ppq\) and \(h=pq\), the possible sources are \(ppq\) and \(qqp\). Since \(g\notin R_0\), the source is \(qqp\), which overlaps \(C\).

Both alternatives contradict (A).

**Step E, lines 29–31, is correct.** The assertion that the exchange preserves the units deserves its multiplicity explanation. Write
\[
S'=R'_0-\{T,D\}+\{H,E\},\qquad D\subsetneq E.
\]
A unit occurring on only one side cannot contain an unchanged class. It cannot contain \(T\) or \(H\), which are kernel groups. It cannot contain the remaining changed member \(D\) or \(E\), because these overlap across the two realizations. Hence exactly the same units occur on both sides.

Moreover, if \(D\) belonged to a common unit, (U1) would put every occurrence of \(D\) into that unit. The exchange removes one occurrence, making the unit impossible on the other side. The argument for \(E\) is the same. Thus \(D,E\) are kernel groups, and pulling back the exchange gives exactly
\[
e_X(S)=e_X(R_0)-\{C,d\}+\{h,e'\},
\qquad d\subsetneq e'.
\]

**Step F, line 33, is correct, including multiplicities.** The newly present \(h\) must come from an expanded class \(g_2\), by Step A. Since \(g_2\) and \(g\) share \(h\), condition \((**)\) forces \(g_2=g\). Therefore \(S\) also contributes the other occurrence \(\bar h\) of \(\varepsilon(g)\).

Because \(e'\) is not a pair, this other occurrence must already occur in
\[
e_X(R_0)-\{C,d\}.
\]
For T3a this is a statement about **two occurrences** of the same pair: the exchange adds only one, whereas expanding \(g\) requires two. The remaining occurrence must have another expanded source in \(R_0\), contradicting \((**)\).

No hypothesis (K) is used in Proposition J.1.

**3. Lemma J.2**

**CORRECT — PROVED for all four shapes.**

Step 1, lines 62–63, is the shared-member deletion argument from ANS-366, Section 1.

If \(m\) is a kernel group, deleting its image from the two target realizations leaves identical contents and multisets of sums. If \(m\) belongs to a unit \(U\), (U1) makes the restriction of either rewritten realization to that unit exactly \(U\). With
\[
V=a_U(U-\{m\}),
\]
the target families are
\[
R'-U'+V,\qquad S'-U'+V.
\]
Their contents and multisets of sums agree.

These are proper families below realizations. Applying \(\mathrm c_{\mathrm{full}}\) therefore gives
\[
F_R\approx F_S.
\]
The argument permits arbitrary units and arbitrary allowed local unit isomorphisms. It does not require (K). The use of full equivalence reflection is essential.

Step 2, lines 65–67, is also correct. In particular, an expansion complement \(m^\*\) is outside \(X\). For the non-pair possibilities, (N2) excludes
\[
uuv\in X\quad\text{below }uuuv,
\qquad
uuu\in X\quad\text{below }uuuu.
\]
Thus the displayed decoded families are valid, and injectivity gives the stated identities.

For completeness, Step 3 can be organized as follows. Equality of decoded contents excludes an unchanged source on one side and an expanded source on the other: their content losses have respectively \(|m|\) and \(|m|-1\) elements.

For two expanded sources, put
\[
\delta=s-m^\*=s'-m'^\*.
\]
Equality of member-sum multisets gives
\[
\{\sigma(s),\sigma(m'^\*)\}
=
\{\sigma(s'),\sigma(m^\*)\}.
\]
Since each complement has smaller sum than its source, comparison of the largest entries yields
\[
\sigma(s)=\sigma(s'),\qquad
\sigma(m^\*)=\sigma(m'^\*).
\]

The remaining classification is exhaustive:

| Shared member \(m\) | Possible source \(s\) | Complement \(m^\*\) |
|---|---|---|
| \(aa\) | \(aab,\ aaa,\ aaaa,\ aaab\) | \(ab,\ aa,\ aaa,\ aab\) |
| \(ab\), \(a\ne b\) | \(aab,\ bba\) | \(aa,\ bb\) |
| \(aab\), \(a\ne b\) | \(aaab\) | \(aa\) |
| \(aaa\) | \(aaaa\) | \(aa\) |

For \(m=ab\), equality of \(\delta\) distinguishes the two possible apices. For the triple members, the source is already determined.

For \(m=aa\), the comparisons in line 70 correctly exclude distinct sources. The only comparisons requiring sum-freeness give
\[
b=2a
\quad\text{or}\quad
b=a+b'.
\]
Here \(b\in W\), while \(aa\), respectively \(ab'\), is a group in \(M\) with sum \(b\). All other comparisons force equal sources, equal supposedly distinct values, or a zero value.

This proves J.2 without a bound on \(|X|\), ranks, values, or units.

**4. Corollary J.3: required scope repair**

**J.3(1) is CORRECT.** Its proof in line 81 has a small **GAP** if all four shapes are intended: an arbitrary \(g\in X\) need not itself occur as a realization class.

The repair is immediate from (N2). The only exceptional case is
\[
g=uuu\subsetneq C=uuuv\in X,
\]
where \(C\) is an actual realization class. Both members of \(\varepsilon(g)\) equal \(uu\), and \(uu\in\varepsilon(C)\). Apply J.2 using source \(C\), rather than source \(g\), to exclude \(uu\) being an unchanged class elsewhere.

For J.3(2), the problematic wording is:

> “two different classes of \(X\) have no common member of their expansions” — line 78.

With all four shapes allowed, this is **WRONG** if it quantifies over all members of \(X\). By (N3), a T3b member \(uuuv\) requires \(uuu\in X\), and their expansions share \(uu\).

A concrete **PROVED counterexample** is the one-sided move (N), hence (R),
\[
A=(\{1^3,4\},\{7\}),\qquad
B=(\{1^4,4\},\{2,6\}),
\]
with
\[
X=\{111,1114\},\qquad X'=\varnothing,
\]
no units, and the identity on the remaining groups \(11,14,114\).

The unique realizations are
\[
\{1114\},\qquad \{11,114\}.
\]
Both systems have seven families. The rewriting replaces
\[
\{111\}\mapsto\{11,11\},\qquad
\{1114\}\mapsto\{11,114\},
\]
and fixes the other five families. All represented partitions within either system are distinct. Thus the rewriting preserves full equivalence, and the identity kernel map satisfies (a). The source admissibility conditions hold, including (N3).

Nevertheless,
\[
\varepsilon(111)=\{11,11\},\qquad
\varepsilon(1114)=\{11,114\}.
\]

The correct all-shape replacement is:

> Distinct members of \(X\) that occur as realization classes have no common expansion member.

J.2 proves this statement directly.

When \(X\) contains only T2/T3a, every member is an actual realization class, so the original desired \((**)\) follows. Consequently J.3(3) and the main consequence are **CORRECT**:
\[
\boxed{
X'=\varnothing,\quad
X\text{ consists of T2/T3a groups},\quad
(K)
\ \Longrightarrow\
\alpha\text{ itself is a single move (B′)}.
}
\]
There is no restriction on \(|X|\).

**5. Comparison with ANS-366**

**PROVED.** The relationship is precise:

- ANS-366, Section 1, supplies exactly the deletion mechanism in J.2 Step 1.
- ANS-366, Sections 2–3, prove \((**)\) directly for T2/T3a. Combining that theorem with J.1 and I.7 proves the main consequence without using the four-shape classification in J.2.
- J.2 additionally identifies sources across unchanged and expanded members and handles the triple expansion members of T3b/T4a. Those conclusions are not stated in ANS-366.

The simplifications in line 83 are correct. J.2 excludes \(h\in e_X(R_0)\) immediately, and identifies the sources of \(h\) and \(\bar h\) in Step F. Thus ANS-366 gives the shorter route to the T2/T3a conclusion; J.2 supplies the broader structural statement.

**6. T3b: \((*)\) fails**

**PROVED.** The preceding seven-family example already violates the universal assertion “\((*)\) for every \(g\in X\)”: \(111\in X\) overlaps the realization class \(1114\).

Even restricting attention to actual T3b realization classes does not rescue \((*)\).

**NUMERICAL — independently verified counterexample.** Take
\[
A=(\{1^4,4^2\},\{5,7\}),\qquad
B=(\{1^5,4^2\},\{2,5,6\}),
\]
again with
\[
X=\{111,1114\},\qquad X'=\varnothing,
\]
no units, and identity kernel map.

Their unique realizations are
\[
\{1114,14\},\qquad
\{11,114,14\}.
\]
The program independently verified admissibility, conditions (a) and (b), and preservation and reflection of packing and equivalence on all \(12^2=144\) ordered family pairs.

Here the actual T3b realization class \(1114\) overlaps the different class \(14\) in the same realization. This is permitted by (A) for T3b. Accordingly, the obstruction described in line 84 is real, and the T3b part of open item 2 should be replaced by a negative result.

**7. T4a: J.2 does yield \((*)\)**

**PROVED — additional consequence.** In any one-sided move (R), allowing all four shapes in \(X\), every T4a member \(g=u^4\in X\) satisfies \((*)\). No (K) is needed.

By (N2), \(g\) is a class of some realization \(R_2\). Write
\[
h=u^2,\qquad q=u^3,\qquad \varepsilon(g)=\{h,q\}.
\]
Suppose a different realization class \(C\) overlaps \(g\), and let \(R_0\ni C\). Then \(h\subseteq C\), and (A) implies \(g\notin R_0\).

If \(C\in X\), its shape and its two copies of \(u\) force \(h\in\varepsilon(C)\). J.2 would identify the sources \(C=g\), a contradiction. Hence \(C\notin X\), so \(C\in e_X(R_0)\).

J.2 also gives
\[
h,q\notin e_X(R_0),
\]
because either occurrence would require source \(g\).

Both \(C\) and \(h\) are kernel groups. Indeed, if \(C\) belonged to a unit, the occurrence of \(h\) in \(e_X(R_2)\) would force that unit, and hence \(C\), into \(e_X(R_2)\). J.2 would then make \(C\) an actual class of \(R_2\), contradicting (A). If \(h\) belonged to a unit, its overlap with \(C\) would put \(C\) into that unit, which was just excluded.

Put
\[
T=\psi(C),\qquad H=\psi(h).
\]
Then \(H\subsetneq T\), \(H\) is a pair, and \(H\notin R'_0\). Apply the exchange lemma in the target. The unit argument from J.1 Step E gives
\[
e_X(S)=e_X(R_0)-\{C,d\}+\{h,e'\},
\qquad d\subsetneq e'.
\]

The occurrence of \(h\) forces source \(g\), by J.2. Thus \(g\in S\), and \(q\in e_X(S)\). Since \(q\notin e_X(R_0)\) and \(q\ne h\), necessarily
\[
e'=q=u^3.
\]
But the only proper subgroup of \(u^3\) having at least two elements is \(u^2=h\). Therefore \(d=h\), contradicting \(h\notin e_X(R_0)\).

This proves \((*)\). It repairs precisely the apparent T4a obstruction in line 84: although \(\bar h=e'\) is initially possible, that equality forces the impossible \(d=h\).

This result does not by itself extend Theorem I.7 to T4a; that theorem uses the specific two-pair structure of T2/T3a expansions.

**8. What J.2 contributes when (K) fails**

**CORRECT — PROVED under the intended T2/T3a hypotheses.** The occurrence assertion in line 90 follows from J.2. If a rewritten unit \(U\) contains an expansion member \(m\) with source \(g\), then
\[
U\subseteq e_X(R)
\quad\Longleftrightarrow\quad
g\in R.
\]
The forward implication is source uniqueness. The reverse implication follows from (U1), since \(m\) then occurs and overlaps the member \(m\) of \(U\).

Thus J.2 gives a useful constraint even when (K) fails. It does not establish the proposed ordinary source unit. In particular, it does not ensure that a unit contains the entire expansion of every source it touches. A T2 expansion can have its two members in different components.

The proposed reconstruction in line 90 remains **CONJECTURE/HEURISTIC**. No argument here removes (K) generally or proves that failure of (K) produces an obstruction to (B′).

**9. Computations and open-status labels**

**NUMERICAL — independently reproduced.** Both displayed examples in lines 51–52 are correct, including their realizations and claimed crossings. I also constructed explicit move (N*) automorphisms realizing their stated canonical sets:

- For line 51, use \(X=X'\) as displayed and interchange \(19\cdot19\) with \(19\cdot20\) in the rewritten kernel, fixing the other groups.
- For line 52, use the four displayed classes as \(X=X'\) and interchange \(9\cdot35\) with \(22\cdot22\), fixing the other kernel groups.

All packing and equivalence comparisons passed.

The aggregate counts in lines 50 and 54 were not independently rerun. Their computational labels are appropriate; line 50 should additionally state the cap of 300 automorphisms per sampled pair used by `testJ1.py`, line 21.

For line 86, inspection of `testJ2.py`, line 18, establishes the problem. Its predicate:

1. excludes T3b members of \(X\);
2. excludes members of \(X\) that never occur as realization classes.

It therefore does not test the stated universal \((*)\).

The supplied log agrees arithmetically with the reported totals: 1,835 one-sided cases, 822 two-sided cases, 50 source-uniqueness failures, and 312 failures of the program’s predicate. This is a check of the log and method, not an independent rerun of the census.

The 21 one-sided T3a/T3b cases necessarily fail the full \((*)\): (N3) supplies \(uuu\in X\), while (N2) ensures that \(uuuv\) occurs as a realization class. These two groups overlap. Thus “\((*)\) holds” in all 1,835 cases is false.

Replace that sentence by:

> Every rewritten realization member had a unique source. The tested overlap predicate held for expanded realization classes other than T3b; it omitted T3b members and expanded groups that never occur as realization classes.

Open item 2, line 91, should consequently be replaced by the T3b counterexamples and the T4a theorem above. The two-sided problem remains appropriately open: the displayed examples already demonstrate failures of the one-sided conclusions.

**10. Independent verification record**

The independent standard-library program is `check.py`, with output `check_results.json`, in the assigned working folder (now [`v28/referee/ans367/`](../scripts/general-intervals/v28/referee/ans367/)). Its final execution exited with status zero.

| Case | Source realizations | Source groups | Families on each side | Ordered family comparisons |
|---|---:|---:|---:|---:|
| Nested T3b counterexample | 1 | 5 | 7 | 49 |
| Actual T3b class overlapping another class | 1 | 5 | 12 | 144 |
| One-sided T4a consistency example | 1 | 3 | 5 | 25 |
| Example in line 51 | 2 | 9 | 48 | 2,304 |
| Example in line 52 | 2 | 10 | 28 | 784 |

**NUMERICAL.** A separate local check covered all 288 shaped groups with entries in \(1,\ldots,12\). Among distinct proposed sources sharing the deletion signatures used in J.2, there were 66 collisions; every collision violated sum-freeness.

The mathematical proofs above are unbounded. The finite checks supplement them. No network, Lean, or external priority search was used; no novelty claim is made. No answer file was written.