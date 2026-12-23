**Referee report for REQ-364: `moveH.md`**

The exchange lemma and Propositions 2.3, 2.7 and 2.9 are correct under their stated hypotheses. The three-realization design discussed in 2.12 is impossible. The main error is the first general assertion of Consequence 1.2: changes in two units can cancel in the same realization, leaving another realization with no change at all. An explicit counterexample is given below.

There is also a stronger obstruction: when \(X=\{ppq\}\) and \(X'=\varnothing\), the expanded class cannot overlap any different class of any realization. This removes hypothesis (H) from the obstruction relevant to the two designs in 2.1, and excludes those designs regardless of their number of realizations.

All line references below refer to the version of the working note `moveH.md` that was submitted for this review (not included; its results are now in Section 33 of [`moves.md`](../papers/general-intervals/moves.md): Lemma 1.1 is Lemma 33.3, Lemma 2.2 is Lemma 33.5, Propositions 2.7 and 2.9 are contained in Proposition 33.6).

| Item | Verdict |
|---|---|
| Section 0: elementary notation, (O), (S), Lemma 0.1 | **CORRECT**; minor self-containment and dependency repairs |
| Lemma 1.1, lines 25–29 | **CORRECT** |
| Consequence 1.2, lines 31–40 | **WRONG** in its first general assertion; the specified two-part counting obstruction is valid with explicit scope |
| Lemma 2.2, lines 59–61 | **CORRECT** |
| Proposition 2.3 with (H), lines 63–79 | **CORRECT** |
| Corrected 2.4, line 82 | **CORRECT** concerning prime realization count and absence of a common class; **GAP** in the scope of its opening inference |
| Proposition 2.7, lines 93–112 | **CORRECT**, with a clarification concerning cancellation |
| Proposition 2.9, lines 116–142 | **CORRECT**, including all three conclusions |
| Sections 2.10–2.11 | Appropriately presented as remaining search/open or unconfirmed directions |
| Section 2.12, line 157 | **CORRECT** concerning impossibility of the three-realization design |

**1. Section 0: correct facts, with small presentation repairs.**

The deduction in line 9 that every realization class has at least two elements is correct. A singleton class \(\{w\}\) would put \(w\) into \(y\); reducedness would then supply a group with sum \(w\), contradicting sum-freeness.

Both finite shape facts are correct.

For (O), the possible subgroups are:

| Shape | Subgroups with at least two elements |
|---|---|
| \(aab\) | \(aa,ab,aab\) |
| \(aaa\) | \(aa,aaa\) |
| \(aaab\) | \(aa,ab,aab,aaa,aaab\) |
| \(aaaa\) | \(aa,aaa,aaaa\) |

Each overlaps an expansion member. In particular, for \(aaab\), the subgroup \(ab\) overlaps the expansion member \(aab\). This explicitly covers the case that is least transparent in the parenthetical explanation in line 12.

For (S), deleting one element gives exactly the cases listed in line 13:

\[
\begin{array}{c|c|c}
C+x&C&e\\ \hline
aab&aa&ab\\
aab&ab&aa\\
aaa&aa&aa\\
aaaa&aaa&aa\\
aaab&aab&aa
\end{array}
\]

The excluded deletion is \(aaab-b=aaa\).

All three parts of Lemma 0.1 are correct:

1. If a rewritten member \(m\) is contained in a unit member \(E\), then \(m\) overlaps \(E\). Condition (U1) forces the unit to occur, and prevents \(m\) from occurring outside that unit.
2. The lower poset of a singleton pair has exactly two elements, including the empty family. Every other nonempty family has a larger lower poset. Thus its image unit is also a singleton pair.
3. Every subgroup of the rewritten member \(\psi(T)\) is a group of the rewritten system. Such a subgroup must be a kernel group: otherwise its containment in a unit member would force \(\psi(T)\) itself into that unit by (U1). Condition (a) then pulls it back to a subgroup of the pair \(T\). Consequently \(\psi(T)\) has no proper subgroup with at least two elements and is a pair.

Two textual repairs are recommended:

- **Self-containment:** line 11 says admissible sets satisfy the displayed conditions “among other conditions.” Add explicitly
  \[
  \tag{B}\varepsilon(g)\notin D.
  \]
  The claimed injectivity of \(e_X\) uses this condition through the published decoding lemma. Brief definitions of packing and \({\downarrow}U\) would also make the section independently readable.
- **Dependency correction:** line 11 says injectivity is “used only in Step 5 of Proposition 2.9.” It is already used in Step 3, line 138. Replace that sentence by a reference to Steps 3 and 5.

These are presentation issues; they do not invalidate Lemma 0.1.

**2. Lemma 1.1 is CORRECT. Consequence 1.2 needs an aggregate formulation.**

For a move (R), write
\[
x(R)=|X\cap R|,
\qquad
\delta_j=|U'_j|-|U_j|.
\]
Lemma 0.1 and the separation of different units give
\[
|e_X(R)^K|
=
|e_X(R)|-\sum_{U_j\subseteq e_X(R)}|U_j|.
\]
Since
\[
|e_X(R)|=|y|+x(R),
\]
counting members in (b) proves
\[
|y|+x(R)+
\sum_{U_j\subseteq e_X(R)}\delta_j
=
|y'|+|X'\cap R'|.
\]

For the oriented move (R+), the common member \(G\) is removed and the two members of \(H'\) are inserted, contributing \(+1\). This gives the formula in line 26. The specialization to (B′) is also correct.

The problem is line 31:

> “Then every realization without \(U\) must contain another change of the same size: another unit, or an expanded class.”

**WRONG as a general assertion.** Even for (B′), the contribution of \(U\) can cancel another contribution in realizations containing \(U\). Realizations without either unit can then have zero contribution.

Here is an explicit counterexample.

Take the same presentation on both sides:
\[
W=\{3,12,12,15,16,16,21,22,23\},
\qquad
y=\{24,35,38,43\}.
\]
Its realizations are exactly
\[
\begin{aligned}
R={}&\bigl\{
\{3,16,16\},\{12,12\},\{15,23\},\{21,22\}
\bigr\},\\
S={}&\bigl\{
\{3,21\},\{12,15,16\},\{12,23\},\{16,22\}
\bigr\}.
\end{aligned}
\]

To see completeness, a class of sum \(24\) is either \(\{12,12\}\) or \(\{3,21\}\). In the first case, the class of sum \(35\) must be \(\{3,16,16\}\), and the remaining classes are forced. In the second case, the class of sum \(35\) must be \(\{12,23\}\), and again the remaining classes are forced.

Put
\[
U=\bigl\{\{3,16,16\}\bigr\},
\qquad
V=\bigl\{\{12,12\},\{15,23\}\bigr\}.
\]
Both are units, they do not overlap each other, and both occur only in \(R\).

Their lower posets are Boolean lattices of rank two. Choose an isomorphism
\[
a:{\downarrow}U\longrightarrow{\downarrow}V
\]
whose action on the atoms is
\[
\bigl\{\{3,16\}\bigr\}\longmapsto
\bigl\{\{12,12\}\bigr\},
\qquad
\bigl\{\{16,16\}\bigr\}\longmapsto
\bigl\{\{15,23\}\bigr\}.
\]
Use source units \(U,V\), target units \(V,U\), maps \(a,a^{-1}\), and the identity on all kernel groups.

This is a move (B′). Condition (a) is immediate, and (b) fixes both realizations. For completeness, the equivalence condition can also be checked directly:

- Within either branch, the sums of its individual groups are distinct, so distinct families are not equivalent.
- Across the branches, common group sums can only be \(24,35,38,43\). Thus an equivalent family on each side must consist of corresponding subsets of the four realization classes.
- Equality of contents forces these subsets to be either both empty or both complete. For example, the occurrences of the values \(3,23,21\) force the indicators for selecting the classes of sums \(24,35,38,43\) all to agree.

Hence the only equivalence class containing distinct families is \(\{R,S\}\). The displayed map preserves it and permutes all other families, so it satisfies even the full equivalence condition.

The presentation is reduced and sum-free. The possible group sums are
\[
19,24,27,28,31,32,35,38,43,
\]
none of which belongs to \(W\).

On \(R\), the two unit contributions are
\[
|V|-|U|=+1,
\qquad
|U|-|V|=-1.
\]
On \(S\), neither unit occurs, and there is no contribution at all. Thus \(S\) lacks \(U\) and contains no compensating change.

The correct general statement is:
\[
\boxed{
|X\cap R|-|X'\cap R'|
+
\sum_{U_j\subseteq e_X(R)}
\bigl(|U'_j|-|U_j|\bigr)
=
|y'|-|y|.
}
\]
It is this **aggregate** that is independent of \(R\).

If a realization containing \(U\) has no other nonzero contribution, then a realization without \(U\) must supply the same aggregate through the other terms. It need not supply it through a single term of the same size.

For the specifically intended two-part design—one \(+1\) unit change in \(R_1\), one \(+1\) expansion in \(R_2\), and no other contributions—the counting obstruction in line 36 is correct. Carrying out only one part would change the number of classes in one corresponding realization but not the other.

The exclusions in lines 33–35 are also valid for the specified action of the given isomorphism. The qualification in line 38 is essential: these arguments do not exclude other isomorphisms or arbitrary chains.

**3. Lemma 2.2 is CORRECT.**

Positivity gives
\[
\sigma(D)<\sigma(C).
\]
Since \(\sigma(D)\) occurs in \(y\), some class \(C'\) of \(R\) has that sum, and \(C'\ne C\).

The proposed replacement preserves both total content and the multiset of class sums:
\[
\sigma(C'+C-D)=\sigma(C).
\]
It therefore produces a realization.

Cancellation in the multiset of classes shows that it equals \(R\) only when
\[
\{D,C'+C-D\}=\{C,C'\}.
\]
As \(D\ne C\), this requires \(D=C'\).

In particular, whenever \(D\) is not a class of \(R\), the exchange gives a genuinely different realization. The lemma does not require sum-freeness or reducedness.

**4. Proposition 2.3 with (H) is CORRECT.**

Both uses of (H) are legitimate.

- In line 71, the exchange changes only \(g\) and \(C'\). Of at least three classes of \(R_2\) absent from \(R_1\), one survives. Thus the exchanged realization differs from \(R_1\).
- In line 75, the same reasoning applies to the exchange starting from \(R'_1\), using the other half of (H).

The treatment of units in line 73 is correct. If \(C\) were a unit member, its overlap with the rewritten member \(h\) of \(R_2\) would force that unit, and hence \(C\), into \(e_X(R_2)\). Since \(C\) has at least three elements, it could not be one of the two expansion members of \(g\). It would therefore be another class of \(R_2\) overlapping \(g\), contrary to (A). If \(h\) were a unit member, its overlap with \(C\) would first force \(C\) into the same unit. Lemma 0.1 then establishes that both groups are kernel groups.

Condition (a), together with injectivity of \(\psi\), gives
\[
\psi(h)\subsetneq\psi(C).
\]
Because \(X'=\varnothing\), these are actual realization classes on the target side, exactly as required for the second exchange.

The remark in line 77 is correct: without units, Lemma 1.1 already contradicts the difference between zero and one expanded class.

**5. Corrected 2.4: the prime/no-common statement is CORRECT; the opening scope needs repair.**

The corrected assertion
> “If the number of realizations is prime and no class is common to all realizations, then (ii)–(iv) are excluded”

is correct in the sense explained in the cited published Section 23(2):

- A replacement needs a common class.
- A nontrivial splitting factors the prime number of realizations, so one nontrivial factor has a unique realization. Its classes would be common to all realizations of the original pair.
- A pair with more than one realization is not value-injective.

Accordingly, a three-realization design intended to use this exclusion must avoid a class common to all three. The correction properly distinguishes this requirement from an automatic consequence of having three realizations.

There is a **GAP in scope** in the opening sentence:
> “An example with the structure of Consequence 1.2 has at least three realizations.”

Proposition 2.3 establishes this with its hypotheses, including (H); it does not by itself establish it for every configuration suggested by Consequence 1.2.

A conservative repair is to retain the hypotheses of Proposition 2.3 explicitly. For the particular one-sided singleton-expansion setting of 2.1, the stronger result proved in item 9 below gives a sharper replacement: such a design is impossible for any number of realizations.

**6. Proposition 2.7 is CORRECT.**

The count in line 99 gives
\[
0=-1-[C''\in X]+[C''+x\in X],
\]
so necessarily
\[
C''\notin X,\qquad C''+x\in X.
\]
Fact (S), with its exceptional case excluded by (N3), then gives
\[
\varepsilon(C''+x)=\{C'',e\}.
\]

The cancellation argument in line 103 is valid, but its wording should make clear that it uses the **underlying content \(W'\)** of the target realizations, not merely their multisets of class sums \(y'\). With \(Z\) denoting the common family of target classes,
\[
W'=C(Z)\uplus\psi(\bar h)
   =C(Z)\uplus\psi(e).
\]
Thus
\[
\psi(\bar h)=\psi(e)
\]
as groups, and injectivity gives \(e=\bar h\). Equality only of their sums would not suffice.

The subsequent case analysis is exhaustive and correct:

- If \(h=pp\), the other expansion member \(pq\) forces a T2 shape. The two possible apex choices give exactly the contradictions in line 105.
- If \(h=pq\), the possibilities for an expansion containing \(pp\) are precisely the four listed in lines 107–110. They contradict respectively (A), \(p\ne q\), or sum-freeness.

No additional hypothesis is needed.

**7. Proposition 2.9 is CORRECT.**

The individual steps have the following status.

| Step | Verdict and reason |
|---|---|
| Step 0, lines 122–124 | **CORRECT.** If \(C''\in X\), (N2) forces \(C''=uuu\), \(C''+x=uuuv\in X\). |
| Step 1, lines 126–130 | **CORRECT.** A unit present in only one family can contain only members having no overlap with the other family. The shape checks reduce such units to singleton pairs. |
| Step 2, lines 132–134 | **CORRECT.** Units present in both cancel; the exclusive singleton-pair units contribute zero. |
| Step 3, lines 136–138 | **CORRECT.** The rewritten families differ by one pair, whose images are distinct pairs. |
| Step 4, line 140 | **CORRECT.** Two partitions of \(W'\) agreeing except for one class must also agree in that class. |
| Step 5, line 142 | **CORRECT.** Rewriting adds exactly one apex per expanded class. |

Two details deserve explicit inclusion to remove possible ambiguity about multiplicities.

First, in line 126, no member coming from any class of \(R_2\) other than \(g\) can equal \(\bar h\): such a class would overlap \(g\), contrary to (A). Thus the disappearing unit really is a singleton pair.

Second, in Step 3, a pair occurring as the extra member cannot belong to a unit common to both families. Otherwise, in the family having one additional copy, that copy would lie outside the common unit and overlap a member of it, contradicting (U1). This justifies the passage from Lemma 0.1 and Step 1 to the asserted kernel-or-singleton-unit alternatives.

The count is therefore
\[
|X'\cap R'_4|-|X'\cap R'_2|
=
-1-[C''\in X]+[C''+x\in X].
\]
Since \(C''\in X\) implies \(C''+x\in X\), this proves conclusion 1.

In the zero-difference case, write
\[
e_X(R_2)=K_0+\{\bar h\},\qquad
e_X(R_4)=K_0+\{e\}.
\]
The move gives
\[
e_{X'}(R'_2)=Z+\{P\},\qquad
e_{X'}(R'_4)=Z+\{Q\},
\]
where \(P,Q\) are pairs by Lemma 0.1. They must be distinct: equality would give equal rewritten target realizations, hence equal target realizations by decoding, and then equal source realizations by the bijection.

If neither target realization contains an expanded class, these are partitions of \(W'\), forcing \(P=Q\). This proves conclusion 2.

Finally, letting \(a_{X'}(T')\) be the multiset of apices of expanded classes in \(T'\),
\[
C(e_{X'}(T'))=W'\uplus a_{X'}(T').
\]
Hence, as signed multiplicity vectors,
\[
P-Q=a_{X'}(R'_2)-a_{X'}(R'_4).
\]
Since \(P\ne Q\), even the apex multisets differ. In particular the multisets of expanded classes differ, proving the remaining assertion in conclusion 3.

**8. Section 2.12: impossibility of the old three-realization design is CORRECT.**

In the displayed design, \(ab\) is a class of \(S\) and is properly contained in the class \(aab\) of \(R\). Lemma 2.2 supplies
\[
T=R-\{aab,C'\}+\{ab,C'+a\}
\]
for a class \(C'\ne aab\) of \(R\).

This is different from \(R\), because \(ab\) is not a class of \(R\). Moreover, removing the single class \(C'\) cannot remove both \(t^2\) and \(t^3w\). Therefore \(T\) retains at least one of these classes.

Neither \(S\) nor \(S_3\) contains either class. Thus
\[
T\notin\{R,S,S_3\}.
\]
Every assignment of distinct positive values realizing the three prescribed realizations necessarily has a fourth realization.

This is a symbolic proof; it does not depend on the search results. I did not recount the trials and make no finding about the competing approximate trial counts.

For Sections 2.10–2.11, the presentation as remaining search and an unconfirmed descent idea is appropriate. I have not refereed that proposed descent.

**9. Additional result: a singleton one-sided T2 expansion cannot be non-unit by overlap. [PROVED]**

The following strengthens the obstruction relevant to 2.1.

**Proposition.** Suppose a move (R) has
\[
X=\{g\},\qquad g=ppq,\quad p\ne q,\qquad X'=\varnothing.
\]
Then no class \(C\ne g\) of any realization overlaps \(g\).

**Proof.** Fix a realization \(R_2\) containing \(g\). Proposition 2.9 immediately implies that neither member of \(\varepsilon(g)\) can be a class of any realization: otherwise the corresponding two target realizations would both be free of \(X'\), contradicting its conclusion 2.

Suppose nevertheless that a different class \(C\) overlaps \(g\), in a realization \(R_0\). By (A), \(g\) is not a class of \(R_0\). Choose
\[
h\in\{pp,pq\},\qquad h\subseteq C.
\]
The preceding paragraph excludes \(C=h\), so \(h\subsetneq C\).

Exactly the unit argument from Proposition 2.3 shows that \(C\) and \(h\) are kernel groups. It does not use the number of realizations or (H). Put
\[
T=\psi(C),\qquad H=\psi(h).
\]
Then \(H\) is a pair by Lemma 0.1, and
\[
H\subsetneq T.
\]
The class \(T\) occurs in \(R'_0\), and \(H\) occurs in \(R'_2\). The class \(H\) cannot occur in \(R'_0\): since it is a kernel group, (b) would make \(h\) a member of \(e_X(R_0)=R_0\), contrary to the first paragraph.

Apply Lemma 2.2 on the target side. For some class \(D\ne T\) of \(R'_0\), it gives a new realization
\[
S'=R'_0-\{T,D\}+\{H,E\},
\qquad
E=D+(T-H).
\]
Here \(E\) properly contains \(D\), so \(D\) and \(E\) overlap.

Every target unit has the same occurrence status in \(R'_0\) and \(S'\). Indeed:

- A unit present only in \(R'_0\) could use no common class, since that class would overlap itself in \(S'\). Its members would therefore have to be \(T\) or \(D\). The first is a kernel group; the second overlaps \(E\). Both possibilities are excluded.
- A unit present only in \(S'\) similarly could use neither the kernel group \(H\) nor the class \(E\), which overlaps \(D\).

Let \(S\) be the source realization corresponding to \(S'\). By (b) and the separation of units from kernel groups and from other units, the source units occurring in \(S\) are exactly those occurring in \(R_0\).

Apply Lemma 1.1 to \(S\) and \(R_0\). The unit contributions agree, and \(X'=\varnothing\), so
\[
|X\cap S|=|X\cap R_0|=0.
\]
Thus \(e_X(S)=S\). Since \(H\) is a kernel class of \(S'\), (b) now makes \(h\) a class of \(S\), again contradicting the first paragraph. \(\square\)

Consequently, the proposed configuration with a non-unit T2 class, \(X=\{g\}\), and \(X'=\varnothing\) cannot be completed by adding a third, fourth, or any finite number of realizations.

A candidate retaining this overlap mechanism must therefore introduce expansions on the other side or additional expanded groups on the source side.

**Possible route toward a positive chain theorem [HEURISTIC].** In the singleton one-sided case, the proposition shows that \(\{g\}\) satisfies (U1) in the original system: whenever \(g\) is absent, no class overlaps it, and whenever it is present, (A) supplies the required separation. One could try to absorb the T2 expansion into a unit exchange and pull back the existing rewritten unit maps. The missing steps are to establish the required (U2) conditions and compatibility with the full equivalence relation. The overlap result alone does not establish a chain theorem.

**10. Verification and limits.**

The fixed counterexample was checked by [`verify_fixed.py`](../scripts/general-intervals/v28/referee/ans364/verify_fixed.py), written from the definitions without using the author's programs. The final run reported:

```text
Fixed example: PASS; realizations=2; groups=13; families=71; ordered family pairs=5041
Unit changes on R: +1 and -1; unit changes on S: none
Shape facts: PASS; O subgroup cases=13; S deletion cases=5
```

For the counterexample, the program enumerated all realizations and families, checked reducedness and sum-freeness, both unit conditions, the unit-poset isomorphism, the realization correspondence, and preservation and reflection of packing and equivalence on all \(71^2=5{,}041\) ordered family pairs. These are finite numerical checks supporting the explicit argument above.

No network or Lean computation was used. Only local supplied/background material was consulted; no external priority search was performed and no novelty claim is made. The general question whether presentations joined by (R) are always joined by a chain of (N\*) and (B′) remains unresolved.