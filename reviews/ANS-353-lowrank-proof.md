# Rank at most four

**COMPUTER-ASSISTED.** The answer to REQ-353, lines 11–13, and the question in `propL.md`, lines 119–120, is **yes**. Every reduced pair with L of rank at most four satisfies (*) of `propL.md`, lines 46–53, including arbitrary vector values and arbitrary multiplicities. The only computation below is for three classes on seven positions. The argument uses Theorem 1.1(i),(ii) (`propL.md`, lines 18–21).

## Reduction by hand

Write multisets additively, denote a singleton by its entry, and call a value simple if its multiplicity in the input is one. We need only consider a failure of sum-freeness. Fix a group \(g\) with sum \(w\in W\). Then \(w\) is simple in \(W\), and a realization containing \(g\) places it in a class \(T=g+w\). In particular a realization has a class of size at least three, and all classes of all realizations have size at least two.

In a common fibre, call two groups matched if one occurs on either side and they have equal sum. For distinct matched groups \(A,B\), each of the differences \(A-B,B-A\) (cancelling the multiset intersection) has at least two entries. Neither can be empty by positivity. If \(B-A=u\), then \(A-B\) sums to \(u\) and has at least two entries, since another singleton of equal value would have cancelled. By Theorem 1.1(ii), \(u\) is simple and the class containing \(A\) is \((A-B)+u\). Since \(B\) uses the unique \(u\) outside the common intersection, \(A\) omits it. Equal content means the family containing \(A\) must use \(u\) in another group, which cannot fit in the single remaining position in that class. This is impossible.

A family of two pairs has no different representative in its fibre. Indeed a changed pair would have to be disjoint from its match, hence equal to the other pair. The same disjointness argument shows that in a fibre with two groups on five entries a pair matched to a triple forces identical families. A single group is determined by its content. Thus in every generator of \(V\) below rank four both matched groups have equal size. This uses the fact that at rank three the only multiple-group shapes are \(3+2\) and \(2+2+2\). Such generators have coefficient sum zero, while \(c(g)-c(w)\) has positive coefficient sum.

We may therefore suppose rank four and a top generator with unequal matched sizes. Writing \(m=|y|\), we have \(|W|=m+4\ge 2m+1\), so \(m\le3\). A one-class top has just one representative.

### Two classes

The possible shapes are \(4+2\) and \(3+3\). Two distinct tops of shape \(4+2\) cannot match a pair to a quadruple, again by disjointness and exhaustion of the content. Thus both shapes occur. A pair \(P\) from the first matches a disjoint triple \(Q\) from the second. With the remaining entry \(u\) the two tops are
\[
  \{P,Q+u\},\qquad \{Q,P+u\},\qquad
  y=\{s,s+u\},\quad s=\sigma(P)=\sigma(Q).
\]
Every pair of a top of shape \(4+2\) has the smaller sum \(s\), since it must be disjoint from a matched triple in a \(3+3\) top, and the remaining entry gives the strict increase to the other sum. All such pairs are disjoint from \(Q\). Distinct pairs of sum \(s\) would be disjoint from one another and could not fit in the three positions outside \(Q\). Likewise all triples of sum \(s\) must be disjoint from \(P\), and two triples in the remaining four positions have at least two entries in common, so matched triples there coincide. Hence the two displayed realizations are the only ones.

There is no nontrivial lower fibre. For shape \(3+2\) a nontrivial fibre matches groups of like size, and the last step adds the one residual entry to one group. Applying this same step to matched groups on both sides gives tops of the same shape, hence the same realization. Their two sums are distinct, so the matched classes are equal, and undoing the step gives identical families. For shape \(2+2+2\) the last step merges two pairs, giving the unique \(4+2\) top. Repeating this step on matched groups leaves the same pair on both sides, and cancelling it leaves a two-pair fibre, already shown trivial.

Thus \(V\) is spanned by \(c(P)-c(Q)\). Since \(P,Q\) are disjoint and each has at least two entries, a nonzero multiple with negative part supported on \(w\) alone would require one of \(P,Q\) to consist entirely of copies of \(w\). This contradicts simplicity of \(w\).

### Three classes

Here all tops have shape \(3+2+2\). Every lower generator is already a difference of matched top classes. In a \(3+2\) fibre, the two residual entries must be merged together at the last step to avoid a singleton. In a \(2+2+2\) fibre, the one residual entry must be added to a pair. Apply this step to the matched pair as well, matching the remaining pairs by sum. The same difference vectors result, since the common addition cancels. If the two resulting tops coincide, the unique triple coincides, hence so do the augmented pairs before the addition, leaving only a trivial two-pair fibre. Thus distinct families give distinct tops in either case.

## Finite check for three classes

Use positions \(0,\ldots,6\), with class slots
\[
 P=((0,1,2),(3,4),(5,6)),\quad x_0=w=x_1+x_2.
\]
Write \(e_H\) for the indicator row of a subset of positions and \(t=e_{\{1,2\}}-e_{\{0\}}\). Use all of the following systems, each regarded as its rational row space.

* For each ordered assignment \(R\) of the seven positions to slots of sizes \(3,2,2\) in any order, take the three rows \(e_{R_j}-e_{P_j}\). There are \(3\binom73\binom42=630\) assignments.
* For every distinct pair of positions \(i,j\) take the one row \(e_i-e_j\).

Call a system true if its rows annihilate the actual values in every coordinate. Let \(A_0\) be the sum of the true systems. Under the map from position coordinates to value coordinates, all differences of positions of equal value span the kernel. Matched top classes can always be placed in the same slot of two true assignments, even for repeated top sums. Subtracting their two slot equations therefore lifts each generator of \(V\) to \(A_0\). Hence failure of (*) for the chosen \(g,w\) implies \(t\in A_0\). This implication permits overcounting matching equations from a realization compared to itself.

The search enumerates spaces \(S\) starting with \(\langle t\rangle+E\) for every system \(E\) with some row of nonzero coefficient sum, then repeatedly adjoining any system. We discard a space whenever it contains one of the following impossible rows.

1. \(e_i-e_0\), \(i\ne0\), since \(w\) is simple.
2. A nonempty subset indicator, by positivity.
3. \(e_H-e_i\) for \(H\subseteq X\) of size at least two, \(i\notin H\), and \(X\ne H\cup\{i\}\), taking \(X\) from \(P\). This is impossible by Theorem 1.1(ii), including its simplicity conclusion.

The same exclusions allow discarding a system \(E\) globally when \(\langle t\rangle+E\) fails. If \(t\in A_0\), some true system must have a row with nonzero coefficient sum. Starting there and adjoining all true systems reaches \(A_0\) without any discard. Thus exact rational elimination and deduplication cover every possible counterexample.

For each surviving space \(S\), sum all systems contained in it to obtain \(A(S)\). If \(t\notin A(S)\), then \(S\) cannot be \(A_0\) for a counterexample. Otherwise every assignment whose system lies in \(S\) would be a realization if \(S=A_0\). Apply exclusion 3 to every class in every such assignment, first testing separately for any class containing positions 1 and 2 other than \(\{0,1,2\}\).

Run `python3 -B lowrank_check.py`. The script uses primitive integer rows in reduced echelon form with positive pivots. The saved output is `lowrank_check.txt`. There are 588 distinct nonzero systems, 189 retained systems and 59 seeds. Dimensions 2 through 6 give respectively 2, 61, 343, 688 and 232 states. Of the 1,326 states, 1,142 fail the span test, 168 force positions 1 and 2 into a wrong class and the remaining 16 force another forbidden equality. None survives. This proves (*) in rank at most four without a scalar or coordinate bound.
