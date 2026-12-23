# Every reduced pair with property L of rank at most four satisfies (*)

2026-12-24. Not refereed. Notation and Theorems 1.1, 2.1 from `propL.md`. Here V(W,y) is the fibre span: the span of all c(g)-c(h) with
g in z, h in z', [z]=[z'], z != z', sigma(g)=sigma(h). Condition (*): c({w})-c(g) is not in V(W,y) whenever g in M, w in W, sigma(g)=w.

**Theorem 1 (computer-assisted; no bound on the values).** A reduced pair with property L of rank at most four satisfies (*). Hence, by Theorem 2.1, it has a
reduced sum-free model with the same M, D, order and fibres.

**Proposition 2 (hand, every rank).** (*) holds for reduced pairs with L for which |y|=1.

*Proof.* Let sigma(g)=w. By Theorem 1.1, W=g+{w} and w is simple, so y={2w}. Let [z]=[z'], g1 in z, h1 in z', sigma(g1)=sigma(h1). If w is in g1, then
sigma(g1) exceeds w (by a nonzero vector of N^c); if w is not in h1, then h1 is contained in g and sigma(h1) <= w coordinatewise. So w is in both or in neither, and the
coordinate of w is 0 in every generator of V, but it is 1 in c({w})-c(g). QED

## 1. Reduction to a finite search

**(a) Shapes.** Suppose (*) fails for g, w. Some realization R0 has a class containing g. By Theorem 1.1 this class is T=g+{w}, |T|>=3, w is simple,
and all classes have at least two elements. The rank is the sum of (|class|-1), so in rank r<=4 the sizes (|T|; others) are

(3;), (3;2), (4;), (3;3), (3;2,2), (4;2), (5;).

So |W|<=7 and |y|<=3. Up to renaming the values there are 2, 9+3, 16+43+16+5 patterns of (g; other classes) with letters for the values.

**(b) Generic values.** By Theorem 2.1 we may replace the values so that their relations are exactly V=V(W,y); then V contains c({w})-c(g), and nothing else changes.
So the numerical values disappear: a counterexample is a pattern R0 with a subspace V of Q^d (d = number of letters) such that, with `equal' meaning
`equal modulo V', L holds and V is its own fibre span; moreover V^perp contains a positive vector.

**(c) Obstructions persist.** For a subspace U let the realizations over U be the partitions of W into |R0| classes whose sums agree modulo U with those of R0. If
U is contained in V, realizations over U are realizations over V, and equalities modulo U hold modulo V. So if one of the following happens for U, no larger V is a
counterexample: two letters equal or a letter 0 modulo U; a realization over U with a one-element class; a group g' in a class T' of a realization over U
with g' = w' modulo U, unless T'=g'+{w'} and w' is simple. (Theorem 1.1: these are all violations of L.)

**(d) The search reaches V.** Start with U = <c({w})-c(g)>. While U != V one of two steps enlarges U inside V:

1. some realization R' over V is not one over U: add the differences of the classes of R' and R0, matched as over V;
2. otherwise U and V have the same realizations, hence the same families D. As V is its own fibre span, some generator c(g1)-c(h1) with g1 in z, h1 in z', [z]=[z'] over V is
   not in U. By L, z and z' have equal contents, and equal rank then gives equal numbers of groups; add the differences for a matching of z and z' with equal sums over V that contains
   the pair (g1,h1).

The dimension grows each time, so the process ends at V. The program branches over all partitions with classes of size >=2 and *all* matchings in 1, and over all pairs of
families with equal content and all matchings in 2; it drops U only for the reasons in (c). Thus every counterexample V is visited. At each visited U the
program tests whether c({w})-c(g) lies in the fibre span of the generic pair of U. Positivity is not used to prune, only to classify failures.

## 2. Result (`rank4L.py`)

| rank | shape | patterns | accepted spaces U | (*) fails |
|---|---|---|---|---|
| 2 | (3;) | 2 | 2 | 0 |
| 3 | (3;2) | 9 | 15 | 0 |
| 3 | (4;) | 3 | 3 | 0 |
| 4 | (3;3) | 16 | 63 | 0 |
| 4 | (3;2,2) | 43 | 534 | 0 |
| 4 | (4;2) | 16 | 113 | 0 |
| 4 | (5;) | 5 | 102 | 0 |

(Rank 1 has no T with |T|>=3.) The time is about 10 seconds. QED

*Arithmetic.* Subspaces are kept in reduced form modulo p=2^61-1. The generating vectors have at most seven coordinates and entries of absolute value at most 7, so all minors are far
below p (Hadamard: less than (7 sqrt 7)^7 < 10^9), and ranks and memberships modulo p are those over Q. Equalities modulo U are read off at a
random point of U^perp mod p, so a true equality is never missed. A false one could only do harm by pruning, and before every pruning the equalities used (the
realization and g'=w', or two letters equal, or a letter 0) are confirmed by exact membership in U (assertions; none failed). So the result does not depend on the random points.

## 3. Checks

- *Without L.* In rank three without the pruning by L, the program finds 13 failures of (*), 5 of them with positive values, for example R0={pqw,ab}. So the search can find failures.
- *Known failures.* The pairs of ranks six (9 blocks) and seven (Example 3.1 of `propL.md`, 10 blocks) are accepted by the test for L, and the failure of (*) is detected.
- *Completeness against data (`rank4cov.py`).* For all reduced non-sum-free pairs with L with values 1..10, at most 7 blocks and rank at most four, and all g, w with
  sigma(g)=w (12,224 cases), the space V(W,y)+<c({w})-c(g)> computed from the values is among the accepted spaces. None is missing. (The argument in (d) applies to these spaces too.)

## 4. Consequence and what is left

Let P=[W,y] have L, any rank, and let x be an element of rank at most four. The lower interval of x, with the unmerged entries removed, is a reduced pair with L, so it has a
sum-free model with the same diagram. Therefore the computer-assisted statements of paper 6 about *diagrams of single lower intervals of rank at most four* (Theorem 9.30 in the form "isomorphic intervals have
isomorphic diagrams", and Proposition 9.43) hold with L in place of sum-free. This does not yet cover

- statements about a larger interval that use sum-freeness outside such a lower interval (Theorem 4.1 for |T|>=6; Theorems 3.3 and 3.5 in general; Section 9 from 9.46 on);
- Proposition 9.60, whose conditions (U1)-(U3) speak about the entries of W outside the core; it has to be read again.

Rank five is open. A partial run (`rank5L.py`) found no failure in the shapes (3;4) and (4;3) (complete, 29 and 31 patterns), in 27 of 29 patterns of (5;2), and in 12 of the 137 patterns of (3;3,2); (6;) is
Proposition 2. The shapes (4;2,2) and (3;2,2,2) and the rest of (3;3,2) were not finished. The smallest known failure of (*) has rank six.
