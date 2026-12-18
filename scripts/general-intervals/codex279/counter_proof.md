# Hand proof of the rank-five counterexamples

The seven small pairs, their complete realizations and all counts are in
`counterexamples.log` / `small-counterexamples.json`. Cases A,B,C are the
three disconnected isomorphism classes of the census. Every displayed
pair has two realizations with DISJOINT sets of admissible groups.

Write X=C3 x B3 (24 elements) and Y=B5 (32 elements), where C3 is the
three-element chain. Write H(S,T) for the horizontal sum: identify only
the two bottoms and the two tops of S,T.

## Completeness of the seven realization lists

All nine-block pairs have four top entries, so reducedness forces exactly
one triple and three pairs. All ten-block pairs have five top entries,
so every class is a pair.

A9: the class of sum 6 is either 114 or 33. In the first case the two
classes of sum 10 are 37,37, leaving 99. In the second case they are
19,19, leaving 477.

B9a: the class of sum 6 is either 114 or 33. The first leaves the pair
classes 38,38,7,10. In the second case the two classes of sum 11 must be
1,10 and 4,7, leaving the triple 1,8,8. No triple sums to 11.

B9b: the class of sum 8 is either 26 or 44. The first then forces
36,46,477; the second forces the triple 666, then 27 and 37.

C9: a class of sum 6 is 15,33, or 123. The triple 123 leaves no way to
make 9. After 15, the classes of sums 9 and 10 must be 27 and 37,
leaving 388. After 33, choosing 27 for sum 9 leaves no class of sum 10;
thus 18 and 28 are forced, leaving 577.

For A10, B10 and C10 use the first class, of sum 6. It is either 15 or
33. For A10, these choices respectively force
  77,99,3,13,3,13; or 7,9,7,9,1,13,5,13.
For B10, the class of sum 8 is respectively 35 or 17, after which the
two classes of sum 14 and the class of sum 18 are forced. For C10 the
class of sum 8 is again respectively 35 or 17, and then the classes
of sums 12,16,18 are forced. These are precisely the printed lists.

In this paragraph notation such as 114 means {1,1,4}; commas separating
two-digit values are restored in the final answer. The ten-block W's
are odd and every group is a pair, so they are sum-free. For the four
nine-block pairs, the possible group sums are respectively:

  A9: 2,5,6,10,11,14,18;
  B9a: 2,5,6,9,11,16,17;
  B9b: 8,9,10,11,12,14,18;
  C9: 6,9,10,11,12,14,16,19.

None belongs to its W. Reducedness is immediate from the displayed y.

## Fibers and the exact order

Within each branch, group sums determine the family. The only exception
to distinct group sums is B9a's second branch, where {1,10} and {4,7}
both sum to 11; their counts are still determined by the content
coordinates 10 and 4. Thus evaluation is injective within every branch.

To test equality across branches, by sum-freeness compare content and
the multiset of group sums. Only groups whose sums occur in BOTH branches
can occur. The following elementary bounded equations have just the
zero solution and the full-realization solution:

* A9: common sums 6,10,18, with counts a,b,c. Equal content forces
  a=c and b=2a (use coordinates 4 and 1). Here a,c<=1 and b<=2.
* B9a: first-branch counts a,b,c at 6,11,17. The second branch uses
  a copies of 33, c copies of 188, and d copies of {1,10}, e copies of
  {4,7}, with b=d+e. Coordinates 4,7,10 force a=e=c=d, hence b=2a.
* B9b: counts a,b,c,d at 8,9,10,18 in the two branches. Coordinates
  2 and 3 force a=b=c; coordinate 7 gives 2d=b+c, hence d=a.
* C9: counts a,b,c,d at 6,9,10,19. Coordinates 1,2,5 force
  a=b=c=d.

For a pair-only example, equivalent families have a common complement
to top realizations (append a complement of one and cancel equal
contents and sums). Since its two realizations have no common group,
a nontrivial equivalence must therefore be between the full realizations.

Consequently all proper fibers are singletons, and only the two top
realizations are identified. Group sets of different branches are
disjoint. This also excludes cross-branch comparabilities below the top:
packing a nonempty family from one branch into a proper family from the
other would put one of its groups in both admissible-group sets.

Inside a branch, the group sets of the different factors are disjoint.
A triple aab gives B2; a triple aaa gives C3; a repeated pair appearing
twice gives C3; every other distinct pair gives B1. Hence the branch
posets are:

  A9,A10: X and X;
  B9a,B9b,B10: X and Y (possibly in reverse order);
  C9,C10: Y and Y.

Thus each case is genuinely isomorphic, not merely equinumerous:
  A = H(X,X), B = H(X,Y), C = H(Y,Y).
The rank polynomials are respectively
  2(1+t+t^2)(1+t)^3 -1-t^5,
  (1+t+t^2)(1+t)^3 +(1+t)^5 -1-t^5,
  2(1+t)^5 -1-t^5.
They give profiles (1,8,14,14,8,1), (1,9,17,17,9,1),
(1,10,20,20,10,1), and |D|=47,55,63.

The source D is the two branch posets with only bottoms identified;
the quotient additionally identifies their tops. Thus the FULL quotient
diagrams Q of Theorem 9.25 are isomorphic within each case. The known
invariant cannot distinguish these non-equivalent presentations.

## Non-equivalence: no search completeness assumption is needed

A nontrivial product of bounded graded positive-rank posets of total
rank five has connected proper part. To prove this, suppose the first
factor has an internal element a (otherwise use the second). Every
proper nonzero (x,y) with x!=0 connects in the comparability graph to
(1,0), via (x,0). Every (0,y), y!=0, connects to (0,1). The path
  (0,1) <= (a,1) >= (a,0) <= (1,0)
lies entirely in the proper part. At least one factor has an internal
element, because the total rank is five. This also handles more factors
by grouping them into two.

Each H(X,X), H(X,Y), H(Y,Y) has disconnected proper part. Hence none
admits a nontrivial P1/P2 splitting, even after any isomorphism.

Starting from any of the seven pairs, a local gluing preserves its two
realizations and the fact that they have no group in common (Definition
1.2(b)); it also preserves noninjectivity and the interval's order.
Therefore at any point reached by local gluings:

* a forward replacement is impossible: (C1) requires a common class G;
* an inverse replacement is impossible: (C3) requires common classes
  u^2 and u^(k-1)v^epsilon at the target of a legal forward replacement;
* a positive-rank splitting is impossible by the preceding product test;
* a value-injective normalization, in either direction, is impossible.

Thus an equivalence path can use only local gluings. Trivial rank-zero
factors have no effect. Local gluings compose, so it remains to exclude
a direct local gluing.

The |M| values are A9=10,A10=8; B9a=B9b=11,B10=9; C9=12,C10=10.
This separates every cross-block pair. To separate B9a and B9b, count
the atoms below simple rank-two elements. B9a's two triples both have
two atoms (aab); B9b has one with two and one with one (aaa). A local
gluing preserves simple elements, rank, and their lower intervals,
so the multisets (2,2) and (1,2) exclude it.

Hence ALL distinct listed presentations within each case are pairwise
non-equivalent under ~, although their intervals and full quotient
diagrams are isomorphic. In particular B9a and B9b refute Conjecture
9.22 with nine blocks and values in 1..10. Rank five is minimal because
the supplied results settle rank at most four.
