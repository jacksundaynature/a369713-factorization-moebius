# Conjecture 9.39 in rank seven: reduction to pairs with a free mark, and completeness of the enumeration (2026-12-23)

Notation and results of paper 6 (`papers/general-intervals/paper.md`) and of the proof for rank six (`scripts/general-intervals/rank6/PROOF.md`,
cited as [P]: states (m,V,E), admissible, compatible with a pair T, key, Lemmas 1, 4, 5, Theorem 2). r is the rank. For claims about the supplied implementation and its
output, r is in {5, 6, 7}. The rank-seven conclusion uses r = 7. The program is `enumD.cpp`; it is
`enum6.cpp` of [P] with other start states and one additional test. The steps, keys, checkpoints and arithmetic are unchanged.

[A14] is `reviews/ANS-332-codex-unprotected-marks.md`, [U] is a note by Anthropic Claude on unprotected elements of type Delta.

## 1. Which pairs are needed

Let t be an element of rank three of [W,y] with lower interval of type Delta. By Theorem 9.27 and Proposition 9.40, t = W0 + {2c, 3c} as a multiset of values, where
W = c^3xe + W0 and x + e = 2c, c, x, e different, and t has exactly the two families {cc, cxe}, {ccc, xe}. Call t *protected* if (a) or (b) of Theorem 9.51
holds:
 (a) there is a group c^2xe; equivalently there is s with [0,s] of type V_(2,1,1) above the same atoms as t;
 (b) some z covering t has [0,z] not isomorphic to any of C1, ..., C5.
Both are properties of the poset [W,y] and t.

**Lemma A.** If Conjecture 9.39 fails in rank r for the pairs T, T', that is, their intervals are isomorphic and their diagrams are not, then both T and T' have an
unprotected element of type Delta.

*Proof.* Let beta be an isomorphism of the intervals. It maps elements of type Delta to such elements, and protected ones to protected ones, as protection is a property of
the poset. If all elements of type Delta of T were protected, beta would preserve all marks (Theorem 9.51) and lift to the diagrams (Theorem 9.49).
So T has an unprotected element, and its image under beta is one of T'. []

So it is enough to enumerate a set of types that contains all types with an unprotected element of type Delta, and to compare diagrams for all types of this set
with isomorphic intervals.

## 2. Free elements

Call t *free* if
 (F1) c^2xe is not a group;
 (F2) no element of [W,y] arises from t by merging the entry 2c, or the entry 3c, with another entry of t (each other, or an element of W0);
 (F3) no element of [W,y] arises from t by merging two elements u, v of W0 with u + v = 2c, except u = v = c.

An element that covers t arises by merging two entries of t, and the two entries are determined by the element.

**Lemma B.** An unprotected element of type Delta is free. (Computer-assisted.)

*Proof.* (F1) is the failure of (a). Let z be a cover of t that violates (F2) or (F3), and let (C, s) be the reduced sum-free pair of [0,z] (Proposition 9.40). We
must show that [0,z] is not one of C1, ..., C5. If 2c and 3c are merged, then c^3xe is a group, and so is c^2xe, against (F1). If 2c or 3c is merged with w in W0, then
C = c^3xe w has six elements and s two. If z violates (F3), then C = c^3xeuv, s = {2c, 2c, 3c}, u + v = 2c, u, v different from c. In all these cases (C, s) is a reduced sum-free
pair of rank four in which t is covered by the top. (Computer-assisted.) The complete list of the 473 types of rank four contains 20 types with an element of type Delta (its covers are
then the top only). In 10 of them the top arises as in (F2) or (F3) or by merging 2c and 3c; their intervals have 14, 19, 20, 22, 24, 25, 28, 31, 31, 33 elements, and none is isomorphic to C1, ..., C5. In the
other 10 the top arises from u, v in W0 with u + v different from 2c, or u = v = c, and the interval is one of C1, ..., C5. []

This is one direction of an equivalence: an element of type Delta is unprotected if and only if it is free. The equivalence was derived twice independently, in [A14, Sections 1.3, 1.4] (an exact symbolic case distinction by linear
algebra, without a list of types) and in [U, Theorems 1, 2] (from the complete list of the 473 types of rank four). Both depend on a finite classification in rank four: the first on the five exceptional classes and Proposition 9.32, the second on the list.
The count above was made again for this proof, from the list and with other programs. For all 568 elements of type Delta in rank five and all 62,789 in rank six the equivalence agrees with the definition.

**Lemma C.** If t is free, then y = y0 + {2c, 3c}, where y0 is a partition of W0 into k - 2 classes with at least two elements each. Hence r + 3 <= n <= 2r - 1.

*Proof.* t <= y, so the entries of y are sums of the parts of a partition of the entries of t. If 2c or 3c were in a part with another entry, merging these two entries would give an element of
[W,y], against (F2). So 2c and 3c are entries of y, and the rest of y comes from a partition of W0. A part with one element would be a value in W and in y,
which is impossible for a reduced pair. The rank of (W0,y0) is r - 3 = |W0| - (k-2), and k - 2 <= |W0|/2; r > 3 gives |W0| >= r - 2 and
|W0| <= 2(r-3), and n = |W0| + 5. []

## 3. The enumeration

*Start.* For every m, all c, x, e with m_c >= 3, x < e different from c, and all partitions E0 of W0 = W - c^3xe into k - 2 classes with at least two elements, the program offers the state
(m, V, E) with V = <x + e - 2c>, E = {cc, cxe} + E0.

*Test.* A state is discarded if the generic pair of (V, E) has no free element of type Delta. (The program looks for all c, x, e with x + e - 2c in V such that both families {cc,cxe}, {ccc,xe} are in D and
2c, 3c are in y, and tests (F1)-(F3) in D. A part of the test is made when a state is offered, the rest when it is processed; states discarded there have no children and are not written.)

**What the test does not say.** It is *not* true that a state without a free element has no descendants with one: adding relations can make x + e = 2c true, or create one of the two families, and so
create new elements of type Delta. A discarded state may therefore have descendants whose types are wanted. The proof does not say that nothing wanted lies below a discarded state. It says that each wanted type T is reached
by a path on which a chosen free element t of T is present from the start state on; on this path no state is discarded.

**Definition.** Let T be a pair with positive integer values and t a free element of T of type Delta, given by c, x, e. A state (m,V,E) is *good for (T,t)* if
 (G1) V is contained in V'_T and E is in R(T) (that is, the state is compatible with T);
 (G2) x + e - 2c is in V;
 (G3) R(V,E) has a member of the form {cc, cxe} + E0 (E0 a partition of W0); then {ccc, xe} + E0, which has the same sums modulo V, is a member as well.

If T has several free elements, t is any one of them, fixed for the whole argument. Nothing is required of the others: they may be absent, or protected, in the states on the path.

**Lemma E (adding relations only destroys freeness).** Let (m,V,E) be good for (T,t). Then t is an element of type Delta of the generic pair of (V,E), and it is free there.

*Proof.* Let S be the generic pair. By [P, Lemma 1], R(S) is contained in R(T); so M(S) is contained in M(T) and D(S) in D(T); and sums of sub-multisets of W that are equal modulo V are equal at T.
By (G3) the families {cc, cxe}, {ccc, xe} are in D(S); by (G2) they have equal values. Their common value is t = W0 + {2c, 3c}. A further family with this value in S would have it in T, where there are only two.
So the lower interval of t in S is that of these two families, of type Delta. Now suppose that one of the conditions fails in S.
 * (F1): c^2xe is in M(S), hence in M(T).
 * (F2): some family f in D(S) has the value t with 2c (or 3c) and another entry replaced by their sum. f is in D(T) and has there the value t with the same two entries replaced by their sum.
 * (F3): some f in D(S) has the value t with u, v replaced by u + v, where u + v = 2c modulo V, and u, v are colours different from c. Then u + v = 2c at T, f is in D(T), and u, v are still different from c, because different colours
   have different values at T.
In each case the same condition fails for t in T, a contradiction. []

So each of F1-F3 is violated by the presence of a family together with an equality of sums, and both persist when relations are added. The *existence* of an element of type Delta has the same direction (families and
equalities appear and do not disappear): it can begin at a later state, but once t is there it stays; and (G2), (G3) put it into the start state.

**Lemma F (start).** Let t be a free element of type Delta of T. Then a start state is good for (gamma T, gamma t) for a renaming gamma.

*Proof.* By Lemma C, y = y0 + {2c, 3c} with a partition E0 of W0 with sums y0 into k - 2 classes of size >= 2. So E = {cc, cxe} + E0 is a realization of T. After a renaming, m is one of the enumerated vectors, and x < e, which is
no restriction because t does not depend on the order of x and e. The program offers (m, <x + e - 2c>, E) for all choices of c, x, e and E0, so for this one. (G1): x + e = 2c holds at T. (G2), (G3) are clear. []

No other property of T is used, in particular not the number of its elements of type Delta.

**Lemma G (goodness is preserved).** Let (m,V,E) be good for (T,t).
 1. If (m,V2,E2) has the same key, it is good for (gamma T, gamma t) for some gamma.
 2. If V < Z, Z is contained in V'_{pT} for a permutation p with pV = V and pE = E, then (m,Z,E) is good for (pT, pt).

*Proof.* 1. By [P, Lemma 4 and its proof] there is gamma with gamma V = V2 and gamma R(V,E) = R(V2,E2), and the second state is compatible with gamma T. (G2) and (G3) are carried over by gamma. 2. E = pE is in pR(T) = R(pT), so (G1) holds.
p maps V and R(V,E) to themselves; so p(x + e - 2c) is in V, hence in Z, and the image under p of the member in (G3) is in R(V,E), which is contained in R(Z,E). []

**Theorem D.** For r in {5, 6, 7}, suppose the supplied program is run to completion for every r + 3 <= n <= 2r - 1 and every 3 <= d <= n - 2. Then every type of rank r with a free element of type Delta occurs in the
combined output.

*Proof.* Let T and t be as in the definition. By Lemma F and Lemma G.1 a retained state is good for a renaming of (T,t): the offered start state is not discarded by Lemma E, and it is retained or has the key of a retained state.
Let a retained state be good for a renaming of (T,t), which we call (T,t) again. By Lemma E it is not discarded when it is processed, so it is written and its children are computed. If its type is not that of T,
the proof of [P, Theorem 2] gives a child space Z as in Lemma G.2; if Z is dropped as not minimal, a child Z1 with V < Z1 contained in Z has the same properties [P, Section 6]. By Lemma G.2 the offered state is good for (pT, pt), by Lemma E
it is not discarded, and by Lemma G.1 it, or the retained state with its key, is good for a renaming of (T,t). Its space has larger dimension. So after finitely many steps the type is that of T, and this state is written. []

The program does not record from which c, x, e a state came. It keeps a state if *some* free element exists. For good states one exists by Lemma E, so this is enough, and it can only keep more than necessary. The test in the program uses in addition that
2c and 3c are entries of y; for good states this follows from (G3), as all members of R(V,E) have the same sums modulo V.

## 4. Conclusion

If for all types in the output, grouped by the invariant h_I of the interval, types with isomorphic intervals have isomorphic diagrams, then Conjecture 9.39 holds in rank r, by Lemmas A, B and Theorem D. The comparison is that of
[P, Section 11], with [P, Section 9] for the hashes.

## 5. Checks

Result for rank seven (n = 10, ..., 13, all d): 6,986,212 states, 6,747,768 types, 4,013,276 isomorphism classes of diagrams and as many of intervals (among these types), no two
non-isomorphic diagrams with isomorphic intervals. 821,612 groups with equal h_I contain at least two types (3,556,115 types); 11 of them contain two classes of diagrams, and in these the intervals are not isomorphic.

These are tests, not parts of the proof.
 * Ranks five and six: the output has 224 and 16,663 types; these are exactly the types with an unprotected element found in the complete lists for these ranks, by a test against the definition (group c^2xe,
   intervals of all covers compared with C1, ..., C5).
 * A search without the enumeration (`brute7.cpp`: numerical W = c^3xe + W0, y = {2c,3c} + y0, unprotected elements by the definition): rank five, values <= 9: 183 types; rank six, values <= 11: 6,775; rank seven, all values
   <= 7, and random choices with values <= 14: 48,265 types. All are in the output. Types and the tests of isomorphism with C1, ..., C5 are computed by the same functions as elsewhere.
 * 30,170 random types of the output of rank seven: all have an unprotected element by the definition.
 * Another program (Python) confirms for the 11 groups with two classes that diagrams and intervals are not isomorphic, and for 150 random groups (at most 4 types each) that the diagrams are isomorphic.
 * The referee (`reviews/ANS-333-codex-rank-seven.md`) repeated the comparison for ranks five and six, recomputed 149 states of rank seven from all 30 pairs (n, d) from the definition, found all 1,830 types of a complete
   search with values <= 6 in the output, and recounted all tables. The complete enumeration in rank seven was not repeated.
 * A first version of the test (F3) compared lists of sums in the wrong order and kept 1 and 92 types too many in ranks five and six; this was found by the first check and corrected before rank seven was run.
