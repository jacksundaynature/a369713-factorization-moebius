# Referee report on ANS-350 (remaining computer-assisted inputs of Theorem 9.84)

Referee: Claude, 2026-12-23, written 23:44 JST. Programs in [`v26/rank4/`](../scripts/general-intervals/v26/rank4/). They are the referee's own: `r4.py` builds the diagram D -> P from the definitions, using [`graph_core.py`](../scripts/general-intervals/v26/rank4/graph_core.py). Run with PYTHONHASHSEED=0.

## Summary

| Section | Verdict |
|---|---|
| 1 Notation/inputs | CORRECT |
| 2 R2 (marks outside C1..C5) | **CORRECT**. All tables and selectors reproduced by computation (Section B). Minor remarks R2-a..c |
| 3.1-3.6 R3, n = 4, 5 | CORRECT. 3.1 and 3.6 have small presentation gaps (G3-1, G3-2), filled below |
| 3.7 R3, n = 6 | **WRONG step + GAP.** The claim that the source U(T) is value-injective is false for a^4b^2 and for a^4bc (explicit counterexamples). The closing appeal to [P5, Thm 2.14] is invalid. The conclusion (no n = 6 case) is still true: a hand repair is given in Section C |
| 4 R4 ((C1)-(C4)) | **CORRECT** |
| 5 R1 reduction, 5.1, 5.2 | CORRECT. (14) is a restatement of Theorem 9.41(3). The 5.2 example checks out |
| 6 Remaining dependence | CORRECT. R1 is still computer-assisted, as the answer itself says |

With the repair of Section C, R2, R3 and R4 are proved by hand, using [P5] and the hand inputs that ANS-350 lists. R1 remains the only computer-assisted input.

## A. Section-by-section

### Section 2 (R2): CORRECT

2.1. The four cases are exhaustive. The value multiset of t is {2c,3c} plus the remaining singletons. The top merges two of these values, and reducedness removes unused singletons. In case 4 the reduction to C1..C5 for p+q != 2c is ANS-349. It was recomputed in the review of ANS-349 for all 108,956 residual-pair presentations in the range below, with no exception.

2.2. The completeness argument is right. A pair of sum 3c needs a value 2c, c+x or c+e, which sum-freeness forbids. A four-entry group of sum 3c is ccxh or cceh, which needs x+h = c or e+h = c. Then the sub-multiset xh (resp. eh) of j lies in M, and its sum c is in W, against sum-freeness. The triples of sum 3c are ccc and cxe only. The coatom tables, the atom counts and the identifications k+j = m+f and u+m = k+g all agree with the computation.

2.3, 2.4. Correct. The cross-edge graph (3) has cross-degrees (3,1,1) on each triple, and the mark has degree 3. Checked in all 896 presentations.

2.5. Correct. The images of w0 = <ccch> and v0 = <cxeh> are forced to be simple four-entry groups, and the target is then an unprotected 3c-attachment, by the argument given. Both selectors were checked.

- R2-a (wording). It is not said explicitly that the source and the target are in the same subcase (h new or h = x/e). This follows from the type of the lower interval of v0: abcd versus aabc.

2.6. Correct.

- R2-b. "Attachment h = x/e has five atoms and an E coatom" also describes the unprotected 3c-attachment with h = x/e. Its signature is (|P| = 25, 5 atoms, coatoms Delta, E, 3F, aaab, aabc). The rows are separated only because the 3c-attachments were excluded first, by the absence of an aabc/abcd coatom. The text does say this. A reader should keep the order of the two steps.
- R2-c. As in ANS-349, the fact that every Delta element has a presentation c^3xe with {2c,3c} is inherited from ANS-349. My `marks()` routine asserts it for every Delta coatom met (19,123 intervals), with no failure.

### Section 3.1-3.6 (R3, n = 4, 5): CORRECT

- G3-1 (3.1, "two values in five entries"). The text does not say why a first collision cannot have rank at most two. It follows from Lemma 2.5 and the sketch of Theorem 9.27(1). Merged sums are not values of W, so two families with equal values have the same content and the same merged sums. Two pairings of four entries with the same two sums coincide (a+b = a+c forces b = c). Rank three is then Theorem 9.13: classes 2+3, and a one-entry class is excluded by sum-freeness. With two values, no two distinct disjoint pairs have equal sums. The same remark covers (4).
- Recognizable-pair cancellation. This is fine when G contains entries equal to those of pi. A split pi and a copy of pi inside G give the same multiset partition, so the cancellation is well defined.
- 3.2. The deletion lists (6) and (7) are right. For n = 5: (2,2,1), (2,1,1,1) and (1^5) have two deletions outside {aaaa, aaab}. For n = 6 the table for n-1 = 5 is {aaaab} only. Monochromatic T is handled by (ii) of the paper.
- 3.3, 3.4, 3.5. Checked line by line; correct. In 3.4 the cases G = d^4 and G = d^3e cover both possible type-A letters. In the all-type-B case, the forms (8) are exactly the one-merge coarsenings of {dd,ddd}, and the argument proves uniqueness of the top from whichever form occurs.
- G3-2 (3.6, order of the argument). "A Delta coatom of the target can occur only when (10)" uses that every coatom has a representative refining {G,pi}. That holds only once the top is known to be unique. The fix is a reordering. First, (10) is excluded independently: it gives the second top realization {d^4,ef}, hence the one-atom coatom <d^4>, which U(a^3bc) lacks. Next, the table proves top uniqueness. Its rows de, df and ef use only the atom bound, and row dd uses only that (10) fails. Every coatom then refines {G,pi}, which contains no cube. So the target has no Delta coatom, and by (4) the source is value-injective. All the pieces are in the text; only the order must change.
- Because the target was obtained from the type-A deletion, P5 Thm 2.14 applies to U(G) and U(T-w). The (c) exception there is not sum-free on either side. This is correctly used for (2,2) and (2,1,1).

### Section 3.7 (R3, n = 6): WRONG step, conclusion true

**(i) GAP: several representatives of Z.** "Apply one split to the prescribed representative R" assumes that the type-B image Y = [{pp,p^3q}] lies below R. In fact the family {pp, p^3q, h} only refines some representative R' of Z, with the same content and sums as R. Fix: R' is {pph, p^3q} or {pp, p^3qh}.

- {pph, p^3q} is impossible. sigma(pi) would be 2p+h or 3p+q, and every pair of p^5qh with such a sum forces equal letters or a forbidden sum (q = p+h, q = 2p, h = 3p, h = 2p+q).
- For {pp, p^3qh}: sigma(pi) = 3p+q+h is too large for a pair, so sigma(pi) = 2p, and pi = pp or pi = qh with q+h = 2p.
  - If pi = pp, then G = p^3qh, which is (12).
  - If pi = qh, then G = p^5. This is the a^5b pattern. Here h is new, and the down-set of Z has the four atoms pp, qh, pq, ph, against two for U(a^5b).

So (12) holds, and a^5b is excluded.

**(ii) WRONG: "The source is also value-injective."** This is false for both remaining patterns. Counterexamples (sum-free in the sense of Definition 2.4):

- T = {2,2,2,2,3,3}: {2222, 33} and {222, 233} both have the sums {8,6}.
- T = {3,3,3,3,4,5}: {3333, 45} and {333, 345} both have the sums {12,9}.

Both were confirmed with a separate short program (`r3chk.py`) that uses only the definition: multiset partitions and their sums. |U(T)| is 28 and 37 instead of 29 and 38. In general U(a^4b^2) fails to be value-injective exactly when 2b = 3a, and U(a^4bc) with b+c != 2a fails exactly when b+c = 3a. The "more direct" justification ("the exchange forces a forbidden value to be a sum of copies of the other") is wrong: 3a = 2b is not forbidden.

So [P5, Theorem 4.1], which compares V_B with formal down-sets, cannot be applied to these U(T). The last paragraph does not help. [P5, Thm 2.14] classifies upper intervals [x,1] against each other. The formal down-set of a two-member family is not an upper interval. The conclusion it is used for ("U(T) is value-injective") is false anyway.

Sizes alone do not separate the cases. The non-value-injective U(T) have exactly the rank profiles of the target down-sets: [1,3,7,10,6,1] and [1,4,9,14,8,1]. The two posets are nevertheless not isomorphic (direct test, `r3iso.py`, four value choices each). A repair is given in Section C.

### Section 4 (R4): CORRECT

- 4.1. Both observations are correct. A rank-three element with three lower covers is <u^3v>, {T,m} with T of two values, or three pairs. Their simple rank-two lower covers with two atoms number 1, 1 and 0.
- (C1). Correct, for every h. Lemmas S, V and M only use the down-set of a rank-three element below the top, so they apply with R = {Q,h}. For Q in {aabb, aabc, abcd}, the shapes are outside X' and outside E4. So the argument of [P5, Lemma 6.2] (P5 Thm 4.1 plus [P4, Thm 1.1(a)]) applies to the restriction to the down-set of <Q> and needs no normality.
- (C2). Correct.
  - All listed source families are in normal form; checked against Definition 1.0' one by one.
  - The target w = gamma(y) must be normal. By [P5, Thm 1.1], N(w) is gluing-equivalent to y. Normalization strictly increases the number of members. The four rows of the table are right. For the row {ab,abc,F}, note that a gluing may send a degree-two block to a square. But ab, and F when F divides abc, lie in the block abc of degree three, where the gluing is a colour bijection, so their images are nonsquare. A component not containing ab is independent of the tested element.
  - The twin analysis is right. {ab,ab} is no twin. A crossing at the pair (<a^3>, {aa,aa}) needs <a^3> in the source down-set, and Proposition 6.6 then restricts the component. A crossing at (<a^4>, {aaa,aa}) needs a^4 to divide a member.
- 4.4. The table agrees with the explicit R2 map of [P5, Thm 5.2]. The map is an involution on <u^3v> and <u^2,u^2v>, and sends <u^4> to <u^2,u^3>. The uniqueness of the isomorphism from V(u^4v) to the down-set of <u^2,u^3v> is the count "1/1" in the proof of Thm 5.2.
- (C3), (C4). Correct. Every restriction used (t1, <aaaab>, <aaabbb>, <Q>, {aa,aa,aa}) is to an element strictly below y, so the "proper part" form suffices. The list of upper covers of a cube (2, 3, 2 lower covers) is right.

### Section 5: CORRECT

- (14) is the content of Theorem 9.41(3); the reduction is a restatement, not a new reduction. One input should be named explicitly: "the hand rank-three models lift its restrictions" means that every isomorphism between rank-three reduced sum-free intervals lifts, except those that move a Delta mark. For the classes with rho = 2 other than Delta (types A, B/C, E and the three-pair class), this should be cited from ANS-349, or proved. Proposition 9.43, which states it, is computer-assisted.
- The citations in 5.1 (`lifting.md:9, 43, 188, 297`, `branch.md:43-47`) say what ANS-350 claims.
- 5.2 is correct. The proper ideal of {aaa,aaa} has exactly the five listed elements. u and v are twins (both cover aa and lie below w). Swapping them is an automorphism. The only partition fails (A) at v = {aa,aa}. The extension R -> R works because w is the unique lower cover of R. W = a^6, y = {3a,3a} is reduced and sum-free, with no Delta.

## B. Computations (range as for ANS-349: c <= 16, 1 <= x < c, e = 2c-x, pairs p <= q <= 48, attachments h <= 48)

`r2chk.py` (2 parts, 11 s and 12 s) and `r2iso.py` (9 s and 12 s). For each presentation the programs compute:

- the realizations;
- the coatom types (Theorem 9.27 signatures) and the atom count;
- the actual mark of every Delta coatom, read from D (the pair xe in the representative {ccc, xe});
- the ANS-350 selector of the row, compared with the actual mark;
- whether all automorphisms of P preserve all marks.

`r2iso.py` then checks, for each row, that every presentation is isomorphic to the first one, and that every isomorphism from the first one preserves the marks. This covers all isomorphisms between any two presentations of the row.

| Row | Presentations | |P| | atoms | coatom types | realizations | selector = mark | Aut preserves | all isos from rep preserve |
|---|---:|---:|---:|---|---:|---|---|---|
| 2c-attach h=c | 112 | 14 | 4 | Delta, 2H | 1 | 112/112 | yes | yes |
| 2c-attach h=x/e | 219 | 24 | 5 | Delta, E, H, aaab, L, F | 2 | 219/219 | yes | yes |
| 2c-attach h new | 4,378 | 28 | 7 | Delta, T_BC, 2H, J, 2F | 2 | 4,378/4,378 | yes | yes |
| residual xe | 112 | 19 | 4 | Delta, L, H, 2F | 2 | 112/112 | yes | yes |
| residual new, p+q=2c | 896 | 31 | 7 | 2 Delta, T_A, 5F | 3 | 896/896 | yes | yes |
| 3c-attach h=x/e | 214 | 25 | 5 | Delta, E, 3F, aaab, aabc | 2 | 214/214 | yes | yes |
| 3c-attach h new | 4,327 | 33 | 7 | Delta, T_BC, 3F, 2J, aaab, abcd | 2 | 4,327/4,327 | yes | yes |
| 3c-attach h=c (protected) | 112 | 22 | 4 | Delta, F, H, V, 2 aaab, aabc | 2 | (9.51(a)) | yes | yes |
| merged core {5c} (protected) | 112 | 20 | 4 | Delta, 2F, 2 aaab, aabc | 1 | (9.51(a)) | yes | yes |

The attachments total 9,362, as in the review of ANS-349. There were no exceptions. The nine signatures are pairwise different, which confirms the row separation of 2.6 in this range. This is a finite check; it is not used as a proof of R2.

Section 3 (`r3chk.py`, `r3iso.py`, `r3lc.py`): the two counterexamples above, the rank profiles, the non-isomorphism, and the coatom lower-cover counts used in Section C:

- U(a^4b^2) has the counts [2,4,4,5,5,5] when 2b = 3a and [2,3,3,4,4,5,5] otherwise.
- The down-set of [{pp,p^3q^2}] has [3,3,4,4,5,5].
- U(a^4bc) has [4,4,4,4,4,6,6,7] when b+c = 3a and [3,4,4,4,4,4,4,6,7] otherwise (9 coatoms).
- The down-set of [{pp,p^3qr}] has [3,4,4,4,4,4,6,7] (8 coatoms).

## C. Repair of 3.7 (hand proof; the counts above only confirm it)

After (i), the target down-set of Z is value-injective, by the cancellation argument of ANS-350. Hence it is isomorphic to the formal down-set of R, with R = {pp, p^3q^2} or {pp, p^3qr}. Lower covers of an element are the values of the one-group splits of its representatives. Splits of one representative have pairwise different values in rank three, unless there is a Delta collision.

**T = a^4b^2.** Let X = [{aab,aab}], a coatom of U(T).

- Any representative of X has two groups of sum 2a+b. A group containing both b's would need a = b or b = 2a, so X has the single representative {aab,aab}.
- Its splits {aa,aab} and {ab,aab} have different sums. So X has exactly two lower covers, for every sum-free value choice.
- The coatoms of the formal down-set of {pp, p^3q^2} are <p^3q^2>, {pp,ppqq}, {pp,pppq}, {pp,pp,pqq}, {pp,pq,ppq} and {pp,qq,ppp}. They have 5, 5, 4, 3, 4 and 3 lower covers.

An isomorphism preserves the number of lower covers of coatoms, so no isomorphism exists.

**T = a^4bc.** First, b+c != 2a. Otherwise the source has a rank-three element of type Delta, while every rank-three lower interval of the value-injective target is value-injective.

The rank-four formal families of a^4bc are:

- <a^3bc>, <a^4b> and <a^4c>;
- {aaaa,bc}, {aaab,ac}, {aaac,ab}, {aabc,aa}, {aab,aac} and {aaa,abc}.

Families with equal values have equal content (Lemma 2.5), so the three simple ones collide with nothing. I compared the sums of all 15 pairs of the six two-group families. Every equality forces a = b, a = c, a forbidden sum (b = 2a, c = 2a, c = 3a, c = a+b, a = b+c), or b+c = 2a, except one: {aaaa,bc} and {aaa,abc} have the same sums iff b+c = 3a.

- If b+c != 3a, then U(T) has 9 coatoms. The formal down-set of {pp,p^3qr} has 8. So they are not isomorphic.
- If b+c = 3a, the coatom [{aaaa,bc}] has the six lower covers {aaaa}, {aaa,bc}, {aa,aa,bc}, {aa,abc}, {aaa,ab} and {aaa,ac}. Their values are distinct: compare contents, and for the two with content a^3bc compare the sums {3a,3a} and {2a,4a}. Every other coatom has a unique representative with at least 4 splits (7, 4, 4, 4, 4, 6 and 4). So U(T) has no coatom with exactly 3 lower covers. The coatom {pp, ppp, qr} of the target has 3. So they are not isomorphic.

This excludes all three six-entry patterns, and Theorem 4.1 for n = 6 follows without the computation. I tried to break each step. The checks in Section B (the counts for six value choices) agree with the proof.

Status: R3 is proved by hand plus [P5] once 3.7 is replaced by (i) and Section C. As written, ANS-350's 3.7 does not prove it.
