# Review of the extension of Theorem 9.84 to property L (ANS-353, Section 4; `qext_proof.md`)

2026-12-24, by a Claude instance. Object: [`ANS-353`](ANS-353-codex-propL.md) with [`lowrank_proof.md`](ANS-353-lowrank-proof.md) and [`qext_proof.md`](ANS-353-qext-proof.md). P = `paper.md` (v25), Lf = `lifting.md`,
B = `branch.md`, R13 = `ANS-323`, Section 3. Not independent of Codex in one respect: I wrote `propL.md`, on which the proof builds.
I did not rerun the finite tables of paper 6.

## Verdict

**CORRECT.** No step is wrong and I found no gap that needs a new idea. For two reduced L pairs, isomorphic intervals have isomorphic
diagrams, with the finite inputs of paper 6 and the rank-four statement "(*) holds" as computer-assisted dependencies.
Section 3 lists points that a written version should spell out. A direct search found no counterexample (Section 4).

## 1. Step by step

| Step | Verdict | What I checked |
|---|---|---|
| S(f) and C(f) disjoint, y and W disjoint | CORRECT | w = sigma(H) is simple, H lies in the class H+w, so another member containing w would have to fit into {w} |
| 9.40 (remove W-C(f)) | CORRECT | realizations of (C,s) = representatives of x; no singleton class by disjointness; D and fibres restrict; L is inherited |
| 9.41 | CORRECT | uses only 9.40, L for one member, and 3.3 for *formal* families |
| Cancellation lemma | CORRECT | the case {w} against H: w+I in M contains w twice |
| (*) for simple intervals U(T) | CORRECT | every generator has w-coordinate 0 |
| 3.1, 3.2 | CORRECT | H+r and H+q in M with sigma(H)=p give r=q=p |
| 4.1, n<=5 | CORRECT | both ranks are <=4, transfer by Theorem 2.1 |
| 4.1, n=6 | CORRECT | see Section 2 |
| 4.1, n>=7 | CORRECT | as in the paper |
| 3.3, 3.5 (tagged version) | CORRECT | not needed for 9.84. Same method as `thm33L.md`, Section 2; see Section 2a |
| 9.46 | CORRECT (my addition) | Codex treats only its Lemma N, which is all that 9.84 needs; the rest is checked in Section 2a |
| Lemma N (R13) | CORRECT | I went through all cases again, not only the listed lines; see Section 2 |
| Lf, Theorem B, all rows | CORRECT | numerical uses only at (F1), (F2), rows N4, N5 (letters repeated) and N10 (a), line 173 |
| Lf, Lemma A, Theorem C | CORRECT | formal families only |
| 9.49 | CORRECT | induction through 9.40; base = rank <=4 by transfer |
| 9.51 | CORRECT | (a) ranks <=3, (b) rank 4; both transfer |
| 9.60, (U1)-(U3) | CORRECT | see Section 2 |
| 9.63, 9.64 (B) | CORRECT | base table transfers; Sections 3-6 formal plus Lemma N; Sections 7-8 use (U1)-(U3), C5 and L |
| 9.66, 9.67, 9.68, 9.71 | CORRECT | only content, sums, positivity, 9.63, 9.64 |
| 9.76-9.80 | CORRECT | exchanges of groups of equal sum; classes are never singletons since y and W are disjoint |
| 9.81 (`tw.md`) | CORRECT | formal families |
| 9.82 | CORRECT | the two numerical uses (P 869, 873) are replaced; see Section 2 |
| 9.83, 9.84 | CORRECT | 9.82 is used for [0,u], which is a reduced L interval by 9.40 |

`lowrank_proof.md` was read for the definition of V and its hand part; its program was not rerun. Its result agrees with my separate
finite search in `rank4L.md`, which uses another method.

## 2. The places where something could have gone wrong

**Rule used everywhere.** H in M, sigma(H)=w in W, H contained in E in M imply E contained in H+w, and w is simple in W. (Theorem 1.1.)

**Lemma N.** Each member E of F is in M, because F has at least two members. The uses of sum-freeness are:
- Case II, no cancellation: sigma(E-w)=e in W gives w=e, but the spare e is a second copy.
- Case II, sigma(E-u-v)=e: a group E-u-v would leave two further entries in E. Same for c^(h-1) and c^(m-2) in c^m.
- Case III, x=2c or v=2c: c^2 lies in c^3 in M, so c^3=c^2+x and x=c, a contradiction.
- Case III, q=c: excluded by positivity, since every member contains c properly.
- Case III, c=v+w or c=2x: the group cvw or ccxx is in M, but c is not simple in W. (For cvw, C has at least five copies of c:
  three from the triple and two from the pairs. For ccxx also a triple occurs.)

Case I uses no sum-freeness. The final table and the realizations listed for N4, N7-N10 are unchanged.

**4.1, n=6.** Not all letters of T are equal, so at least one deletion is of type B and has shape (4,1). In each of (5,1), (4,2), (4,1,1)
some deletion is not of that shape, so it is of type A, and Z has representatives with two members only. So the content below Z is
u^5vw. (*) holds for w=v (no simple letter), w=u (V=0) and three different letters (V is spanned by at most one k u - v - w). The
transfer is then legitimate on both sides, and the table of the paper has no isomorphic pair for n=6.

**(U2).** An attachment above t in a realization gives a family of rank four that covers t. Its lower interval has a sum-free model with
the same families, t is unprotected there, and there are no attachments in the model.

**(U3) and C5.** This is the only place where a *relation* sigma(p)=2c, not only a family, must survive in the model. It does: V is
spanned by differences of all groups of equal sum in two equivalent families, not only by those of one chosen matching. With
A_t+p and B_t+p this gives c(p)-c(cc) in V. With a definition of V by one chosen matching the argument would need an extra line.

**9.82.** 2c is in y, so it is not in W and K is a group. If J contains c and J is not cc, then J-c is a group with the sum c, and c is
not simple. If J contains x and J is not xe, then J-x is a group with the sum e, so J=(J-x)+e and x=e. The same for K inside cK.

**Search for omissions.** I listed all occurrences of "sum-free", "Lemma 2.5", "singleton", "unmerged" in the four files (for `paper.md`
in lines 60-200 and 529-931) and read the proofs of the chain for tacit comparisons of a sum with an entry of W. Every use is of one of
these kinds: a hypothesis inherited by 9.40; content-and-sum comparison (this is L); a use listed above; or a statement outside the
chain (3.3-3.5 for intervals, 9.42, 9.45-9.47 (for 9.46 see Section 2a), 9.52, 9.54, 9.61, 9.69, 9.73). No use without a replacement was found.

## 2a. The gates named in `thm33L.md`, Section 5

**3.3 and 4.1 against `thm33L.md`.** For 3.3 Codex also uses tagged entries. In place of my Lemma F it argues that two splitting pairs with a common
tagged entry have the same values, so Z and Z' would agree after forgetting tags; this is valid and shorter, since only a common *tagged* entry
has to be excluded. For 4.1, n=6, the two proofs differ. I used the type-A coatom and a finite search in rank five (`rank5L.py`); Codex uses
the type-B coatom {uu,uuuv} and gets W_Z=u^5vw, where (*) is seen by hand. So the rank-five search is no longer needed.

**9.49, the families that are not in D'.** "Counting unmerged entries" has the form: a family of rank r-1 leaves at most two entries, and if it leaves two,
they merge with each other. This needs only that y and W are disjoint, which holds under L. The comparisons of realizations are equalities
of multisets of sums, with positivity. An entry of W is compared with a sum only in Lemma N (Section 2) and in three places of Lf:
- N4 (line 109): b=(u-2)a or a=(v-1)b, but W=a^(2k)b^k with k>=3, so neither letter is simple.
- N5 (line 114): b=(u-1)a, but W=g^r with r>=5, so again no simple letter.
- N10 (a) (line 173): v=2p, but p^3 is in M, so p^3=p^2+v and v=p.

**9.46.** It is not used for 9.84. Its proof (R13, Sections 4 and 5) extends as well. Section 4 is formal. In Section 5, N1-N3, N6, N7, N8 use the counting above;
N4 and N5 are as in Lf; N9 with one member cx leaves the entries a,a, which merge with each other, and then positivity decides (here b is simple, but no sum is compared
with b); N10 uses only equality of contents, which is L. With 4.1 this also gives 9.47.

**9.60.** The core and the outside values meet in (U2) and (U3). (U2) is a statement about families of rank four, and these are the same in the model.
(U3) needs the relation sigma(p)=2c in the model, see Section 2. The table of types C1-C5 by the *numerical* sum of the pair is not needed; only "C5 if and only if the
pair is cc" is used later, and this is a statement about letters. That 2c and 3c are in y follows from (U1) and (U2), hence 2c, 3c are not in W.

**9.64.** E is well defined because equality in P is equality of content and sums. Lemma 4 uses (U1), (U2); Lemma 5 exchanges ddd,uv with dd,duv (same content
and sums); Lemma 6 is the only comparison of an outside pair with the core (u+v=2c, u != v) and is (U3); in (E3) the sums {3p,2p} and {4p} differ already in number,
which L makes meaningful. No outside value is compared with a *single* entry of the core. The first such comparison in the chain is in 9.82.

## 3. Points to write out (none affects the result)

1. In 9.40 the entries of x that are values of W must not be removed as in the text of the paper; only W-C(f) may be. Codex says this.
   The first sentence of Lemma 2.5 is false under L and should not be quoted.
2. State that V is defined with all pairs of equal sum (needed for (U3)).
3. In (U2) say that "unprotected" in the lower interval of rank four follows from both parts of the definition in the large interval.
4. In Lemma N, case ccxx: say that c is not simple in W because a triple occurs.
5. 9.45, 9.52, 9.54, 9.61 and 9.85-9.86 are not covered by the text; they should not be claimed for L without a separate check.
6. The theorem is stated for reduced pairs. The reduction of an arbitrary L pair to a reduced one (ANS-353, Section 4) is correct:
   all realizations have the same singletons, and cancelling them changes neither D nor the fibres.

## 4. Direct search for a counterexample

`mark353.py`, `pair353.py` (second series: `mark353s.py`, `pair353s.py`), control `mark353ctl.py`; output `out/m353*_*.txt`, `out/pair353*.txt`.
Earlier tests (`thm33L.md`) did not contain a movable mark. The new examples are L pairs that violate (*) *and* contain an unprotected
element of type Delta: W = W1 + c^3xe, y = y1 + {2c,3c}, with W1 a known violating example, core letters shared with W1 at random, and
in part a forced relation c+x = sigma(U), U inside a class of W1, which creates realizations beside t. Realizations, D, the interval, L
and V are computed from the definitions. A lift is computed rank by rank and checked on all of D.

| | first series | second series (W1 with 744 elements, always a relation c+x = sigma(U)) |
|---|---|---|
| examples | 21 (rank 9: 15, rank 10: 6; 8,184 to 18,436 elements) | 25 (rank 9; 9,364 to 16,090 elements) |
| of these with realizations beside t | 8 | 25 |
| automorphisms tested (at most 24 for each example) | 286 | 378 |
| no mark moved: lifts | 118 of 118 | 194 of 194 |
| mark moved: does not lift itself; the exchange twist is an automorphism and the corrected map lifts | 168 of 168 | 184 of 184 |
| comparisons between different presentations: isomorphic intervals, same Q | 10 of 10 (7 with a moved mark) | 10 of 10 (5 with a moved mark) |
| violations | 0 | 0 |

Many examples repeat a type: the 33 examples with realizations beside t have 20 different triples (number of realizations, |D|, size of the interval).

Control: Delta, C1, C2, C5, Example 9.74 (a) and ({1,3^4,5},{9,9}) reproduce the known numbers of automorphisms and lifts, and the interval
agrees with the one built by merging.

*Limits.* The other 13 examples of the first series look like direct products with Delta (the size is 11 times that of W1 in each case), so they test
little beyond W1 and Delta separately. The comparisons include pairs found in one run and again in the joint comparison, so some may
be repetitions. All examples have exactly one element of type Delta; it is unprotected in all but one. So several marks moving at once were not tested here. There are no examples of rank 6 to 8 with
both features; 303 tries were skipped because of size, 99 because of the number of realizations, and 7 pairs in the second joint comparison because of time. This is a sample, not evidence of completeness.
