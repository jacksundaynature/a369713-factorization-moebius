# Property L: what replaces "sum-free", and why the reduction to sum-free pairs fails

Status, 2026-12-23. Notation of paper 6, Sections 1-2; q: D -> [W,y] is z -> [z]. Not refereed.
Sections 1, 2 and 3.1 are hand proofs. Theorem 3.2 is a finite computation after a hand reduction.

**Summary.** The planned statement was: *every reduced pair with property L is joined by a local gluing to a reduced sum-free
pair with vector values.* It is **false** (Theorem 3.2; 10 blocks, rank 7). It is true whenever an explicit linear condition
holds (Theorem 2.1), and then the diagrams Q are equal and Theorem 9.84 applies. Whether Theorem 9.84 holds for all pairs with
property L is **open**; it cannot be obtained by this reduction.

**Property L.** If z, z' in D and [z]=[z'], then C(z)=C(z'). (Then the multisets of sums agree too.) Sum-free implies L (Lemma 2.5).

"Reduced" means: for every value v in y some realization has no singleton class {v}. (If this fails for v, one copy of v can be
removed from W and y without changing the interval. For sum-free pairs this is the definition in Section 7.)

## 1. Property L is almost sum-freeness

**Theorem 1.1.** Let (W,y) be reduced. Then L holds if and only if

- (i) no realization has a class with one element, and
- (ii) if g in M, sigma(g)=w in W, and g is contained in a class T of a realization, then T = g+{w}, and w has multiplicity one in W.

*Proof, L => (i).* All realizations represent y, so by L their classes with at least two elements have the same content C. If W-C
contained a value v, every realization would have the singleton class {v}, and (W,y) would not be reduced.

*L => (ii).* Let R be a realization with the class T containing g. The values are nonzero vectors in N^c and |g|>=2, so w is not in g.

(a) Suppose some copy of w lies in a class S of R other than T. By (i), |S|>=2. Replacing T, S by T-g+{w}, S-{w}+g gives a
realization R'. The family z1={g,S} packs into R, z2={S-{w}+g} packs into R', and
[z1] = W-g-S+{w,sigma(S)} = [z2]. But |C(z1)| = |g|+|S| and |C(z2)| = |g|+|S|-1. This contradicts L.

(b) So all copies of w lie in T, and as w is not in g, g+{w} is contained in T. Suppose T != g+{w}. Then T-g has at least two
elements, z1={g,T-g} and z2={T-{w}} pack into R, and [z1] = W-T+{w,sigma(T)-w} = [z2]. The contents T and T-{w} differ, a
contradiction. So T=g+{w}, and T contains w once.

*(ii) => L.* Let [z]=[z'] and C(z)!=C(z'). The contents have to differ in some value w that has more unmerged copies for one of
the two families, say for z'. As [z] and [z'] contain w equally often, some g in z has sigma(g)=w. By (ii) w has multiplicity one,
so it is merged in z: w is in some h in z, and h != g. Let z pack into R. The class containing g is g+{w}, and it contains the only
copy of w, so h is packed into the same class beside g. Then h is contained in {w}, but |h|>=2. Contradiction. QED

**Corollary 1.2.** A reduced pair with L that is not sum-free has a w in W of multiplicity one with 2w in y. So L and "sum-free" agree
for reduced pairs such that no entry of y is twice a simple entry of W.

## 2. A sufficient condition for a sum-free model

Let v_1,...,v_d be the different values in W and c(g) in Z^d the vector of multiplicities of g. Let V be the subspace of Q^d spanned
by all c(g)-c(h) with g in z, h in z', [z]=[z'], z != z', sigma(g)=sigma(h).

**Theorem 2.1.** Let (W,y) be reduced with L. There are vector values v*_i such that, for the pair (W*,y*) obtained by replacing v_i by
v*_i, the identity on groups is a local gluing, M, D, the order and all fibres of q are unchanged (so Q(W,y) and Q(W*,y*) are
isomorphic), (W*,y*) is reduced and has L, and the linear relations between the v*_i are exactly those in V. It is sum-free if and only if

(*) c(g)-c({w}) is not in V, for all g in M and w in W with sigma(g)=w.

*Proof.* All elements of V are relations between the v_i. So the functional q_0 = (sum of the coordinates of v_i)_i is positive and lies in
V^perp. Take integer vectors b_1,...,b_r that form a basis of V^perp, and put v*_i = (q_i, b_1i+N q_i, ..., b_ri+N q_i) with q=q_0 and N
large (the construction in the proof of Theorem 4.1 (iv)). These are nonzero vectors in N^(r+1) whose relations are exactly V. As every relation of the
v*_i is one of the v_i, there is a linear map pi with pi(v*_i)=v_i. In particular different values stay different.
If [z]=[z'], the contents agree and the sums can be matched so that matched groups differ by an element of V; so [z]*=[z']*.
Applied to realizations this shows that all realizations of y have the same sums y* in W*. Conversely pi maps an equality [z]*=[z']* to
[z]=[z'], and a realization of y* to one of y. So realizations, M, D and fibres are the same, which gives (a), (b), (c) of
Definition 1.2 for the identity. (W*,y*) is reduced by (i). If sigma*(g)=w* then pi gives sigma(g)=w, so only
the pairs in (*) matter, and sigma*(g)=w* means c(g)-c({w}) in V. QED

**Corollary 2.2.** Theorem 9.84 holds for reduced pairs with L that satisfy (*): if two such pairs have isomorphic intervals, their
diagrams are isomorphic. (Replace both by their sum-free models.) It depends on everything Theorem 9.84 depends on.

**Computation (`range10.py`, `lift16.py`).** Values 1..10, 4 to 7 blocks: all 14,075 reduced pairs with L that are not sum-free satisfy (*).
Theorem 1.1 was compared with the definition of L on all 93,843 reduced pairs with 4 to 6 blocks: no disagreement.
The 16 pairs that had no sum-free partner with values at most 8 all have one with values at most 19, found explicitly; for example
W={3,4,5,6,7,8}, y={16,17} becomes {4,5,6,7,8,9}, {19,20}. So those 16 were an effect of the range.

## 3. The condition (*) can fail, and then there may be no sum-free model

**Example 3.1.** W={3,4,9,13,20,21,22,25,26,27}, y={44,58,68}. There are exactly four realizations:

| | sum 44 | sum 58 | sum 68 |
|---|---|---|---|
| R0 | 9,13,22 | 3,4,25,26 | 20,21,27 |
| R1 | 3,20,21 | 9,22,27 | 4,13,25,26 |
| R2 | 4,13,27 | 3,9,21,25 | 20,22,26 |
| R3 | 4,13,27 | 3,9,20,26 | 21,22,25 |

The pair is reduced and has L; |D|=1432, the interval has 1350 elements (1, 32, 193, 437, 450, 202, 34, 1). It is not sum-free, because
9+13=22 and {9,13} is in M. This relation is forced by the realizations. In R0 and R2 the class with sum 58 gives 4+26 = 9+21. In R1 and R3
the class with sum 68 gives 4+13+26 = 21+22. Subtracting, 22 = 13+9. So with these realizations and these matchings of the sums no choice of
values, also of vectors, is sum-free.

**Theorem 3.2 (computer-assisted).** No local gluing leads from the pair of Example 3.1 to a sum-free pair with values in any N^c.

*Reduction.* Let psi be such a gluing to (W',y'). By (c) and Lemma 2.5 all realizations of y' have the same content, and we may remove the other entries; so W' is
the content of psi(R0) and has 10 entries. By (a) with r=1, psi preserves containment, hence sizes. A class T of R_k has three or four
different entries, so psi(T) has 3 or 6 different subpairs and therefore different entries, and psi on the subgroups of T is induced by a
bijection from the entries of T to those of psi(T) (for |T|=4 look at the triples). Two classes that share a group of
size s>=2 have images that share exactly s values, and otherwise at most one. Label the entries of W' so that psi(R0)=R0 as a partition. For each k the
copies of equal values can be chosen so that the groups shared by R0 and R_k are the same blocks in both. Then psi(R1), psi(R2), psi(R3)
are among 6, 560, 560 partitions of the 10 blocks.

*Computation.* `allpartner2.cpp`, `allcompat.cpp`: for all 9,754 ways in which entries of W' may coincide (different within each
class of R0), the intersection conditions leave 12 triples of partitions, all with ten different values. `chk3s.py`: for
these 12 it lists all systems of bijections consistent on shared groups (256). Every relation [z]=[z'] of the example must hold for the images, and
in a sum-free pair the images must have equal contents. For 248 systems some contents differ. For the other 8, the equations between the sums (every matching is
tried) force sigma(g)=w for a group in M', or equality of two of the ten values. All arithmetic is exact. *Control:* the original triple is among
those treated; with the requirement of equal contents only, it survives up to the forced relation 22=9+13, as it must. QED

`ctrex5.py`-`ctrex7.py` found further pairs with L for which (*) fails for the matchings used in the construction, the smallest with 9 blocks and rank 6. We do not know the
smallest rank, and for these other pairs we did not decide whether some other gluing leads to a sum-free pair.

## 4. What this means for Theorem 9.84

- "L iff the values can be lifted to sum-free ones" is false; only "if" holds: a pair with a sum-free model for which the identity is a gluing has L.
- Wanted: *(W,y), (W',y') reduced with L and [W,y] isomorphic to [W',y'] imply that the diagrams are isomorphic.* No counterexample is known. In the range
  values 1..8, at most 7 blocks, the invariants of Q agree within every isomorphism class of intervals with L. But all pairs there satisfy (*),
  so this is no evidence beyond Corollary 2.2. We also do not know whether the interval of Example 3.1 is isomorphic to a sum-free one.
- A proof has to go through the proof of 9.84 with L in place of sum-free. Two facts help. L is inherited by lower intervals.
  And Theorem 1.1 says that an equation sigma(g)=w can occur only when g+{w} is a whole class. For instance Lemma 3.2 survives: there
  sigma(G1 & G2)=p with G1 = (G1 & G2)+{r}, G2 = (G1 & G2)+{q}, q != r, and (ii) would give both r=p and q=p.
  **Not checked:** Theorems 3.3, 3.5, 4.1 and everything in Section 9.
- The computer-assisted inputs in rank at most four enumerate sum-free types only. To use them one needs (*) for all pairs with L of rank at most four
  (at most eight blocks). This is a finite question about types; it is true for all pairs with values at most 10 and at most 7 blocks, but not proved.
