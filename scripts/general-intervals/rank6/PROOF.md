# Conjecture 9.39 in rank six: method and completeness (2026-12-22; numbers are in README.md)

Notation as in paper 6 (`papers/general-intervals/paper.md`); the method extends the one for rank five
(`scripts/general-intervals/rank5_diagram/PROOF.md`), but the argument below is complete in itself. The proof is computer-assisted.
Programs: `core.h` + `enum6.cpp` (enumeration), `tdiag.cpp` (types, intervals, diagrams, comparison; does not use `core.h`),
`check.py` (bookkeeping), `run.sh` (all steps).

## 1. Definitions

r is the rank, (W, y) a reduced sum-free pair, n = |W|, k = n - r = |y|. The d different values of W are called *colours*, m is the
vector of their multiplicities. A *group* is a sub-multiset of W with at least two elements that lies in a class of a realization;
M is the set of groups. A *realization* is a partition of W into k classes whose sums are y; R(W,y) is the set of realizations. D is
the poset of families of groups below realizations, q: D -> [W,y] the map to the values; a *fibre* is a set q^{-1}(z). sigma(g) is the
sum of g.

*Sizes.* A class with one element would have its value in W and in y, against reducedness, or its value would be the sum of a group,
against sum-freeness. So all classes have size >= 2, hence k <= r and r + 1 <= n <= 2r; for r = 6, n = 7, ..., 12.

*Values.* Vector values can be replaced by positive integers without changing any equality or inequality between sums of
sub-multisets of W (apply a positive integral linear functional that avoids finitely many hyperplanes).

*Type.* The type of (W, y) is (m, R, F), F being the set of all fibres of ranks 3, ..., r-1 with at least two members, up to renaming
the colours. Fibres of rank at most two have one member, and the top fibre is R. So the type determines D, its order, and all fibres;
the order of [W,y] is the image of the order of D. Hence the type determines the diagram D -> [W,y] up to isomorphism.

*States.* A state is (m, V, E): V is a rational space of linear relations between the colours, E (the *base*) a partition of W into k
classes of size >= 2. V is *admissible* for E if V^perp has a point with positive coordinates, no x_i = x_j is in V, and a generic point
x of V^perp gives a sum-free pair (W, sums of E). For generic x, a relation between sums of sub-multisets holds iff it is in V.
R(V,E) is the set of partitions of W into k classes >= 2 whose multiset of sums equals that of E modulo V. R(V,E) = R(V,H) for
every H in R(V,E). type(m,V,E) is the type of the generic pair.

*Target.* For a pair T with positive integer values, V'_T is the span of all relations sigma(a) = sigma(b), a and b sub-multisets of W,
that hold at T. For a permutation gamma of the colours that preserves m, gamma T is the renamed pair; V'_{gamma T} = gamma V'_T
and R(gamma T) = gamma R(T).

A state is *compatible* with T if **V is contained in V'_T and E is in R(T)**. Both conditions are needed. (With W = {a^8} and r = 6 let
E = {a^2, a^6} and let T have y = (3a, 5a). Then V = 0 = V'_T, but E is not a realization of T, the types differ, and no state with a
larger space lies in V'_T.)

**Lemma 1.** Let (m,V,E) be compatible with T. Then (i) V is admissible for E; (ii) R(V,E) is contained in R(T); (iii) families of D
with equal values modulo V have equal values at T.

*Proof.* The values of T are a positive point of V^perp with different coordinates. Every relation in V holds at T; so if H is in
R(V,E), its sums at T are those of E, that is y, and H is in R(T). Therefore the groups of the generic pair are groups of T, and a
relation "group = colour" in V would hold at T, against sum-freeness. (iii) is clear. []

## 2. The invariant

A state is *retained* if its key was inserted into the set of seen keys. Every retained state is processed (Section 8).

**Theorem 2 (invariant).** Let (m,V,E) be a retained state compatible with T whose type is not the type of T. Then there are a retained
state (m,V2,E2) and a permutation gamma of the colours that preserves m such that dim V2 > dim V and (m,V2,E2) is compatible with
gamma T, that is, V2 is contained in V'_{gamma T} and E2 is in R(gamma T).

**Corollary 3.** The type of every reduced sum-free pair of rank r is the type of a retained state.

*Proof.* Let T be a pair, with colours numbered so that m is one of the enumerated vectors, and let E be in R(T). The program offers the
state (m,0,E). It is retained, or it has the key of a retained state (m,0,E2), and then E2 is in R(gamma T) for some gamma by Lemma 4
below. In both cases a retained state is compatible with a renaming of T. If its type is not that of T, apply Theorem 2; the new
state is compatible with a renaming of T, and the dimension has increased. The dimension is less than d, so this ends, with a state
whose type is that of T. []

**Lemma 4 (identification of states).** If (m,V,E) is compatible with T and has the same key as (m,V2,E2), then (m,V2,E2) is
compatible with gamma T for some gamma, and dim V2 = dim V.

*Proof.* A key consists of m, the reduced row echelon form of pV and the partition pH, for a renaming p that preserves m and a member H
of R(V,E). Equal keys give pV = p2 V2 and pH = p2 H2 with H in R(V,E), H2 in R(V2,E2). Put gamma = p2^{-1} p. Then gamma V = V2 and
gamma H = H2. V2 = gamma V is contained in gamma V'_T = V'_{gamma T}. H is in R(T) by Lemma 1, so H2 is in R(gamma T). E2 is in
R(V2,E2) = R(V2,H2), and (m,V2,H2) is compatible with gamma T, so E2 is in R(gamma T) by Lemma 1. []

States with equal keys need not have the same successors (the base differs); nothing here uses such a statement.

*Proof of Theorem 2.* By Lemma 1 all realizations and coincidences at V occur at T. Since the types differ, one of the following holds.

(a) Some H in R(T) is not in R(V,E). There is a bijection pi: E -> H with sigma(E_i) = sigma(pi E_i) at T, because E is in R(T). These
relations lie in V'_T, and not all are in V. Section 4 shows that the program produces a child Z of (m,V,E) with V < Z contained in
V'_{gamma T} for a gamma with gamma V = V and gamma E = E.

(b) R(V,E) = R(T), and some fibre of T of rank 3, ..., r-1 contains two families f, g with different values modulo V. Section 5 shows that
the program produces a child Z with V < Z contained in V'_T.

(If neither holds, the realizations agree, so D agrees; by Lemma 1 (iii) and the failure of (b) the fibres of ranks 3, ..., r-1 agree,
and the types are equal. If dim V^perp = 1, then V'_T = V and neither (a) nor (b) can hold; the program computes no children then.)

All children have the base E, which is in R(gamma T) = gamma R(T), as gamma E = E. So (m,Z,E) is compatible with gamma T. By Section 6 the
program offers for retention (m,Z,E) or (m,Z1,E) with V < Z1 contained in Z, which is compatible with gamma T as well; it passes all
tests of admissibility by Lemma 1. By Lemma 4 the offered state, or the retained state with the same key, is compatible with a
renaming of T, and its space has dimension larger than dim V. []

## 3. Realizations (`Ctx::reals`)

R(V,E) is computed by exact cover: take the lowest colour c in the remainder, try every group g (size between 2 and n - 2(k-1)) that
contains c, is contained in the remainder and whose sum is a not yet used member of the multiset of sums of E. Every H in R(V,E) is
found: at each step its class through the lowest remaining colour is one of the groups tried. Classes with the same lowest colour are
taken in increasing order of code; the results are sorted and deduplicated.

## 4. Children of kind (a) (`enum6.cpp`, part (a))

The program chooses images of E_0, ..., E_{k-2} one after another; the image of E_{k-1} is the remainder.

**Raw transitions.** A node of level i is (Z, rem). A raw transition chooses a group g in rem that leaves at least two elements for
each remaining class, and gives (Z + <sigma(E_i) - sigma(g)>, rem - g). It depends on (Z, rem, i) only. A raw transition is refused
by two filters:
 * `badvec`: after cancelling common elements the relation is sigma(P) = sigma(Q), P in g, Q in E_i; refused if P or Q has fewer than
   two elements, unless both are empty.
 * `quick`: Z contains a relation whose coefficients have one sign, or a relation x_i = x_j.

**Extra data.** A node also stores (1) a list G of permutations, (2) the multiset s of the sums modulo V of the groups chosen so far, (3)
a flag `mixed`. Two paths that lead to equal (Z, rem) at the same level are merged: the data of the first path are kept, and the
node is marked `mixed` if s differs or one of the two was already mixed. A node made from a mixed node is mixed. The extra data of the
two paths are in general different, so it is not claimed that the paths have the same successors; what is needed is Lemma 5.

**Orbit reduction.** At the root G is a set of automorphisms: permutations p with pV = V, pm = m, pE = E (as a set of classes). They come
from pairs of leaves with equal keys in the canonical-form search; equal keys give p with pV = V and pH1 = H2 for members of R(V,E), so
p maps R(V,E) to itself; from the group generated by them those with pE = E are kept (if the group has more than 50,000 elements only
the identity is used). At level i the program uses G_i = {p in G : pE_i = E_i} and skips a group g if g = p g' with p in G_i and g'
already tried at this node; the new node gets {p in G_i : pg = g}. Therefore every p stored at a node fixes V, E, the classes E_j of
the levels passed and the groups on the *stored* path, hence Z and rem.

**Lemma 5.** Call a node (Z, rem) of level i with data (G, s, mixed) *good for T* if
 1. E is in R(T) and Z is contained in V'_T;
 2. there is a partition rem = H_i + ... + H_{k-1} with sigma(H_j) = sigma(E_j) at T for j >= i;
 3. Z' := Z + <sigma(E_j) - sigma(H_j) : j >= i> is not V;
 4. if the node is not mixed: s together with the sums modulo V of H_i, ..., H_{k-1} is not the multiset of sums of E modulo V.

If a node of level i < k-1 is good for T, the program keeps a node of level i+1 that is good for pT for some p with pV = V, pE = E.

*Proof.* Try g = H_i. It leaves at least two elements for each remaining class. It passes the filters: the relation holds at T. If P is empty and Q is not,
or conversely, positivity is violated. If |P| = |Q| = 1, two colours are equal. If |P| = 1 < |Q|, a colour is the sum of Q, which lies in E_i, a
class of a realization of T, so Q is a group of T, against sum-freeness. If |Q| = 1 < |P|, the same with P in H_i; H_i is a class of the
realization of T that consists of E_0, ..., E_{i-1} replaced as on the path — see the remark below. The new space is contained in V'_T, so
`quick` does not refuse it.

*Case 1: g is not skipped.* The raw child (Z + <sigma(E_i) - sigma(g)>, rem - g) satisfies 1, 2, 3 for T with H_{i+1}, ..., H_{k-1} (Z' is the
same space), and 4 as well, since s grows by the sum of H_i. If it is merged into a node that exists already, 1, 2, 3 depend on (Z, rem)
only; and if the result is not mixed, then the two multisets s are equal and 4 holds for the kept data.

*Case 2: g = p g' is skipped.* Here p is in G_i, so p fixes V, E, E_i, Z, rem and, for each stored group, that group. Put T' = p^{-1}T and
H'_j = p^{-1}(H_{l}) where pE_j = E_l (p permutes the classes E_i, ..., E_{k-1} among themselves, because it fixes E as a set and
E_0, ..., E_{i-1}; in particular H'_i = p^{-1}g = g'). Then E = p^{-1}E is in R(T'), Z = p^{-1}Z is contained in V'_{T'}, the H'_j partition
p^{-1} rem = rem, and sigma(H'_j) = sigma(E_j) at T'. The space of condition 3 becomes p^{-1}Z', which is not V = p^{-1}V. For condition 4: the
stored groups are fixed by p, and p^{-1} preserves V, so it carries equalities of multisets of sums modulo V to such equalities; and
p^{-1}E = E. So the node is good for T', with the group g' at level i, which has been tried; apply Case 1 to T'. []

*Remark (used for |Q| = 1).* W - rem is the union of the groups on the stored path, whose sums at T are those of E_0, ..., E_{i-1}
because their relations are in Z, contained in V'_T. So these groups together with H_i, ..., H_{k-1} form a realization of T, and H_i is a
class of it.

*Conclusion for (a).* The root (V, W) is good for T: 1 and 2 hold by the choice of pi, 3 because not all relations of pi are in V, 4 because H is
not in R(V,E). Applying Lemma 5 k-1 times (a product of permutations with pV = V, pE = E is one again) gives a node of the last level
that is good for some gamma T. Its remainder is H_{k-1}, the relation of the last class is implied by the others because the k relation
vectors sum to zero: the stored groups together with the remainder and the classes of E both partition W (the program checks the resulting
implication), so its space is Z' > V, contained in V'_{gamma T}. The program discards a node of the last level only if its space is V, or if it is not
mixed and s with the sum of the remainder is the multiset of sums of E modulo V. Neither is the case, by 3 and 4. So Z' is a child. The
multisets are compared exactly.

## 5. Children of kind (b)

The families of D of rank 3, ..., r-1 with at least two groups are sorted by (content, number of groups), and for each value modulo V
only one family is used. Let f, g be as in case (b) of Theorem 2. By
sum-freeness the entries of the common value that are sums of groups are not values of W, so f and g have the same content (union of their
groups), and the same number of groups because the rank is the same. With one group f = g, so there are at least two. The representatives f', g' of the values of f, g modulo V have the values of
f, g at T (Lemma 1 (iii)), so they are in the same fibre of T, and their values differ modulo V. There is a bijection f' -> g' with equal
sums at T. The program tries all bijections (equal groups of g' are interchangeable), with the filters of Section 4: the bijection passes, since P
and Q lie in groups of T. Its relations are in V'_T and not all in V. So the resulting space is a child.

## 6. Only minimal children

The children of a state (spaces larger than V) are sorted by dimension. A child is dropped if it contains a child of dimension dim V + 1, or
a smaller child that was not dropped. Containment is decided exactly; a modular test before it can only cause a child to be kept. Children of
dimension dim V + 1 are never dropped. So, if the child Z of Section 2 is dropped, it contains a child Z1 > V that is not dropped. Z1 is
contained in Z, hence in V'_{gamma T}, so it is admissible (Lemma 1) and it is offered with the same base E. Dropping is done before the
test of admissibility, which is harmless for this reason. It is not claimed that Z and Z1 have equal successors.

## 7. Tests of admissibility

A positive point is found or excluded by the simplex method in exact arithmetic (checked 128-bit integers); different values and "no
group is a colour" are tested at the generic point for all groups of all realizations. These conditions are necessary for spaces compatible with a target,
and they are the definition of admissibility, so every retained state is a reduced sum-free pair.

## 8. Runs, threads, checkpoints

m does not change, so the runs for the pairs (n, d) are independent; all pairs with 7 <= n <= 12, 1 <= d <= n are run (57). Threads take states from a common
stack. The children of a state are put on the stack under the lock before the thread takes its next state or stops, and a run ends when the stack is empty and
no thread is working. At a time limit the unprocessed states are written to a file. Then the output file (processed states) and this file together contain all retained states;
this is the logical content of the unfinished computation. A resumed run inserts the keys of both files, stops if they are not distinct, and processes only
the states of the second. So an interrupted run also ends with a set of retained states in which every state has been processed, which is
all that Section 2 uses.

The retained states themselves are *not* determined: which base represents a key, which children are minimal, and so the number of states, depend
on the order of processing, and vary slightly between runs with several threads. The set of types does not (Corollary 3).

## 9. Hashes

| use | width | how it is used | effect of a collision |
|---|---|---|---|
| keys of states | - | full keys are compared (`unordered_set` of strings) | none |
| "H is already a realization" (Section 4) | - | multisets of sums are compared | none |
| nodes (Z, rem) in Section 4; children of a state; tables of families in `tdiag` | 64 | lookup only, contents are compared | none |
| interval elements in `tdiag` (content, sums) | 64 | lookup only, contents are compared; fibres are indexed by the exact classes | none |
| type | 128 | states with equal hash are found by sorting; their full canonical forms are then compared (`check.py types`), a difference stops the run | none; different hashes imply different canonical forms |
| colours in the canonical-form searches (`refine`, `Can`) | 64 | order the search; leaves are compared by their full content | May increase work or prevent termination; cannot cause a false result in a successfully completed search. |
| h_I | 64 | groups the types; equal h_I is followed by an explicit search | more comparisons, no error |
| h_D | 64 | reported only | none |
| colours in the isomorphism search | 64 | choice of candidates; a bijection is verified arc by arc | May increase work or prevent termination; cannot cause a false result in a successfully completed search. |

So no step rests on an assumption that hashes do not collide. The canonical-form and isomorphism assertions concern successfully completed searches. For the canonical forms: refinement and the choice of the next cell are
functions of the renamed data only, whatever values the hash function takes, and in the chosen cell every colour is tried except those equivalent to
an earlier one under an automorphism already found. So the set of leaf contents, and its minimum, do not change under renaming. Two
different types cannot get the same form, because the form contains m, R and F completely.

An earlier run, used for the first version of this computation, identified states by 128-bit hashes and realizations by 64-bit hashes. It
gave the same set of types.

## 10. Arithmetic

* Sums are compared through packed coordinates in a basis of V^perp. With D = dim V^perp a coordinate has b = min(40, floor(125/D)) bits,
  and n|v| <= 2^(b-1) - 1 is checked for each coordinate v, so differences of sums of at most n values do not carry, and packing makes no
  false equality. `tdiag` has its own version with a wider margin.
* The least common multiples are formed from factors <= 10^6 and the program stops above 10^12, so 64 bits suffice; quotients are formed in
  128 bits and checked. Rows of V are primitive integer vectors with entries checked to be <= 10^6.
* The simplex method uses 128-bit integers with overflow checks. Every witness is substituted into V.
* A violated check stops the program; no check was violated.

## 11. Comparison of intervals and diagrams

**h_I is an invariant.** h_I is computed from the graph of cover relations of [W,y]: all vertices start with the same colour; in every round the
new colour of a vertex is a function of its colour and the multisets of colours of its upper and lower neighbours; the rounds stop when the
number of colours does not change (at the latest after 200 rounds); h_I is a function of the number of vertices and the sorted list of colours. An isomorphism preserves all of this, so
isomorphic intervals have equal h_I. That h_I separates non-isomorphic intervals is not needed.

**Buckets.** The types of all n together are grouped by h_I. So two types with isomorphic intervals are in one group, also if their |W|
differ. A group with one type needs no comparison. h_D is not used to restrict the comparison.

**Encoding of the diagram.** The graph of the diagram has the vertices D and [W,y], an arc labelled 1 for every cover relation of D, and an arc
labelled 2 from each f in D to q(f). Every element of D has exactly one arc labelled 2, leaving it, and every element of [W,y] has one entering, so an
isomorphism of labelled graphs maps D to D' and [W,y] to [W',y'], preserves the order of D and commutes with q. The order of [W,y] is the image of
the order of D, so it is preserved too. Conversely an isomorphism of diagrams gives an isomorphism of graphs. So the graphs are isomorphic iff the
diagrams are.

**Explicit search.** `isoG` refines both graphs, chooses a colour class with more than one vertex, a vertex v in it, tries every vertex of the
corresponding class of the other graph as the image of v, and continues. An isomorphism compatible with the choices is never excluded, since refinement
commutes with isomorphisms. When all classes have one vertex the bijection is verified on all arcs (the numbers of arcs are equal). There is no bound on the search.

**Representatives suffice.** In each group the types are sorted into classes of isomorphic diagrams, comparing each type with one representative
of each class found so far. Then the intervals of the representatives are compared pairwise. If two types of the group had isomorphic
intervals and non-isomorphic diagrams, they would be in different diagram classes; the intervals of the representatives of these classes
are isomorphic to theirs (isomorphic diagrams have isomorphic intervals), so the pair of representatives would be found.

**Count of classes.** If no such pair is found, the number of isomorphism classes of intervals equals that of diagrams: it is the number of
values of h_I, minus the number of groups with at least two types, plus the number of diagram classes in these groups.

## 12. Checks

These are tests, not parts of the proof.

* *Ranks three to five.* The types agree with those of the refereed computation for rank five and its analogues for ranks three and four, for all 12 pairs (r, n), computed there by another
  program in Python; `run.sh` gives 52, 473 and 15,926 types and 15, 163 and 8,231 classes.
* *Brute force in rank six.* All 563,811 reduced sum-free pairs with values 1, ..., 7 (`tdiag b`, enumeration not used) have 32,691 types; all are
  in the list.
* *Another order, no reductions.* A variant without the orbit reduction and without Section 6, processing the states in the opposite order, gives the same types for rank five
  (n <= 9, and n = 10 with d <= 9) and rank six (n <= 11 with d <= 6, n = 12 with d <= 8). It shares the canonical form, the realizations and the simplex method with `enum6`.
* *Another program for types.* For 3,490 states of rank six from all 57 pairs (n, d) the Python program of the rank five computation gives the same classification into 2,980 types and the
  same |[W,y]|, |D| and numbers of realizations.
* *Another program for isomorphism.* For the 295 groups with several diagram classes a Python program confirms that representatives have non-isomorphic diagrams and
  non-isomorphic intervals (310 pairs), and for 260 random groups that all diagrams tested (at most 6 per group) are isomorphic.
* *Renaming.* For 11,063 states a random renaming of the colours, order of the relations and of the classes changed nothing.
* *Regression tests* (`test.sh`). Lookup hashes shortened to 6 bits, so that interval elements collide in almost every state, give byte-identical records. No
  report from the address, undefined-behaviour and thread checks. A run stopped and resumed five times gives the same types.
* *Referee.* The referee's own programs, partly written before reading these, agree on 3,832 states from all 57 pairs (n, d), found all of
  780 types from a separate numerical search in the list, and confirmed the 310 pairs above.

The first version of the programs was used for the renaming test, the variant without reductions and the two comparisons with Python programs; its list of types is identical.
