# Conjecture 9.39 in rank five: method and completeness (2026-12-22; numbers are in README.md)

Notation as in paper 6 (`papers/general-intervals/paper.md`). r = rank, (W,y) reduced and sum-free.

**Type.** The type of (W,y) is (m, R, F): the multiplicities m of the different values ("colours") of W, the set R of
realizations, and the set F of all fibres with at least two members of q: D -> [W,y] in ranks 3..r-1. Fibres of rank at most
two are single points and the top fibre is R. (m,R) determines D and its order, F and R determine the fibres; so the type,
up to renaming colours, determines the diagram Q(W,y). The numerical ORDER of the values plays no role.

**States.** Fix m and a partition E of W into n-r classes of size >= 2. For a rational space V of linear relations between the
colours call V admissible if V^perp contains a vector with all coordinates positive, no relation x_i = x_j lies in V, and the
generic point of V^perp gives a sum-free pair (W, sums of E). For the generic point, a relation with small coefficients holds iff
it lies in V. (Exists: V^perp meets the open positive orthant in a nonempty relatively open cone, which is not covered by the
finitely many proper subspaces given by the relevant relations outside V; scale a rational point of it.)

**Steps.** From V, adjoin (a) for a partition H that is not a realization and a bijection E -> H, the equalities of the sums of
matched classes; (b) for two families f,g in D of the same content, the same number of groups, rank 3..r-1 and different values,
and a bijection f -> g, the equalities of matched sums. Common groups are cancelled first (if two multisets of sums agree, the
common groups may be matched with themselves). Keep the result if admissible.

**Completeness.** Every type occurs at a reachable state. Let T be a pair with values x (vectors may be replaced by positive
integers without changing any relevant equality), E one of its realizations. For each realization and each pair in a common
proper fibre choose a matching with equal sums; let V_T be the span of these relations. If V is contained in V_T then V is
admissible, because x satisfies V, is positive with different coordinates and is sum-free; and every realization or coincidence
at V is one of T. If some realization of T is missing at V, step (a) with its chosen matching stays inside V_T and increases the
dimension. If none is missing, D is that of T, and if two members of a common fibre of T have different values at V, step (b)
does the same. Otherwise the type at V is the type of T. Start at V = 0.

**Deduplication.** The key of a state is the minimum over a canonical set of renamings of (RREF of V, least member of R), so
states that differ by a renaming, or have the same V and R but another base in R, are identified. Such states need NOT have the
same successors when the base differs (counterexample: ANS-322, Section 4); completeness does not need it. Fix a target T and keep a
retained state with V contained in V_T' for the space V_T' of ALL relations among sums of groups of T (T renamed when necessary). If
a realization of T is missing, match it with the CURRENT base of the state by target-equal sums; after cancellation all equations hold
at T and at least one is new. If none is missing, a missing coincidence of T is added by step (b). The new state is admissible, its
space is larger and still contained in V_T'. If it is identified with an earlier state, that state has an isomorphic space and
the same set of realizations, and the argument restarts from its base. The dimension increases, so the type of T is reached.

**Pruning.** (1) A class with one element in a realization would have its value in W, but reducedness makes this value the sum of a
group of another realization, against sum-freeness; so all classes have at least two elements and r+1 <= |W| <= 2r. (2) `badvec`:
after cancelling common colours an equation reads sigma(P)=sigma(Q) with disjoint P, Q. If P or Q is empty, positivity fails; if both
have one element, two colours coincide; if exactly one has one element, the other is a group inside a class that is present (or
becomes present in step (a)), against sum-freeness. (3) After cancelling common groups two different families of equal content differ
in at least two groups. (4) Step (b) needs only families present in D, because missing realizations can be added first.

**Arithmetic (r <= 5, |W| <= 10).** Kernel coordinates v are packed in base B with |W||v| < 500000 < 2^19 (B = 2^20, at most 6
coordinates) or |W||v| < 500 < 2^9 (B = 2^10, at most 10 coordinates); both are checked at run time, so packing creates no false
equality and fits in 128 bits. The simplex method uses checked 128-bit integers. All five runs were repeated by the referee with
undefined-behaviour checks and without errors. For larger parameters the LCM computation in `kernel` needs checked arithmetic.

**Conclusion for the conjecture.** Intervals are put into buckets by an isomorphism invariant (iterated neighbourhood hash).
Isomorphic intervals are in the same bucket. In each bucket either all diagrams are explicitly isomorphic, or the intervals that
belong to different diagram classes are shown to be pairwise non-isomorphic by a complete backtracking search.

Programs: `enum.cpp` (enumeration, exact arithmetic), `types_.py` (independent computation of types and canonical forms),
`make_types.py` (types of all states), `diag.py` (diagrams and intervals).
