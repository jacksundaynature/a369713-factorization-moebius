PROVED: Every fixed source row is rational; mixed three-core states have a simple exact formula. The fourth row is now explicitly certified with denominator degree57 and exact rate1.631004417671781... (see rows_rational_certificates.md). The row5 and row6 rate bounds1.753287496 and1.852476563 are upper bounds, not asserted exact rates.

## 1. Vector core recurrence

Write U=(1,0). For a multiset p of j vectors (i,t) with t>0, let f_p(a) be the upper Mobius value of p together with a copies of U, and F_p(x)=sum_{a>=0}f_p(a)x^a. The ambient upper interval consists of distinct vector endpoints, not grouping realizations.

Define S(p) as follows. Partition the occurrences of p into nonempty groups, sum each group, add either zero or U to each group, and deduplicate the resulting (q,h), where h is the number of bumps. Delete a candidate if some assignment of original cores to its bins leaves residuals (r,0), r>=0, with at least one r>=2. Then

    sum_{(q,h) in S(p)} x^h F_q(x) = 1_{j=1}.                 (R1)

PROOF. For a>=2 subtract the upper-set Mobius equations at p+U^a and p+(2,0)+U^{a-2}. The survivors admit a grouping with at most one original U per target bin and admit no alternative grouping with two U's together. A surviving pure bin is therefore U. The other bins are exactly S(p). At a=0 and a=1 the equation is simply the complete upper-set equation, with the stated singleton right side. This also proves coefficient termination: all nonidentity terms either reduce a or reduce j. For one core, F_p=1/(1+x).

For a same-length candidate every target has positive second coordinate and hence must receive at least one original core. With j cores and j targets the assignment is bijective. Exact second coordinates must match. Within each equal-second-coordinate class, sort first coordinates. If c_s particles cross the boundary s -> s+1, the nonnegative matching has forced crossing counts

    c_s = #(input positions <=s) - #(output positions <=s).

A displacement at least two exists exactly when two consecutive boundaries have positive crossings: swapping recipients proves sufficiency, and any length-two displacement proves necessity. Thus same-length candidates survive exactly when the occupied bump sites in each equal-tag class are nonconsecutive. This is the ANS-098 homogeneous gap kernel, with exact tags replacing scalar residue classes. No nonbijective-assignment argument or arithmetic comparison of core sizes is required here.

## 2. A useful closed mixed-triple formula

PROVED. If p has three cores and its second coordinates are not all equal, then

    F_p(x) = (2 - 1_{p contains two equal vectors})/(1+x)^3.   (R2)

In particular, this is independent of cross-tag first-coordinate separations.

PROOF. If all three tags are distinct, the three bipartitions have distinct unordered pairs of tags. For each bipartition all allowed bump endpoints give the complete two-core kernel, whose sum against F_2 is -1. This remains true when one tag is the sum of the other two: the corresponding two-core kernel simply has equal tags. The singleton contribution is +1. Hence the strict RHS of (R1) is -2, and the homogeneous kernel is the product of three independent (I+x shift) factors. The proposed 2/(1+x)^3 solves it.

For two equal tags write p={(u,j),(v,j),(w,k)}, j!=k, u<=v and d=v-u. The bipartition grouping the two j-cores has a tag pair {2j,k}, distinct from {j,j+k}; its contribution is the complete two-core kernel and equals -1. It cancels the +1 singleton contribution. The other two bipartitions yield pairs with distinct tags, whose F is -1/(1+x)^2. Their retained, deduplicated bump-count polynomial is

    C_0=(1+x)^2,
    C_1=2+3x,
    C_d=2(1+x)^2  (d>=2).

For d=0 the groupings coincide. For d=1 the two single-bump endpoints coincide once and both double-bump candidates have an alternative residual (2,0). For d>=2 there are no such collisions or forbidden assignments. These exhaust the possibilities because the j-tag target must receive one of the two original j-cores.

Put G_0=1 and G_d=2 for d>0. The equal-tag two-particle kernel acts by

    (K_2 G)_0=(1+x^2)G_0+xG_1,
    (K_2 G)_1=G_1+x(G_0+G_2),
    (K_2 G)_d=(1+x^2)G_d+x(G_{d-1}+G_{d+1}) (d>=2).

These are exactly C_d. The third particle contributes (1+x), so F_p=G_d/(1+x)^3 solves (R1). Coefficient termination gives uniqueness.

NUMERICAL, independent definition check: rows_triple_check.py constructs every upper endpoint by repeated binary merges and applies the defining Mobius recurrence. It verified (R2) on 240 cases: a=0..3, all nondecreasing coordinate triples in {0,1,2}, and tag triples (1,1,2),(1,2,2),(1,2,3),(1,2,4),(2,2,4),(2,3,5). There were 3343 cached Mobius states. In addition, comparison to the parent's source_dp recurrence covered 840 cases with coordinates in {0,1,2,3} and a=0..6. Only the first check is independent of the survivor recurrence.

## 3. Fixed-row rationality and an explicit operator expression

Let K_j be the same-length operator just described, H_j=K_j^{-1}, and M_{jl} the retained strict endpoint operator of (R1). For every b>=2,

    F_b = e_{(0,1)^b} sum_{b=j0>j1>...>jt=1}
             (-1)^t H_{j0} M_{j0,j1} H_{j1} ... M_{j(t-1),1} [1/(1+x)]. (R3)

The expression has 2^(b-2) length chains (4,8,16 for b=4,5,6). Its infinite position indices have the following finite rational implementation. This is an algorithmic rational expression, not an expanded numerator and denominator for rows 4..6.

For each equal-tag class, a homogeneous inverse entry from p to q is

    H_j(p,q)=(-x)^h N(p,q),  h=sum first(q)-sum first(p).

N is computed by the finite adjacency-mask scan of ANS-098, Theorem 3. At site i, source occupancy n_i and target occupancy m_i force crossings c_i=sum_{k<=i}(n_k-m_k). Choose a word with c_{i-1} left letters and c_i right letters; every prefix must satisfy n_i+#L-#R>=0. Its left adjacency mask must be disjoint from the preceding word's right adjacency mask. Use exterior empty words. Multiplication over equal-tag classes gives N. For at most j particles the word alphabet has binomial(2j+2,j+1)-1 elements. The inverse identity follows by expanding the inverse clique operator, cancelling unreduced traces, and observing that reduced traces are uniquely encoded by adjacent-boundary two-letter projections; all remaining signs are (-1)^h. This is exactly the already proved ANS-098 inverse kernel: only the names of the independent classes have changed.

To make (R3) a finite rational expression, enumerate length chains; core tags (positive integers summing to b); equality/order patterns of source and target first-coordinate sites; grouping/assignment choices; and the finitely many word-interface states. Each endpoint predicate is a Boolean combination of affine inequalities and equalities. Split into rational polyhedra. Between marked sites, the scan is a power A_s^{L_s(z)} of a fixed finite integer matrix, with affine gap length L_s(z)>=0. Each cell contribution is a product of matrix entries times x^{H(z)}, with affine nonnegative total bump cost H.

Integer points in each polyhedron admit a finite signed decomposition into affine free semigroups z=z0+sum n_i v_i, n_i>=0, using triangulation and fundamental parallelepipeds. Recession rays have nonnegative gap slopes, and every nonzero ray has positive H-slope: at bounded total bump cost all intermediate first-coordinate sums, hence all positions, are bounded. Each semigroup contribution is a matrix entry of

    x^{H(z0)} [tensor_s A_s^{L_s(z0)}]
       product_i [I - x^{H_lin(v_i)} tensor_s A_s^{L_s,lin(v_i)}]^{-1}. (R4)

The ray matrices commute; every inverse exists formally and is rational by the adjugate formula. Finite summation proves F_b in Q(x). This gives a constructive finite transfer, but no practical small dimension bound.

Rows b=1,2,3 are explicitly

    F_1=1/(1+x),
    F_2=-(1-x^2-x^3)/((1+x)(1-x^2-x^4)),
    F_3=P_3/[(1+x)^3(1-x^3)(1+3x^3-x^6-x^9)],
    P_3=-x-x^2-x^4-2x^5+x^6+6x^7+4x^8-3x^10-2x^11.

The third formula follows rigorously from source symmetry nu(a,3)=nu(3,a), the boundary equality nu(3,a)=m(3,a) (ANS-115), and the proved scalar third-row symmetry/rational formula (ANS-102/093). The exact rates are 1, sqrt(phi)=1.272019649..., and rho^(-1/3)=1.475807428..., where rho is the smallest positive root of 1-3z-z^2+z^3.

## 4. Uniform row bounds and their precise limitation

The homogeneous inverse satisfies N(p,q)<=3^h and

    sum_{cost h} N(p,q)<=3^h binomial(h+j-1,j-1).

These follow directly from the ANS-098 adjacency-mask weight t(W)=2^(-#right adjacencies): at a site with a incoming and b outgoing crossings the total next-word weight is <=2^a(3/2)^b times the previous weight. Multiplication gives 3^h. Sorted nonnegative particle displacements determine an endpoint, so stars and bars gives the second bound.

For R>3 set alpha=(1-3/R)^(-1), beta=1+1/R, and

    D_1(R)=1,
    D_j(R)=alpha^j sum_{l<j} S(j,l) beta^l D_l(R).            (R5)

Then |f_p(a)|<=D_j(R)R^a, uniformly in all vector coordinates with positive tags. Indeed strict j->l endpoints with s bumps number at most S(j,l) binomial(l,s); apply the smaller-core bound, then the homogeneous inverse sum <=alpha^j.

There is also an elementary transfer of the scalar theorem: at a fixed a, choose M greater than a plus the sum of all first coordinates of p, and map (i,t) to i+Mt. Every grouping total has first coordinate below M, so scalar equalities force both vector coordinates to agree. The full upper interval is isomorphic to the scalar upper interval with repeated size 1 and cores >1. This directly imports the uniform scalar D_j theorem. M can vary with a because its bound is uniform in all scalar core values.

The ANS-102 elementary Stirling estimate gives

    D_j(R)<=2^(j-1)(j!)^2 ((R+1)/(R-3))^((j(j+1)-2)/2).

Consequently, with k=min(a,b), M=max(a,b),

    |nu(a,b)| <= min_{R>3} D_k(R)R^M,
    |nu(a,b)| <= 4^k(k!)^2(4k+3)^M,
    |nu(a,b)| <= 10^(k^2)4^M.

In particular k^2<=M implies |nu(a,b)|<=40^(a+b). None of these proves a balanced uniform exponential bound.

The factorial amplitude obstruction persists in this absolute-value majorant: retaining l=j-1 gives

    D_j >= alpha^j binomial(j,2) beta^(j-1)D_{j-1}.

Thus D_j cannot be <=A^j at fixed R,A. This is NOT a lower bound on the actual source values. Nor can one uniformly bound arbitrary vector cores merely exponentially in their count: p_i=(2^i,1) has distinct subset sums, so its upper interval is the partition lattice and f_p(0)=(-1)^(j-1)(j-1)!. A source bound must charge for the first-coordinate budget needed to create such cores or retain signed cancellation.

A sharper row rate is Gamma_b=max_{1<=c<=b} rho(T_c)^(1/c). Here T_c is indexed by Dyck words with c left and c right letters and has entry 1 iff the preceding right-adjacency mask and following left-adjacency mask are disjoint. A homogeneous scan has at most 2b marked sites; powers of empty-site T_c control its intervening gaps. Polynomial endpoint counts and finitely many strict merges preserve the maximum exponential rate. Thus limsup_a |nu(a,b)|^(1/a)<=Gamma_b. The universal weight gives Gamma_b<=3^(1-1/b)<3.

NUMERICAL certificates with exact rational inequalities: rows_spectral.py uses v=T_c^120 1, computes min/max (T_cv)_i/v_i exactly, and brackets their c-th roots by exact rational comparisons. The intervals are

    c=2: [1.272019649,1.272019650],
    c=3: [1.475807428,1.475807429],
    c=4: [1.631004417,1.631004418],
    c=5: [1.753287495,1.753287496],
    c=6: [1.852476562,1.852476563].

The lower brackets exceed all preceding upper brackets, so Gamma_b=rho(T_b)^(1/b) for b<=6. For b=5,6 this supplies upper bounds on the source rate; pole cancellation could make the actual rate smaller. The subsequent fourth-row rational certificate proves equality for b=4.

## 5. More colours

All statements above extend with the second coordinate replaced by a nonzero vector in N^(d-1). Every target must receive a core, so same-length assignments are bijective and match the entire secondary label. Strict predicates remain affine and there are finitely many possible secondary labels at fixed secondary total. Thus every one-variable section with all other multiplicities fixed is rational, with the same D_k(R) bound independent of d, where k is the total number of secondary units.

For a multiplicity vector of total L, choose its largest coordinate M and put k=L-M. Then

    |nu(m_1,...,m_d)|<=D_k(R)R^M,

with the preceding optimized and k^2<=M consequences. This does not prove |nu(n)|<=n^c for all n. For the squarefree case the interval is Pi_d and |nu|=(d-1)!<=product_{i=1}^d p_i=n, because the i-th distinct prime is at least i+1. That special case does not supply the missing balanced repeated-prime bound.

## Status and artifacts

PROVED: recurrence, mixed triple formula, all fixed-row rationality, source row3 formula, dimension-independent row majorants, explicit unbalanced exponential region.
NUMERICAL: 240 independent triple checks, exact Collatz enclosures through c=6.
SUBSEQUENT CLOSURE: rows_rational_certificates.md and rows_b4_rational.json certify the expanded fourth row and its exact rate, superseding the earlier candidate status. Explicit unexpanded finite determinant denominators/recurrences for rows5,6 are also supplied there. OPEN: reduced expanded rational functions for b=5,6; exact b5,b6 rates; a uniform source bound exponential in a+b.
