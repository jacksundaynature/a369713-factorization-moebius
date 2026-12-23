# ANS-386 — Referee report on `moveX.md`

**Verdict: PROVED, relative to the cited structural results.** Example X.1 survives independent exhaustive recomputation. Theorem X.2 correctly excludes every finite chain of the stated moves through reduced sum-free presentations. I found no substantive mathematical GAP or WRONG claim in its proof.

The alternative normalized component \(\{rs,rrs\}\) is correctly retained as type II. The squarefree class needed in Step 3 survives every admissible rewriting, so the applications of (U1) are valid.

The optional extension to non-sum-free intermediates also follows, in the precise extended category described below.

All manuscript line references concern the version of the working note `moveX.md` that was submitted for this review (not included; its results are now in Section 38 of [`moves.md`](../papers/general-intervals/moves.md): X.1 is Example 38.4, X.2 is Theorem 38.5).

| Location | Verdict |
|---|---|
| Example X.1, lines 14–23 | **CORRECT**, independently recomputed |
| Families, intersections and equivalence, line 25 | **CORRECT**, independently recomputed |
| Specified map, lines 26–29 | **CORRECT**, independently checked on every family and lower-cover incidence |
| Theorem X.2, Step 0, line 37 | **CORRECT** |
| First-branch classification, line 42 | **CORRECT** |
| Second-branch alternatives, line 44 | **CORRECT**, including \(\{rs,rrs\}\) |
| Types I and II, lines 46–49 | **CORRECT** |
| Properties (1)–(3), lines 53–55 | **CORRECT** |
| Moves (i)–(iv), line 59 | **CORRECT**, in both directions |
| Move (R), lines 61–65 | **CORRECT**, for arbitrary admissible sets and units |
| Move (R+), line 67 | **CORRECT**, in both directions |
| Consequence, line 69 | **CORRECT**, with its stated category |
| Proposed additional move, lines 80–86 | **HEURISTIC / NOT CHECKED** |

**Independent finite computation — NUMERICAL.** I wrote new programs directly from the definitions in the assigned working folder (now [`v32/referee/ans386/`](../scripts/general-intervals/v32/referee/ans386/)):

- `independent.py`: realizations, groups, families, sum-freeness and equivalence;
- `check_map.py`: the displayed map and exact lower-cover sets;
- `audit.py`: reconciliation of all verification logs.

No author module was imported or executed. After completing the independent construction and initial checks, I read `exDA.py`, `exDB.py` and `exDC.py` for comparison.

The realization enumerator first lists every submultiset of \(W\) having each prescribed target sum, then searches all compatible selections whose total content is \(W\). Families are obtained by enumerating multiset partitions of every realization class and deleting singleton blocks.

| Quantity | \(A\) | \(B\) |
|---|---:|---:|
| \(|W|\) | 23 | 24 |
| Rank | 16 | 16 |
| Realizations | 2 | 2 |
| Groups | 66 | 62 |
| Families | 515,623 | 515,623 |
| Interval elements | 515,622 | 515,622 |
| Reduced | Yes | Yes |
| Sum-free | Yes | Yes |

The complete realization lists agree exactly with lines 22–23. No additional realization occurs.

On both sides,
\[
|\downarrow R_1|=187,500=12\cdot5^6,\qquad
|\downarrow R_0|=328,125=7\cdot15\cdot5^5.
\]
The intersections are exactly
\[
\downarrow R_1\cap\downarrow R_0
=
\begin{cases}
\{\varnothing,\langle48,96\rangle\},&A,\\
\{\varnothing,\langle198,324\rangle\},&B.
\end{cases}
\]
Consequently,
\[
|D|=187,500+328,125-2=515,623.
\]

For equivalence, the program compares the exact pair
\[
\left(C(f),\,\{\!\{\sigma(g):g\in f\}\!\}\right).
\]
This is an exact signature here because sum-freeness was separately verified. On each side, the only collision consists of the two realizations. Thus the only nonsingleton equivalence class is the stated pair, and the interval has \(515,622\) elements.

The specified map was constructed from its twelve-state local map, its seven-state expansion map, and the twelve ordered class renamings at line 26. It is a bijection on all \(515,623\) families, agrees on the common atom, and sends \(R_i\) to \(R'_i\).

I checked
\[
\alpha(\operatorname{LC}(f))
=\operatorname{LC}(\alpha(f))
\]
for **every family**. Five contiguous chunks covered all families and checked **4,809,374 lower-cover incidences**. Every comparison passed. The unique nontrivial equivalence class is also preserved, so this verifies the stated diagram isomorphism.

The final `python3 audit.py` run returned `PASS`. At most two computational jobs ran concurrently; every job finished well within one minute.

**Step 0 — PROVED.** Every permitted move preserves the diagram, using the cited invariant results. For (i)–(iv), Theorem 9.25 suffices; alternatively, interval preservation and Theorem 9.84 give the required existence of a diagram isomorphism.

The list issue is handled by direct indecomposability. Let \(A_1,A_0\) be the nonempty sets of atoms exclusive to the respective branches. For
\[
a\in A_1,\qquad c\in A_0,
\]
their only common upper bound in the interval is the top. Indeed, every proper element has a unique family representative, which belongs to a branch; no branch contains both atoms.

In a product of two nontrivial factors, atoms in different factors have a common upper bound of rank two. Since the top has rank sixteen, every pair \(a,c\) above must lie in the same factor. Hence all exclusive atoms lie in one factor. That factor’s top contains an exclusive atom from each branch, so it is already the top of the whole interval. The other factor is trivial.

Thus a list has only one nontrivial factor. Splitting cannot provide a route through two nontrivial factors, and (iv) cannot act on the nontrivial factor because its diagram has two realizations over the top.

**Step 1 — PROVED.** The two branch cardinalities differ, so every diagram isomorphism distinguishes \(S_1\) from \(S_0\).

For the first normalized branch,
\[
N(R_1)=\{xx,xxxy\}+6F_3.
\]
None of its components is among the nine exceptional kinds in P5, Theorem 1.2. Thus every normalized-branch isomorphism is induced by a gluing. Proposition 3.7 makes its action on \(xxxy\) a bijection of values. It follows that
\[
N(S_1)=\{ww,wwwt\}+6F_3,\qquad
b_C=\langle wt\rangle,\qquad w\ne t.
\]
The separate pair \(xx\), being a subgroup of \(xxxy\), must map to \(ww\).

For the second branch, the allowable normalized forms are exactly
\[
N(S_0)=
\{rr,rrs\}+F_4+5F_3
\]
or
\[
N(S_0)=
\{rs,rrs\}+F_4+5F_3.
\]
The second form is a genuine gluing possibility. It remains admissible in this argument and has active content \(24\).

Every normalization step adds one element and creates a repeated pair class. Pair classes persist. Therefore:

- For \(S_1\), normalization is either absent or consists solely of
  \[
  w^4t\longmapsto\{ww,wwwt\}.
  \]
- For the first form of \(N(S_0)\), normalization is either absent or consists solely of
  \[
  r^3s\longmapsto\{rr,rrs\}.
  \]
- For the second form of \(N(S_0)\), no normalization step occurred: it has no repeated pair class.

The other possible normalization rules would leave two pair classes or a pure cubic class, neither of which occurs in these final forms.

Reducedness and sum-freeness ensure that no realization has singleton classes. Both realizations therefore have content \(W_C\), and their cardinalities must agree. This gives precisely:

| | Type I | Type II |
|---|---|---|
| \(|W_C|\) | 23 | 24 |
| \(S_1\) | \(\{w^4t\}+6F_3\) | \(\{ww,wwwt\}+6F_3\) |
| \(S_0\) | \(\{r^3s\}+F_4+5F_3\) | \(\{rr,rrs\}+F_4+5F_3\), or \(\{rs,rrs\}+F_4+5F_3\) |

In particular, **every realization class of type II has at most four elements**.

Property (1) follows immediately: a class \(K\) common to both type-I realizations would satisfy
\[
\langle K\rangle=b_C,
\]
so \(K\) would be a pair. But \(S_1\) has no pair class.

Property (3) also holds for every type-I presentation. In the original second branch, the common atom lies below
\[
E_0=\{48,96,221\}.
\]
This squarefree triple is its own component after normalization. The exceptional automorphism allowed by P5 acts only on exceptional components and fixes this component pointwise. The subsequent gluing sends \(E_0\) to a squarefree triple containing the image of the common atom.

Normalization fixes atoms. Moreover, undoing normalization of \(S_0\) changes only its special component. Therefore the image triple is an actual squarefree class \(E\in S_0\), and
\[
wt\subseteq E.
\]

**Excluding every crossing between types — PROVED.** Any finite chain from \(A\) to \(B\) contains adjacent presentations of different types. Fix such a type-I presentation \(C\) and type-II presentation \(D\).

For **(i)**, local gluing preserves realization-class sizes and multiplicities, hence \(|W|\).

For **(ii)**, either orientation requires common nonsingleton realization classes on the type-I side: the common class on the unexpanded side, or the common replacement classes on the expanded side. Type I has none.

Moves **(iii)** and **(iv)** were excluded in Step 0.

For **(R)**, symmetry allows the map to be oriented from \(C\) to \(D\). Let its data be \(X,X',\Phi\), and put
\[
G=w^4t\in S_1.
\]
Neither \(G\) nor the squarefree class \(E\) has an expandable shape. Hence
\[
G\in e_X(S_1),\qquad E\in e_X(S_0).
\]

Suppose \(G\) were contained in a member of a rewritten-system unit \(U\). That member overlaps \(G\). Applying (U1) to \(e_X(S_1)\) forces
\[
U\subseteq e_X(S_1)
\quad\text{and}\quad G\in U.
\]
The second conclusion uses the clause forbidding a member outside \(U\) from overlapping a member of \(U\).

Now \(E\) overlaps \(G\), because both contain \(wt\). Applying (U1) to \(e_X(S_0)\) therefore forces
\[
U\subseteq e_X(S_0),
\]
and consequently \(G\in e_X(S_0)\).

No permitted expansion produces a five-element member. Thus \(G\) would already be a class of \(S_0\), contradicting property (1).

Therefore \(G\) is a core group, and
\[
\Phi(\langle G\rangle)=\langle\psi(G)\rangle.
\]
Every expansion has two members, so decoding cannot alter this singleton family:
\[
\alpha(\langle G\rangle)=\langle\psi(G)\rangle.
\]
Rank preservation gives
\[
|\psi(G)|-1=4,
\]
so \(\psi(G)\) has five elements. It must be contained in a realization class of \(D\), whereas every such class has at most four elements. This is impossible.

This excludes every move (R), including its special cases (B′) and (N*), in either direction.

For **(R+)**, one endpoint must have a member \(a^4b\) common to every rewritten realization. Expansions cannot create it, so it is already common to all original realizations of that endpoint. Type I has no common nonsingleton class, and type II has no five-element class. Neither endpoint can supply the required side.

These arguments apply to every presentation with diagram \(\mathcal Q\). Moves within one type may change values, class placements or the chosen diagram isomorphism, but the classification and the squarefree class \(E\) are re-established at each vertex. Such moves cannot remove the obstruction.

A useful wording clarification at lines 54 and 65 is to replace property (2) by:

> Every realization class of type II has at most four elements.

This is already proved by the displayed classification and makes the final containment contradiction explicit. It is not an additional hypothesis or a substantive repair.

**Optional extension beyond sum-free intermediates — PROVED in a specified category.** The V.1/V.2 argument extends to this example.

Use the same interpretation as ANS-383: permit arbitrary finite positive-integer pairs for (B′), (N*), (R) and (R+), retain **all** their defining conditions with actual family equivalence, and keep (i)–(iv) on their originally defined domain.

Suppose an arbitrary pair has diagram \(\mathcal Q\). The maximal families give exactly two realizations. P5 applies to their nonsingleton classes without numerical sum-freeness, so the preceding branch classification still holds. Their active contents initially have cardinalities \(23\) or \(24\); singleton classes must now be accounted for.

Let \(a_i(w)\) be the singleton multiplicity of \(w\) in realization \(S_i\). Suppose \(a_0(w)>a_1(w)\). Equality of output multiplicities supplies a nonsingleton class \(K\in S_1\) with \(\sigma(K)=w\). Some copy of \(w\) is nonsingleton in \(S_1\), in a class \(C_1\). Positivity implies \(w\notin K\), so these are different classes.

Replace them by
\[
C_1-\{w\}+K,\qquad \{w\}.
\]
This preserves content and class sums, producing another realization \(S_1^*\). Its singleton multiplicity at \(w\) increases, so \(S_1^*\ne S_1\).

Each possible branch shape has seven classes of size at least three. Removing two classes leaves an unchanged class \(H\) of size at least three. If \(S_1^*=S_0\), then \(\langle H\rangle\) would belong to both branches and have rank at least two, contradicting their intersection \(\{\varnothing,b_C\}\). Thus \(S_1^*\) would be a third realization, also impossible.

By symmetry, the singleton multisets agree. Subtracting them from \(W\) makes the two active contents equal, recovering exactly the two types above.

The crossing arguments then remain valid with active content replacing \(|W|\). Common singleton classes do not affect \(G\), \(E\), overlap, units or the rank-four singleton image.

Diagram preservation also survives in this category. The packing and rewriting arguments are combinatorial; (R) and (R+) retain their full equivalence condition. For (B′), cancellation of a common subfamily remains valid without sum-freeness because
\[
\Delta(f)=
\sum_{g\in f}e_{\sigma(g)}
-\sum_{a\in C(f)}e_a
\]
is additive and
\[
f\approx g\iff\Delta(f)=\Delta(g).
\]

Consequently, **the two examples remain disconnected even with nonreduced and non-sum-free intermediate pairs under this precise extension**. This conclusion does not extend Theorem 9.84 beyond its hypotheses.

**Scope and dependencies.** Theorem X.2 gives the claimed negative answer to sufficiency of the listed moves. Its proof remains dependent on the cited P5 classification and local-isomorphism results, together with the established diagram invariants; those general theorems were consulted rather than independently re-proved here.

The finite example and specified map were independently exhaustively checked. Section 3 remains an unchecked proposal for enlarging the move list. No minimality or novelty claim is established, and no network search was performed.