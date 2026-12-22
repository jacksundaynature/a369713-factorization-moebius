> Note added on publication (2026-12-22): this report refers to `conn_frozen.md` (a frozen draft of Sections 20 and 21 of the working notes). The published text is `papers/general-intervals/moves.md` for Sections 18–23 and `scripts/general-intervals/rank6/` for rank six; the corrections asked for here are included there.

**Referee report on REQ-330**

References are to lines of `conn_frozen.md`. Mathematical arguments and numerical checks are distinguished below.

1. **Sections 20.1–20.3: CORRECT.**

   - **20.1, lines 7–15:** The unit definition, endpoint clarification, converse argument and finite-search bound correctly implement ANS-329.
   - **20.2, lines 19–21:** The added rank-three argument correctly closes the gap in Proposition 19.5.
   - **20.3, lines 27–31:** The corrected nonconnection proof is valid for the stated singleton presentations; its limitation concerning additional factors is correctly recorded.

2. **Proposition 20.4: CORRECT.**

   **Proof verification.** The following makes the direction and list issues explicit.

   - A forward replacement requires a common class by (C1); an inverse replacement requires common classes by (C3). Both are excluded by (P). A splitting factors the number of realizations, so one factor has exactly one realization. Its nonempty classes would occur in every global realization, contradicting (P). Move (iv), including its inverse, requires a value-injective member. Starting from a singleton list, inverse splitting cannot occur before a splitting. Thus every reachable list remains a singleton.
   - Move (i) is precisely (B′) with no units: (b) handles realizations and (c) handles the remaining fibres. The certificate conditions are symmetric under inversion, so the argument covers both directions.
   - Suppose \(C\) lies in a unit class. Condition (U1), applied first to \(R\), forces \(C\in U\subseteq R\). Since \(E\) overlaps \(C\), applying (U1) to \(S\) forces \(U\subseteq S\). This makes \(C\) common to the two realizations, a contradiction. The same reasoning applies to \(E\). Furthermore, any common subgroup \(H\subseteq C,E\), \(|H|\ge2\), belongs to the kernel: otherwise \(C\) overlaps a unit class, giving the same contradiction.
   - Condition (a), with one member, therefore gives
     \[
     \psi(H)\subseteq\psi(C),\psi(E),
     \]
     proving overlap of the images. The height of \(\{\!T\!\}\) in \(D\) is exactly \(|T|-1\): each binary merger increases rank by one, and successive mergers attain that length. Since
     \(\alpha(\{C\})=\{\psi(C)\}\), its height is preserved, hence
     \[
     |\psi(C)|=|C|=4.
     \]
   - A common target class in the kernel would pull back to a common source class. A common target class inside a unit forces that whole target unit into both realizations; (b) then puts the corresponding nonempty source unit into both source realizations. Both alternatives are impossible.

   Thus (P) is preserved by every applicable move, in either direction. \(B_1\) satisfies (P), while \(A_1\) has no group of size four. No mathematical correction is needed; adding the explicit singleton-list observation would improve line 55.

   **Independent numerical verification.** My program enumerated realizations and multiset partitions directly from the definitions, without importing supplied code.

   | Quantity | \(A_1\) | \(B_1\) |
   |---|---:|---:|
   | Reduced and sum-free | yes | yes |
   | Realizations | 2 | 2 |
   | Groups \(|M|\) | 12 | 15 |
   | Largest group | 3 | 4 |
   | Families \(|D|\) | 118 | 118 |
   | Interval elements | 117 | 117 |

   The realizations are exactly those in lines 46–47. Both rank distributions are
   \[
   (1,10,27,37,29,12,1).
   \]
   Exact graph search constructed both an interval isomorphism and a diagram isomorphism. Each diagram has 116 singleton fibres and one double fibre. Neither interval contains an element of type \(\Delta\).

3. **Section 20.5: CORRECT as a conditional computer-assisted method.**

   **What is decided.** The computation constructs move-graph components among the supplied types, while exact interval-isomorphism tests separate false matches of the interval invariant. Equality of that invariant alone does not decide isomorphism.

   Identifying those components with unrestricted presentation connectivity requires completeness of the type lists and of the relevant move searches. Checking a discovered \(\alpha\) on all families, covers and fibres certifies a positive connection; failure of the preliminary restricted exchange search does not certify nonconnection.

   The splitting reduction in line 67 should explicitly add:

   > Encode a split product in disjoint coordinates. Local gluings, replacements and (B′) acting on one factor extend to that encoding; exchanges of value-injective factors must also be included.

   For the final 18 cases, the negative argument is particularly clean. Their realization counts are prime and they have no common class. These properties persist under (B′), excluding replacements, splittings and move (iv) throughout a component. With complete type lists, and exactly two local-gluing classes in each case, exhaustive (B′) testing between those classes suffices: local gluings transport (B′) certificates.

   **Implementation qualification.** `CONN/rel.inc:82–84` caps the certificate search at 5,000 candidate isomorphisms. This routine is therefore not an unrestricted exhaustive search in general. It does **not** affect the recorded final 18 negative runs: `g18.txt` reports zero candidate (B′) isomorphisms before that capped stage. I also recomputed the numbers of all nonoverlapping systems of the displayed units for its 36 representatives; all match the recorded system counts. The text should document this distinction.

   I did not independently rerun the complete census or prove completeness of its input lists. The full census numbers retain that dependency.

   **Independent spot-checks.** I selected these three cases from `CONN/g18.txt`:

   | Representative IDs | Realizations per side | \(|M|\) per side | \(|D|\) per side | Interval size | Rank distribution |
   |---|---:|---:|---:|---:|---|
   | 159505 / 243539 | 3 | 22 | 218 | 214 | \(1,16,51,73,54,18,1\) |
   | 235776 / 235771 | 3 | 28 | 261 | 255 | \(1,19,59,88,66,21,1\) |
   | 234603 / 234093 | 3 | 29 | 278 | 272 | \(1,20,66,95,68,21,1\) |

   All six representatives are reduced and sum-free. For each pair, exact search constructed interval and diagram isomorphisms, and direct tests of every rank-three lower interval found **no element of type \(\Delta\)**.

   The encoded witnesses were converted to positive integer witnesses, checking that all submultiset-sum equalities were preserved. Interval covers were additionally checked directly by merging evaluated entries.

4. **Section 21, “branch diagram,” line 105: CORRECT, with a definition clarification.**

   “Compatible with all intersections” must mean that the branch maps agree on overlaps **and map those overlaps onto the corresponding target intersections**. Equivalently, both the maps and their inverses must glue. Agreement on source overlaps alone would not guarantee global injectivity.

   With a bijection of maximal branches and that intersection condition, the branch maps glue to an order isomorphism \(D\to D'\). Requiring
   \[
   f\approx g\iff\alpha(f)\approx\alpha(g)
   \]
   for **all** families, including families from different branches, induces an order isomorphism of the quotients by Lemma 1.1. Conversely, a diagram isomorphism restricts to exactly these compatible branch maps. Thus the proposed move is equivalent to diagram isomorphism.

   The atom-level formulation is likewise correct under the stated atomistic hypotheses, provided fibre preservation concerns the induced map on all realized atom sets.

The independent checker and its results are retained as `independent_check.py`, `results.json` and `certificates.json` in the assigned working folder. No network access was used.