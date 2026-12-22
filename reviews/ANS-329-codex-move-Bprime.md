> Note added on publication (2026-12-22): this report refers to `Bprime_frozen.md` (a frozen draft of Sections 18 and 19 of the working notes). The published text is `papers/general-intervals/moves.md` for Sections 18–23 and `scripts/general-intervals/rank6/` for rank six; the corrections asked for here are included there.

**Referee report on REQ-329**

Line references below refer to `Bprime_frozen.md`.

1. **Definitions 19.1–19.2: CORRECT** (lines 48–59).

   For clarity, define a unit explicitly as “a nonempty submultiset of the classes of some realization.” With this interpretation, restrictions are unambiguous, including multiplicities. Nonoverlap between different units makes the decomposition in line 54 unique.

   Condition (c) is finite and decidable: enumerate realizations, \(D\), and their evaluations, then compare the specified non-realization families. The units, branch isomorphisms, and kernel bijection also have finite search spaces, so existence of an entire (B′) certificate is decidable from the two pairs alone.

   Although (a) quantifies over arbitrary finite families, it too is finite to check. For each \(T\), only families with
   \[
   r\le \left\lfloor\frac{\max(|T|,|\psi(T)|)}2\right\rfloor
   \]
   can satisfy either containment.

2. **Theorem 19.3: CORRECT**, with one wording correction in step 4.

   - **Step 1, line 63: CORRECT.** Every group has at least two entries, so containment in both a realization class and a unit class implies overlap. Condition (U1) therefore forces the claimed component assignment. Conversely, componentwise packings combine.
   - **Step 2, line 64: CORRECT.** If \(h\) belongs to a unit component, (U1) forces its containing member \(h'\) into that component. If \(h\in M^K\), then \(h'\) cannot belong to a unit component, since containment is transitive.
   - **Step 3, line 65: CORRECT.** Condition (a) preserves packing on the kernel. Conditions (b) and the branch isomorphisms give the global bijection; the intrinsic decomposition makes the branch maps compatible.
   - **Step 4, line 66: CORRECT after clarifying the endpoint sentence.** For arbitrary families,
     \[
     f\sim g
     \iff
     \{\sigma(F):F\in f\}+C(g)
     =
     \{\sigma(G):G\in g\}+C(f).
     \]
     Thus removing a common subfamily preserves equivalence by cancellation, and adding one preserves equivalence. Here \(h\) removes entire equal unit components. Consequently, every remaining unit component is \(0\) or \(U_j\), and the asserted additivity of \(\alpha\) across those components is valid; no additivity inside a unit is required.

     Replace “if one is, \(h=0\), which was excluded” with:

     > Neither \(f'\) nor \(g'\) is a realization: if \(f'\) were one, its maximality and \(f'\preceq f\) would force \(f'=f\), contradicting the assumption that \(f\) is not a realization.

     The converse is valid. Apply (U2) on the target side, remove the equal target unit components, and use \(a_j^{-1}(0)=0\), \(a_j^{-1}(U'_j)=U_j\). The resulting preimages satisfy the hypotheses of (c), read backwards. Step 3 ensures that realizations and non-realizations correspond.
   - **Step 5, line 67: CORRECT.** The resulting commuting order isomorphisms form a diagram isomorphism, which preserves marks by the diagram-to-marks direction of Theorem 9.49.

3. **Proposition 19.5: GAP in the proof as written; the statement is CORRECT after repair** (lines 73–74).

   For ambient rank at least four, the written argument is correct. The families \(f,g\) have rank three, hence are not realizations, so (U2) applies. Their disjoint member sets make equal restrictions necessarily empty; the subsequent exclusions of nonempty restrictions are valid.

   The proposition states no rank restriction, but at rank three \(f,g\) are realizations and (U2) cannot be invoked. Add:

   > In rank three, \(f=\{ccc,xe\}\) and \(g=\{cc,cxe\}\) are realizations with no common class. If any of the six listed groups lies in a unit class, (U1) forces one of \(ccc,xe,cc,cxe\) to belong to the unit. Each of these overlaps a class of the other realization. Applying (U1) again forces the nonempty unit to be contained in both \(f\) and \(g\), a contradiction.

   This covers rank three; smaller ambient rank is impossible. The conclusion in line 76 follows.

4. **Remark 19.4: CORRECT** (line 71).

   - With \(s=0\), conditions (a)–(c) recover local gluings; omitted realization comparisons follow from (b).
   - For isolated branches, whole realizations are units. Branch isolation gives (U1), and absence of proper coincidences gives (U2). The kernel is empty, recovering Proposition 9.36 and hence move (B).
   - For a value-injective factor, take its unique realization as the unit. A group occurring in both factors would contradict injectivity of the product map in Proposition 2.6. This gives (U1). Product injectivity and value-injectivity force equal factor components in equivalent families, giving (U2). Exchanging that factor supplies the required branch isomorphism.

5. **Example 18.1 and applicability of (B′): CORRECT by independent exhaustive computation.**

   I wrote `check_bprime.py` in the assigned working folder before reading the supplied programs. It imports no author code.

   | Quantity | A | B |
   |---|---:|---:|
   | Realizations | 3 | 3 |
   | Groups \(|M|\) | 14 | 16 |
   | Families \(|D|\) | 284 | 284 |
   | Interval elements | 266 | 266 |
   | Reduced and sum-free | yes | yes |

   The realizations are exactly those displayed in lines 29–32. Both rank distributions are
   \[
   (1,11,39,72,78,49,15,1).
   \]
   Both diagrams have 249 singleton fibres, 16 fibres of size two, and one fibre of size three.

   An explicit certificate uses
   \[
   U_1=\{22,69\},\quad U_2=\{66,99\},\qquad
   U'_1=\{1.13.13\},\quad U'_2=\{199\}.
   \]
   The unit isomorphisms send
   \[
   22\mapsto13.13,\quad69\mapsto1.13,\qquad
   66\mapsto99,\quad99\mapsto19,
   \]
   with bottoms and tops mapped correspondingly. The kernel map is:

   | Source group | Target group |
   |---|---|
   | \(13\) | \(12.15\) |
   | \(16\) | \(9.12\) |
   | \(25\) | \(8.13\) |
   | \(28\) | \(3.13\) |
   | \(39\) | \(9.15\) |
   | \(55\) | \(88\) |
   | \(58\) | \(38\) |
   | \(258\) | \(3.8.13\) |
   | \(555\) | \(888\) |
   | \(558\) | \(388\) |

   **Numerical checks:** (U1), (U2), inter-unit nonoverlap, the branch isomorphisms, and (a)–(c) all passed. Condition (c) involved 137 families and 18,769 ordered comparisons. Additionally, all 80,656 ordered pairs in \(D^2\) were checked for preservation of packing and equivalence. The induced interval map preserves all 971 covers.

   Exhaustive graph-isomorphism enumeration found exactly **144 interval isomorphisms**. All preserve the displayed \(\Delta\) element and its mark.

   **Nonconnection by the known moves: CORRECT for the two singleton presentations, with a proof clarification to line 40.** Throughout either local-gluing class, there are three realizations and no class common to all of them. Therefore:

   - Neither direction of replacement applies, by (C1)/(C3).
   - A nontrivial splitting would factor the realization count \(3\); one factor would have a unique realization, whose nonempty classes would occur in every global realization—a contradiction.
   - The member is not value-injective.
   - Move (B) cannot apply, because branches intersect nontrivially.

   Starting with a singleton list, inverse splitting cannot occur before a splitting. Thus every reachable presentation remains in its local-gluing class. Since \(|M(A)|=14\ne16=|M(B)|\), these classes differ.

   The parenthetical assumption about uniqueness of factorizations in line 40 is unnecessary for this singleton claim and should be removed. It does not establish the stronger claim after adjoining arbitrary extra factors.

   As an additional numerical check, all 62 proper nonempty endpoint subsets for A and all 30 for B failed (P1), so neither displayed pair admits a splitting even before testing (P2).

These computations concern Example 18.1 only; I did not repeat the broader search statistics in Sections 18–19. No network access was used.