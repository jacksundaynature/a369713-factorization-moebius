# Referee report on general intervals

**Overall verdict: MAJOR GAP.**

The unresolved issue is the computational certification of Theorem 4.1(iv), and consequently Corollary 4.2. The structural reduction to finitely many cases is sound, but the referenced programs and their complete relation-space enumeration were unavailable in the supplied working folder and the indicated public repository. My bounded recomputation does not replace that unbounded certificate.

I found **no counterexample to the requested numbered theorems**. I did find a false assertion in the general formulation of Example 6.2: its stated hypotheses do not imply sum-freeness. The particular numerical example is correct.

Throughout this report, line references without a filename refer to `paper_under_review.md`. Computational results below are **numerical verification over explicitly stated finite ranges**, not proofs of unrestricted claims.

## Verdicts by claim

| Claim | Lines | Verdict | Finding |
|---|---:|---|---|
| Lemma 1.1 and the cover description | 22–26 | **CORRECT** | A prescribed representative can be lifted through subsequent merges. Rank is the decrease in the number of entries. |
| Value-injective reduction to [P5] | 35 | **CORRECT** | Injectivity forces a unique realization and identifies the interval with its formal packing down-set. |
| Theorem 2.3 | 39–41 | **CORRECT** | Conditions (a), (b), and (c) respectively transport packing, admissibility, and equality of represented elements. |
| Lemma 2.5 | 45–47 | **CORRECT** | Sum-freeness distinguishes merged entries from surviving original values, including their multiplicities. |
| Proposition 2.6 | 51–58 | **CORRECT** | All three numbered hypotheses have the stated roles. The additional assumption at line 56 is unnecessary. |
| Lemma 3.1 | 64–66 | **CORRECT** | A simple lower cover of a non-simple element must arise by splitting a two-element group. |
| Lemma 3.2 | 68–70 | **CORRECT** | The argument uses multiset intersection and union correctly and produces a forbidden group sum. |
| Theorem 3.3 | 72–84 | **CORRECT** | The argument survives multiple representatives, repeated merged values, and coincidences between split parts and existing entries. Details below. |
| Corollary 3.4 | 86–88 | **CORRECT** | Fixing simple elements in both directions ensures that the remaining elements stay non-simple, allowing rank induction. |
| Theorem 3.5 | 90–99 | **CORRECT** | In particular, the uniqueness argument for a representative consisting of two pairs is valid. |
| Theorem 4.1(i)–(iii) | 117–123 | **CORRECT** | The greatest-lower-bound argument and the one-value and rank-two cases are valid. |
| Theorem 4.1(iv) | 125–127 | **GAP** | The structural enumeration and relation-space realization argument are valid, but the claimed exhaustive computational output is not certified by the supplied material. |
| Theorem 4.1(v) | 129 | **CORRECT conditional on (iv)** | The induction follows once the degree-six exclusion is established. |
| Corollary 4.2 | 131 | **GAP, inherited** | It follows from Theorem 4.1; it has no additional defect. |
| Theorem 5.2 | 137–150 | **CORRECT** | Conditions (C2) and (C3) suffice for quotient compatibility. The four local finite checks were independently reproduced. For \(\varepsilon=0\), the \(uv\) terms should explicitly be omitted. |
| Conjecture 7.1, “if” direction | 167–174 | **CORRECT** | For completed finite sequences of the stated operations, compose the factor isomorphisms, product isomorphisms, and normalization isomorphisms. This does not require Theorem 4.1 or confluence. |

## Proof audit

### Representatives, local gluings, and products

**Proved.** Lemma 1.1 allows a prescribed representative of the lower element because every merge of numerical entries can be implemented by merging their underlying classes in that representative. Coincident entry values do not obstruct choosing occurrences.

The value-injective assertion at line 35 is also correct. Every realization represents the same top element \(y\), so injectivity forces all realizations to be the same family \(G\). Then \(D=\downarrow G\), and Lemma 1.1 identifies the order with packing.

The converse should not be inferred: a unique realization need not imply value-injectivity. For example, an upper interval always has a unique full-class realization, but its intermediate elements can have multiple representatives.

For Proposition 2.6:

- **(P1)** gives the decomposition of realizations and admissible families.
- **(P2)** separates group sums, and also implies \(M_1\cap M_2=\varnothing\).
- **(P3)** separates the content differences remaining after the two multisets of merged sums have been identified. The sign used in the proof is legitimate because the definition of \(\Delta_i\) allows the ordered pair of families to be reversed.
- For order preservation, a group assigned to a member of \(M_2\) would itself belong to \(M_2\), ruling out a member of \(M_1\).

Nothing in this proof uses the additional assumption concerning entries of \(y\).

### Theorem 3.3: the delicate steps

**Proved.** I found no defect in steps 1–5.

1. **Maximal merged values.** A lower cover retaining \(s\) forces an entry of the other top that contains \(s\) coordinatewise. Equality of the maximum coordinate sums then forces that entry to equal \(s\).

2. **Multiplicity of \(s\).** Splitting any entry cannot create \(s\), because both resulting parts have strictly smaller coordinate sum than the split entry. This includes splitting one occurrence when several occurrences have value \(s\). Thus the minimum multiplicity among lower covers is exactly \(m-1\).

3. **The sets \(P,P'\).** These must include splittings from **all representatives**. With that interpretation, the argument is valid. If
   \[
   Z_0+p=Z'_0+p',
   \]
   then two distinct pairs \(p,p'\) of the same sum have no common value, with multiset multiplicity understood. Therefore
   \[
   p=\Delta^-,\qquad p'=\Delta^+,\qquad \Delta=Z_0-Z'_0.
   \]
   This forces each set of pairs to be a singleton.

   Consequently, every possible representative group for the selected entry has all its splittings giving that same pair. Splitting off individual elements shows that a group of size at least three must consist of equal values; splitting \(1\) versus the rest and \(2\) versus the rest then leaves only size three. Thus the stated alternatives—a pair or \(w^3\)—are exhaustive.

4. **Coincidences in the displayed multiset identity.** If \(u\ne\beta_1+\beta_2\), the occurrence of \(u\) on the right must occur in \(p'\), since neither \(u_1\) nor \(u_2\) equals \(u\). Sum-freeness then forces \(p'=\{w',2w'\}\). The subsequent cancellations remain valid with multiplicities: \(w'\) must be one of the \(\beta_i\), and the other \(\beta_i\) must be one of the \(u_i\). The newly merged entry \(w'+u_1\) cannot be an original value. This forces the corresponding triple alternative for \(p\), giving the contradiction.

5. **Only one merged value remains.** Once all merged entries are copies of \(s\), their equal multiplicities cancel from \(\Delta\). Its positive and negative parts are supported on original values. Hence both split pairs consist of original values, ruling out triple representatives. The two content equations then force \(p=p'\).

### Theorem 3.5: the three-block case

**Proved.** The uniqueness argument at line 99 is correct.

The content of a representative of the non-simple rank-two element has four entries, and every representative consists of two pairs. If a different pair \(\rho\) has the same sum as \(\pi\), then \(\rho\cap\pi=\varnothing\). Since both have size two and lie in the same four-entry content,
\[
\rho=C-\pi=\pi'.
\]
The remaining pair is then \(\pi\). Thus the family itself has not changed.

Its lower covers are therefore exactly the one or two simple elements associated with its pairs. Comparing these with the deletion groups \(T-w\) gives precisely the two stated three-block possibilities. The argument for \(|T|\ge4\) also works, including the content comparison after splitting one \(a\) off \(G\).

### Theorem 4.1: what is established and what remains uncertified

**Proved: part (i).** For an element already in the interval,
\[
Y\le\langle G\rangle\quad\Longleftrightarrow\quad C(Y)\subseteq G.
\]
The reverse implication follows by packing any representative of \(Y\) into \(G\). Thus the indicated common lower bounds really have greatest elements. Their ranks give the intersection size required for Lemma 3.2.

**Proved: part (ii).** If there is only one atom, every pair contained in every representative group equals one fixed pair \(\pi\). A group of size at least three then forces \(\pi=uu\) and all such groups to be powers of \(u\). In that case their sums determine their exponents. Otherwise all groups are copies of \(\pi\). Both cases give value-injectivity throughout the down-set, not merely uniqueness of the top representative.

**Proved: structural completeness of part (iv).**

- In the **type-A case**, one must enumerate every pair \(\pi\) together with every group \(G\) of the required multiplicity shape. The pair may use existing letters, one new letter, or two new letters. The reduction in the manuscript permits all these cases.
- In the **all-type-B case**, the selected lower cover has a table representative with two groups. Lemma 1.1 permits lifting that prescribed representative. A cover either adds an unused original block to a group, creates a new pair, or merges the two groups. The last option would give a simple top and is excluded.
- The **three-pair shortcut** is valid. Sum-freeness fixes content and the number of merged entries, so every representative of that rank-three top also consists of three pairs. If the displayed pair types already exhaust the allowed atom count, an additional pair type excludes an isomorphism. If no additional pair type occurs, uniqueness of a family with the prescribed content forces the displayed representative. Moreover, a collision between two subfamilies would, after adding the complement of one, give a second family with that full content. Hence the generic down-set suffices.

**Proved: finiteness and realization of relation spaces.** The bounded integer box is finite, so it has only finitely many spans. For a realizable span \(V\), summing coordinates of the values produces a strictly positive vector orthogonal to \(V\).

Conversely, for a rational subspace satisfying the stated conditions, Stiemke’s alternative supplies a strictly positive vector in \(V^\perp\). Choose it rational and clear denominators. Choose an integral basis of \(V^\perp\); after adding sufficiently large multiples of the positive vector, the displayed construction gives positive integer coordinates. The coordinate rows span \(V^\perp\), so the exact relation space is \(V\). Excluding \(e_i-e_j\) ensures distinct values.

**Uncertified:** the assertion that all these spaces were enumerated and that their exact isomorphism tests produce precisely the stated table. The bounded integer search below supports it but does not establish it for arbitrary values and dimensions.

### Theorem 5.2

**Proved, with the independently checked finite local maps.**

The preliminary assertion \(M'\subseteq M\) is correct: both replacement classes are subgroups of \(G\), and the residual realization family is unchanged. Since \(W'\) has the same support of values as \(W\), the target is sum-free.

For \(\varepsilon=1\), the only group that can be shared between the local part and a residual class is \(uv\). Thus occurrences of \(uv\) outside \(G\) are explicitly allowed and handled by the split \(m=m_1+m_2\).

Step 2 makes sums of type-\(G\) groups individually identifiable. Together with (C2), it identifies the entire subfamily \(z_G\) from the numerical element. Cancelling that subfamily leaves exactly the residual equivalence relation in step 3. On the target side, **the final clause of (C3)** supplies the corresponding separation; (C2) alone is not being silently transferred to \(M'\).

The local map preserves families containing \(uv\), hence also those not containing it. Therefore \(\Phi_0(z_G)\) again consists only of type-\(G\) groups. This makes the quotient map in step 5 well defined. The packing argument correctly allocates the remaining copies of \(uv\) between the two sides; other residual groups cannot enter a type-\(G\) target.

The independent finite check gave:

| \(k\) | \(\varepsilon\) | Elements | All isomorphisms | Compatible isomorphisms |
|---:|---:|---:|---:|---:|
| 3 | 0 | 3 | 1 | 1 |
| 3 | 1 | 7 | 2 | 1 |
| 4 | 0 | 5 | 2 | 2 |
| 4 | 1 | 12 | 1 | 1 |

For \(\varepsilon=0\), there is no shared group: omit \(v\) and all \(uv\) terms and set \(m=0\).

### Checks of the cited [P5] statements

The permitted inputs say what the manuscript needs:

| [P5] input | Location in [P5] | Check |
|---|---:|---|
| Theorem 1.1 | Line 59 | Classifies lower intervals through gluings of normal forms. |
| Theorem 2.14 | Line 298 | Its exceptional case (c) is not sum-free. Case (b) concerns two blocks and does not obstruct the application to \(G\) of size at least three. |
| Theorem 4.1 | Line 366 | Gives exactly the five shapes and partner families reproduced here. |
| Theorem 5.2 | Line 398 | Has precisely the four R2 cases used here. |
| Proposition 5.5 | Line 408 | Supplies preservation of the interval under normalization, as required for the conjecture’s “if” direction. |

## Independent recomputation

All programs use only the Python standard library. They were written in the working folder, without using the author’s programs.

Commands:

```sh
python3 verify.py > verification.log 2>&1
python3 examples.py > examples.log 2>&1
python3 patterns.py > patterns.log 2>&1
```

The engine enumerates multiset partitions of the original blocks, evaluates their numerical sums, retains every representative of each numerical element, and constructs covers by directly merging pairs of entries. Exact backtracking on cover graphs verifies isomorphisms; rank counts alone are not treated as sufficient.

Computations ran sequentially. The main run took approximately **19.0 seconds**, with reported peak resident memory **421,281,792 bytes**. The example run took approximately **0.184 seconds**, with peak **27,951,104 bytes**. No computation reached a resource cutoff.

`nice` was refused, so the computation ran without it as authorized. An attempted address-space limit was rejected by the platform; the main enumeration instead checked resident memory against a 3 GB stopping threshold.

### Exhaustive one-dimensional range

The range was every nonempty multiset \(W\) with **1–7 blocks**, each value in **\(\{1,\ldots,6\}\)**, and every attainable top. The empty case is trivial and was not counted.

| Quantity | Count |
|---|---:|
| Original multisets \(W\) | 1,715 |
| All intervals \([W,y]\) | 113,417 |
| Sum-free intervals | 64,885 |
| Sum-free intervals with non-simple top | 41,383 |
| Sum-free upper intervals \(U(T)\), \(|T|\ge3\) | 497 |
| Distinct equal-lower-cover pairs of rank at least two lying in a common sum-free interval | 2,089 |
| Separated choices \((W,y,u,k,\varepsilon,v)\) tested for Theorem 5.2 | 8,105 |

**Numerical results:**

- **Theorem 3.3:** no non-simple twin pair.
- **Theorem 3.5:** all 2,089 twin pairs have one of the three stated forms, with the actual common value labels checked.
- **Theorem 4.1:** every pair between the enumerated upper intervals and non-simple down-sets was classified using invariant filtering followed by exact isomorphism testing. There were **318,696 isomorphic pairs**; every one was value-injective on both sides and had a listed partner pattern.
- **Theorem 5.2:** all 8,105 separated replacements were isomorphic. Replacement targets can have eight blocks. All source intervals satisfying separation in this bounded range had a single realization, so the separate two-dimensional tests below are material.

The Theorem 4.1 matches, counted as actual source/target instances rather than abstract isomorphism classes, were:

| Shape of \(T\) | Matches |
|---|---:|
| \((3)\) | 9,072 |
| \((2,1)\) | 275,562 |
| \((4)\) | 810 |
| \((3,1)\) | 29,700 |
| \((4,1)\) | 3,552 |

There were no other matches.

### Independent structural pattern enumeration for Theorem 4.1(iv)

The program `patterns.py` reconstructs the type-A and type-B candidate families up to renaming, applies the atom bound, and identifies the stated three-pair shortcuts.

It does **not** enumerate their additive relation spaces.

| \(n\) | Shape of \(T\) | Type-A patterns | Type-B patterns | Union | Three-pair shortcuts |
|---:|---|---:|---:|---:|---:|
| 4 | \((2,1,1)\) | 5 | 0 | 5 | 0 |
| 4 | \((3,1)\) | 6 | 15 | 15 | 7 |
| 4 | \((2,2)\) | 7 | 32 | 32 | 13 |
| 5 | \((3,1,1)\) | 3 | 0 | 3 | 0 |
| 5 | \((4,1)\) | 6 | 13 | 16 | 0 |
| 5 | \((3,2)\) | 2 | 0 | 2 | 0 |
| 6 | \((4,1,1)\) | 3 | 0 | 3 | 0 |
| 6 | \((5,1)\) | 4 | 0 | 4 | 0 |
| 6 | \((4,2)\) | 3 | 0 | 3 | 0 |

One-value cases are handled analytically by part (ii). The remaining shapes are excluded by part (i) and the induction hypothesis. These counts provide a reproducible structural checklist for the missing certificate.

### Examples 6.1, 6.2, and Section 7

**Numerical verification.**

| Example | Result |
|---|---|
| 6.1, source and target | Both have 87 elements, rank counts \(1,6,17,28,25,9,1\), and two realizations. Both are sum-free and are isomorphic. |
| 6.1, admissible groups | \(|M|=11\), \(|M'|=9\), as stated. |
| 6.1, Proposition 2.6 | Exhausting nontrivial top bipartitions gives no split satisfying (P1)–(P3), on either side. |
| 6.2, \(W=\{3,4,4,4,5\}\), \(y=\{8,12\}\) | 11 elements, rank counts \(1,4,5,1\), two realizations, sum-free. |
| 6.2, automorphisms | Exactly six; all preserve simple elements. The atoms \(ab,ac,bc\) form the stated three-element orbit; \(cc\) is fixed. Exactly two automorphisms come from local gluings. |
| Section 7, ten-element pair | Both have ten elements and rank counts \(1,2,3,3,1\); exact isomorphism confirmed. The first is not sum-free. The second is sum-free and value-injective. |

### A separate two-dimensional example with multiple realizations

Let
\[
u=(1,0),\qquad v=(0,1),\qquad a=(0,3),\qquad b=(0,5),
\]
and take
\[
W=\{u^5,v^2,a^2,b\},\qquad
y=\{4u+v,\ 6v,\ u+6v\}.
\]
Use \(G=u^4v\). The replacement is
\[
W'=\{u^6,v^2,a^2,b\},\qquad
y'=\{2u,\ 3u+v,\ 6v,\ u+6v\}.
\]

The residual realizations are
\[
R_1=\{vb,\ ua^2\},\qquad R_2=\{uvb,\ a^2\}.
\]
Thus \(uv\) can occur **outside \(G\)**, and \(v+b=a+a\) supplies a genuine residual coincidence.

**Proved:** (C1) and (C3) follow from the coordinate requirements of \(4u+v\), respectively \(2u\) and \(3u+v\). Type-\(G\) groups have first coordinate at least two, while all residual groups have first coordinate at most one, establishing the required sum separation.

**Numerically verified:** both intervals are sum-free, have exactly two realizations, and are isomorphic with **150 elements** and rank counts
\[
1,6,18,35,46,33,10,1.
\]
Their admissible-group counts are \(13\) and \(11\).

## Errors, gaps, and proposed repairs

1. **Theorem 4.1’s unrestricted finite base lacks an available certificate.**

   Exact sentence, line 127:

   > “The result is the table for \(n=4,5\) and no pair for \(n=6\).”

   The named `reltypes.py`, `base.py`, and `check_base.py` for this computation were unavailable at the indicated location. The manuscript does not provide case counts, relation-space representatives, or another certificate from which the result can be audited.

   **Repair:** supply the exact-arithmetic enumeration and verifier, with a manifest recording structural patterns, admissible relation spaces, sum-free cases, shortcut cases, and isomorphism results. The structural reduction itself is sound. My bounded recomputation and pattern checklist do not repair the missing unrestricted computation.

2. **Example 6.2’s general hypotheses do not imply sum-freeness.**

   Exact sentence, line 163:

   > “The interval is sum-free with \(1,4,5,1\) elements in the ranks.”

   Take
   \[
   a=1,\quad c=2,\quad b=3,\qquad
   W=\{1,2,2,2,3\},\quad y=\{4,6\}.
   \]
   The stated relation \(a+b=2c\) holds. The realization \(\{abc,cc\}\) contains the admissible group \(ac\), but
   \[
   \sigma(ac)=1+2=3=b\in W.
   \]
   Hence the interval is **not sum-free**. The program confirms this; its element and rank counts are nevertheless still \(11\) and \(1,4,5,1\).

   **Repair:** use only the displayed numerical example, explicitly assume sum-freeness, or add
   \[
   a+c\ne b,\qquad b+c\ne a.
   \]
   For the stated two realizations, these exclude the possible group sums landing back in \(W\). The numerical choice \((a,c,b)=(3,4,5)\) satisfies them.

3. **Proposition 2.6 has a redundant assumption.**

   Exact sentence, line 56:

   > “Assume also that every entry of \(y\) is the sum of a class with at least two elements in some realization.”

   This assumption is not used and is unnecessary for the product proof.

   **Repair:** delete it. If retained for consistency with later reduced intervals, explicitly identify it as an optional restriction.

4. **The \(\varepsilon=0\) case should avoid undefined \(v\) and \(uv\).**

   Exact sentence, line 137:

   > “A group \(g\subseteq G\) with \(g\ne uv\) is called of type \(G\).”

   The same paragraph says there is only \(u\) when \(\varepsilon=0\), while steps 1–5 continue to use \(uv\).

   **Repair:** define type \(G\) as all groups contained in \(G\) when \(\varepsilon=0\), and explicitly state that all \(uv\) terms are omitted and \(m=0\). This is a notational repair, not a counterexample to Theorem 5.2.

5. **Make the integrality step in the relation-space construction explicit.**

   Exact passage, line 127:

   > “by Stiemke’s lemma \(V^\perp\) contains a positive vector \(q\)”

   The subsequent construction must produce values in \(\mathbb N^c\), not merely positive real vectors.

   **Repair:** specify rational \(q\), clear denominators, choose an integral basis of the rational space \(V^\perp\), and then choose an integer \(N\) large enough. This completes the argument without changing the claim.

## What was not checked

- I did not reproduce the unrestricted relation-space enumeration underlying Theorem 4.1(iv). This is the principal unresolved item.
- I treated the five permitted [P5] results as inputs after checking their statements; I did not reprove them or run Lean.
- I did not attempt Conjecture 7.1’s “only if” direction, choice independence, or a general analysis of the normalization procedure.
- I did not search the literature or assess novelty.
- The programs are independent of the author’s code. However, the proof review did **not** fully satisfy the literal “derive before reading the justification” protocol: the initial numbered manuscript read exposed the proofs before all arguments had been reconstructed.