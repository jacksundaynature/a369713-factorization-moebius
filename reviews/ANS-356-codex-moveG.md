**Referee report for REQ-356**

All line references below refer to the frozen `moveG.md`, unless another source is named.

**Main verdict: Theorem 2.3 is WRONG as stated.** Transporting the equivalence relation through \(e_X\) does not preserve the cancellation property used in Step 4 of the proof of Theorem 19.3. An explicit counterexample satisfies every condition in Definition 2.2.

Proposition 1.3 is correct, with a small proof supplement. Remark 1.4 and Example 4.1 are correct. The converse of Lemma 3.2 is false.

| Item | Verdict | Status |
|---|---|---|
| Proposition 1.3, T4a extension | **CORRECT**, with the proof supplement below | **PROVED** |
| Remark 1.4, obstruction for \(u^4v\) | **CORRECT** | **PROVED** |
| Definitions 2.1–2.2 | Well-defined finite data, but insufficient for the claimed conclusion | **PROVED** |
| Theorem 2.3 | **WRONG** | **PROVED counterexample** |
| Remark 3.1 | Compatibility observation correct; one sentence false and the necessity claim unsupported | See below |
| Lemma 3.2, forward direction | **CORRECT**, with a proof repair | **PROVED** |
| Lemma 3.2, converse | **WRONG** | **PROVED counterexample** |
| Example 4.1 | **CORRECT**, including under the repaired definition proposed below | **PROVED; independently COMPUTER-ASSISTED** |

**Proposition 1.3: T4a can be added.**

The assertion at lines 33–43 is correct.

For T4a, the two lower intervals have the following elements:
\[
\begin{aligned}
\downarrow\langle u^4\rangle
 &=\{\varnothing,\langle u^2\rangle,\langle u^3\rangle,
       \langle u^2,u^2\rangle,\langle u^4\rangle\},\\
\downarrow\langle u^2,u^3\rangle
 &=\{\varnothing,\langle u^2\rangle,\langle u^3\rangle,
       \langle u^2,u^2\rangle,\langle u^2,u^3\rangle\}.
\end{aligned}
\]
On both sides, the bottom is covered by \(\langle u^2\rangle\), which is covered by the two incomparable elements
\(\langle u^3\rangle,\langle u^2,u^2\rangle\); both are covered by the top. Thus replacing only the member \(u^4\) gives an order isomorphism.

Condition (A) separates this component from all other members of the realization: a group overlapping \(u^4\), or either member of its expansion, must contain \(u^2\), whereas every other member has \(u\)-multiplicity at most one. Consequently the local isomorphism extends by the identity on the other components.

The remaining extensions also work:

- The expansion \(\{u^2,u^3\}\) determines \(u^4\) uniquely and cannot equal an expansion of T2, T3a or T3b.
- Neither subgroup \(u^2\) nor \(u^3\) of an expansion member belongs to \(X\). The former is not expandable; the latter is excluded by (N2) below the class \(u^4\).
- Operators for different expanded classes commute, because their changed members require at least two copies of their respective apexes.
- Every proper subgroup of \(u^4\) outside \(X\) divides a member of \(\{u^2,u^3\}\).

There is one omitted case in the transfer of Proposition 6.6 at line 43. In the proof inherited from Lemma 4.4, a simple image \(H\) of a class \(u^3v\) now has two possible rank-three expandable shapes: T3b and T4a. Exclude T4a because
\[
|\downarrow\langle u^3v\rangle|=7,\qquad
|\downarrow\langle t^4\rangle|=5.
\]
Then \(H\) must have shape T3b, and the original argument applies. This repairs the omission completely.

**Remark 1.4: \(u^4v\) cannot be added in the same member-wise form.**

Line 45 is correct. The unique isomorphism
\[
\downarrow\langle u^4v\rangle
 \longrightarrow \downarrow\langle u^2,u^3v\rangle
\]
exchanges
\[
\langle u^2,u^2v\rangle
\quad\text{and}\quad
\langle u^3v\rangle.
\]
It therefore cannot be the replacement of the top member together with an identity on these families.

The attempted target-side expansion of \(u^3v\) also violates (A), since the other target member \(u^2\) contains the same apex twice.

An independent enumeration found 12 elements on each side and exactly one isomorphism, with precisely these images.

**Theorem 2.3: an explicit counterexample.**

The proof assertion at lines 75–77,
> “So Step 4 holds as well.”

is false. Step 4 of Theorem 19.3 uses more than maximality, (U2), and condition (c). It also uses cancellation and addition of common subfamilies. These properties need not hold for the transported equivalence.

Here is a counterexample using only T2 expansions.

Take the same presentation on both sides:
\[
W=\{27,30^2,33^2,37^2\},\qquad y=\{60,74,93\}.
\]
Write
\[
\begin{array}{lll}
p=27\cdot33,&q=30^2,&r=37^2,\\
s=30\cdot33,&t=33^2,&
A=30^2\cdot33,\quad B=27\cdot33^2.
\end{array}
\]
Its realizations are exactly
\[
R_1=\{p,A,r\},\qquad R_2=\{B,q,r\}.
\]
Indeed, 74 forces \(37^2\), and the remaining classes have sums 60 and 93, giving the two displayed possibilities. The presentation is reduced and sum-free.

Set
\[
X=X'=\{A,B\}.
\]
This is admissible*:

- Both groups have shape T2.
- Condition (A) holds in their respective realizations.
- Their expansions are
  \[
  \varepsilon(A)=\{q,s\},\qquad
  \varepsilon(B)=\{t,p\}.
  \]
  The first uses three copies of 30 and the second three copies of 33, so neither belongs to \(D\). Thus (B) holds.
- Each expanded group occurs only as its own class, so (N2) holds; (N3) is vacuous.

The rewritten realizations are
\[
\widetilde R_1=\{p,q,s,r\},\qquad
\widetilde R_2=\{p,q,t,r\}.
\]
Every member is a pair. Hence the rewritten family poset is the union of two Boolean lattices of rank four, intersecting in the Boolean lattice on \(\{p,q,r\}\). It has 24 families.

The only distinct equivalent families in the original system are
\[
\{p,A\}\approx\{B,q\},
\]
and the same pair with \(r\) added. Therefore the only distinct equivalent pairs in the rewritten system are
\[
k_1=\{p,q,s\}\approx k_2=\{p,q,t\},
\]
and \(k_1+r\approx k_2+r\). The latter pair consists of realizations.

Now choose the single unit
\[
U=U'=\{p,r\}.
\]
It satisfies both unit conditions:

- **(U1):** it occurs in both rewritten realizations, and no remaining member overlaps \(p\) or \(r\).
- **(U2):** the only non-realization equivalence between distinct families is \(k_1\approx k_2\), and both restrictions to \(U\) equal \(\{p\}\).

Let \(a:\downarrow U\to\downarrow U\) exchange its two atoms:
\[
a(\{p\})=\{r\},\qquad a(\{r\})=\{p\},
\]
and fix the bottom and top. Let \(\psi\) be the identity on the core groups \(q,s,t\).

All conditions of Definition 2.2 hold:

- **(a)** holds because \(\psi\) is the identity.
- **(b)** holds because \(\Phi\) fixes both rewritten realizations.
- **(c)** holds because every family whose unit restriction is \(\varnothing\) or \(U\) is fixed by \(\Phi\).

Nevertheless,
\[
\Phi(k_1)=\{r,q,s\},\qquad
\Phi(k_2)=\{r,q,t\}
\]
are not equivalent. After decoding, the corresponding images are
\[
\{r,A\},\qquad \{r,q,t\},
\]
and
\[
[\{r,A\}]=\{27,33,74,93\},\qquad
[\{r,q,t\}]=\{27,60,66,74\}.
\]
The original equivalent families both represented
\[
[\{p,A\}]=[\{B,q\}]=\{37,37,60,93\}.
\]
Thus \(\alpha=c_X\Phi e_X\) does not preserve equivalence and does not induce a map on the quotient interval.

The failed cancellation is visible directly:
\[
k_1\approx k_2,\qquad
k_1-\{p\}=\{q,s\}\not\approx\{q,t\}=k_2-\{p\}.
\]
The original proof of Theorem 19.3 would remove this common unit component. That step is invalid after rewriting.

**A complete repair of Theorem 2.3.**

Replace the transported endpoint condition (c) by
\[
\tag{\(c_{\mathrm{full}}\)}
k\approx l
\quad\Longleftrightarrow\quad
\Phi(k)\approx'\Phi(l)
\]
for **all non-realizations** \(k,l\in e_X(D)\).

With this replacement, Theorem 2.3 is correct:

1. The packing and unit arguments of Steps 1–3 of Theorem 19.3 establish that \(\Phi\) is an order isomorphism and matches realizations.
2. Condition \(c_{\mathrm{full}}\) handles all pairs of non-realizations.
3. All realizations form one equivalence class, and no non-realization is equivalent to a realization. This property is transported through \(e_X\).
4. Composing with \(e_X\) and \(c_{X'}\) gives a diagram isomorphism.
5. The induced interval isomorphism preserves marks by Theorem 9.49.

This repair still contains every move (N*) and every move (B′). For (N*), \(c_{\mathrm{full}}\) is its existing condition (c). For (B′), the original cancellation argument proves \(c_{\mathrm{full}}\) from its endpoint condition.

Retaining only the endpoint condition would require an additional hypothesis that validates the relevant removal and addition of common unit components. Transporting the equivalence alone does not supply that hypothesis.

**Section 3 and Lemma 3.2.**

The compatibility observation at line 85 is **CORRECT**: restrictions of a global map to two branches must agree on their intersection.

However, line 87 states:
> “For the rewritings T2–T4a the elements built from proper subgroups are unchanged. Only the class itself is replaced.”

This is **WRONG** for T3b. Rewriting \(u^3v\) also replaces its proper subgroup \(u^3\) by \(\{u^2,u^2\}\).

Replace that sentence by:

> For T2, T3a and T4a, only the expanded group is changed. For T3b, \(u^3v\) and \(u^3\) are changed. Conditions (N2) and (N3) ensure consistent rewriting wherever these groups occur.

The conclusion at line 91,
> “That is why these isomorphisms occur only inside units.”

is a **GAP** if intended as a necessity theorem. Agreement on branch intersections does not imply (U1): a local map may fix shared elements, and the text itself allows synchronized changes in other branches. The argument establishes a sufficient localization principle using units, not the necessity of units for every such isomorphism. The section should state that limited conclusion.

The concrete obstruction at line 93 is **CORRECT**:
\[
\{u^2,u^3\}\preceq\{u^4,u^2\}.
\]
The expansion therefore violates (B); replacing \(u^4\) would identify the distinct families \(\{u^4\}\) and \(\{u^2,u^3\}\).

For Lemma 3.2:

- **Forward direction: CORRECT.**
- **Converse: WRONG.**

The forward proof needs a repair at line 104, where it calls an arbitrary \(g\in X\) a class of some realization. A group \(u^3\in X\) may occur only inside a class \(u^3v\).

Instead, choose a class \(C\) containing \(g\). By (N2), \(C\in X\). If \(g\), or a member of its expansion, overlaps a class of \(U\), then \(C\) overlaps \(U\). Original (U1) forces \(C\) to belong to \(U\), contradicting \(U\cap X=\varnothing\). Thus no expansion affects the restriction to \(U\), proving
\[
e_X(f)|_U=f|_U.
\]
Original (U1) carries over, and transported equivalence then carries (U2) over.

For a counterexample to the converse, use the presentation and \(X\) constructed above and take
\[
V=\{q\}=\{30^2\}.
\]
The group \(q\) is an original realization class and is not in \(X\).

In the rewritten system, \(q\) occurs in both realizations and overlaps no other member. Both restrictions in the only nontrivial non-realization equivalence are \(\{q\}\), so \(V\) is a unit.

In the original system, the realization
\[
R_1=\{p,A,r\}
\]
does not contain \(q\), but \(A=30^2\cdot33\) overlaps \(q\). Hence original (U1) fails.

The false step at line 106 is the assertion that an expansion member overlapping \(U\) must lie in \(e_X(S)-U\). Here the expansion member is \(q\) itself, which lies in \(U\).

A correct replacement for the converse is:

> Suppose \(U\) is a unit of \(\Sigma_X\), its members are original realization classes outside \(X\), and no member of \(U\) overlaps any group of \(X\). Then \(U\) is an original unit.

To prove this, observe that no occurrence of a member of \(U\) can be generated by an expansion. Any original class overlapping \(U\) therefore persists in the rewritten realization. Rewritten (U1) then implies original (U1). Restrictions are unchanged, so transported (U2) implies original (U2).

This added non-overlap condition is also necessary for an original unit avoiding \(X\), by the forward argument.

**Example 4.1: independently verified.**

The example at lines 128–141 is correct. It also satisfies \(c_{\mathrm{full}}\), so it survives the repair of Theorem 2.3.

Use the stated sets
\[
\begin{aligned}
X&=\{27\cdot33^2,\ 30^2\cdot33,\ 37^4\},\\
X'&=\{6\cdot10^2,\ 8^2\cdot10\}.
\end{aligned}
\]
They are admissible*. The rewritten realizations are
\[
\begin{aligned}
&\{27\cdot33,\ 30^2,\ 30\cdot33,\ 37^2,\ 37^3\},\\
&\{27\cdot33,\ 30^2,\ 33^2,\ 37^2,\ 37^3\},
\end{aligned}
\]
and
\[
\begin{aligned}
&\{1^2,\ 1^3,\ 6\cdot10,\ 8^2,\ 8\cdot10\},\\
&\{1^2,\ 1^3,\ 6\cdot10,\ 8^2,\ 10^2\}.
\end{aligned}
\]

Here is explicit witnessing data. Take
\[
U=\{37^2,37^3\},\qquad U'=\{1^2,1^3\},
\]
and define the core bijection by
\[
\begin{array}{c|c}
g&\psi(g)\\ \hline
27\cdot33&6\cdot10\\
30^2&8^2\\
30\cdot33&10^2\\
33^2&8\cdot10
\end{array}
\]
The local isomorphism \(a:\downarrow U\to\downarrow U'\) is
\[
\begin{array}{c|c}
k&a(k)\\ \hline
\varnothing&\varnothing\\
\langle37^2\rangle&\langle1^2\rangle\\
\langle37^3\rangle&\langle1^2,1^2\rangle\\
\langle37^2,37^2\rangle&\langle1^3\rangle\\
\langle37^2,37^3\rangle&\langle1^2,1^3\rangle
\end{array}
\]

The map exchanges the two rewritten core branches and applies the displayed isomorphism on the independent five-element factor.

Each original diagram has 60 families and 55 equivalence classes. Its distinct equivalent pairs are exactly the two core realizations with the same one of the five local-factor families adjoined. The displayed map sends these pairs to their target counterparts. It therefore preserves equivalence in both directions.

Its canonical sets are exactly
\[
\begin{aligned}
X_0&=\{27\cdot33^2,\ 30^2\cdot33,\ 37^3,\ 37^4\},\\
X'_0&=\{1^3,\ 6\cdot10^2,\ 8^2\cdot10\}.
\end{aligned}
\]

It is **not (N*)**. In any witnessing source expansion set, a group mapped to a family with more than one member must belong to that set: an unexpanded singleton remains a singleton under \(\psi\), and decoding cannot increase its number of members. Thus \(37^3\) would have to be expanded. Its containment in the realization class \(37^4\) violates (N2).

It is **not (B′)**. The group \(27\cdot33^2\) is mapped to a non-singleton. Under (B′), it would therefore have to lie inside a unit. The only realization class containing it is itself, so that class would belong to the unit. But it overlaps \(27\cdot33\) in the other realization, which does not contain \(27\cdot33^2\). This violates (U1).

Consequently the example is an isomorphism of form (R), including the repaired form, and is neither (N*) nor (B′).

The sentence “It cannot be decoded” at line 139 should be clarified: the displayed (R) map **does** decode through \(c_{X'}\). What cannot be done is absorb the twin exchange into a single move (N*).

**Optional: an exact finite decision criterion.**

The following gives an exhaustive criterion for a **given diagram isomorphism** \(\alpha:D\to D'\). It applies both to Definition 2.2 as written and to its repaired version.

Enumerate admissible* sets \(X,X'\), and put
\[
\beta=e_{X'}\alpha c_X.
\]
For each system of source units \(U_1,\ldots,U_s\), set
\[
V_j=\beta(U_j).
\]
Check the following:

1. The \(V_j\) form a system of target units.
2. Every source core singleton has singleton image under \(\beta\), defining a bijection
   \[
   \psi:M_X^K\longrightarrow M_{X'}'^K.
   \]
3. For every \(k\in e_X(D)\),
   \[
   \beta(k)=\psi(k^K)+\sum_j\beta(k|_{U_j}).
   \]

These conditions are necessary and sufficient.

Necessity follows directly from the formula defining a witness. In particular, the local maps are forced:
\[
a_j=\beta|_{\downarrow U_j},
\]
and the core map is forced by singleton images.

For sufficiency, these restrictions are order isomorphisms onto \(\downarrow V_j\). The formula and the unit decompositions identify the core map with member-wise \(\psi\), in both directions. Order preservation on core families gives condition (a); matching maximal elements gives (b). Since \(\alpha\) is already a diagram isomorphism, \(\beta\) preserves transported equivalence, giving \(c_{\mathrm{full}}\), and hence also the weaker endpoint condition.

All enumerations and checks are finite. This removes the search over arbitrary local maps and core bijections once \(X,X'\) and the source units are chosen. It does **not** justify choosing only the largest admissible* subset of the canonical set; that shortcut remains unproved.

**Independent computation and scope.**

The independent program uses multiset partitions, packing, and the definition of \([f]\); it does not import the author's programs.

Reproduction command:
```text
python3 check.py
```

The final run exited successfully with `ALL ASSERTIONS PASSED`. It verified:

- Example 4.1: all \(60^2=3{,}600\) ordered comparisons for order and all 3,600 comparisons for equivalence.
- The counterexample: all \(24^2=576\) order comparisons, unit conditions, realization matching, and condition (c) on its 10 eligible non-realizations.
- Both counterexamples to the claimed conclusions.
- The local T4a intervals: five elements each, exactly two isomorphisms.
- The local \(u^4v\) intervals: twelve elements each, exactly one isomorphism.

Artifacts: `check.py` (local path removed) and `verification.log` (local path removed).

No network access was used. The aggregate random-search counts in Section 4 were not rerun or certified.