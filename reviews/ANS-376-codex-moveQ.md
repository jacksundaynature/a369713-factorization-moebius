# Referee report on `moveQ.md`

**Verdict:** Theorems Q.1, Q.2 and Q.4 are **CORRECT**. Example Q.3 is **CORRECT**, including the claimed uniqueness of the diagram isomorphism, independently recomputed.

Two wording qualifications should be incorporated:

1. Corollary P.3 needs **“nonempty submultiset.”**
2. For moves (R), the canonical system of units is canonical **after fixing \(X,X'\)**.

Line references below refer to the version of the working note `moveQ.md` that was submitted for this review (not included; its results are now in Section 35 of [`moves.md`](../papers/general-intervals/moves.md): Q.1 is Theorem 35.4, Q.2 is Theorem 35.5, Q.3 is Example 35.14, Q.4 is Theorem 35.15); references to `moveP.md` are identified separately.

## 1. Theorem Q.1 — CORRECT

### Pair graph and restrictions: lines 9–26

**CORRECT.** Here is a detailed justification of the restriction step.

Fix a realization \(R\), a component \(\kappa\), and
\[
V=V_\kappa(R),\qquad Z=R-V.
\]
No class of \(V\) overlaps a class of \(Z\). Consequently, every group contained in a class of \(R\) belongs to exactly one of these two sides. P5, Theorem 2.2 therefore gives
\[
\downarrow R\cong\downarrow V\times\downarrow Z,
\]
with coordinates obtained by selecting family members belonging to the respective sides.

Within \(\downarrow R\), the subposet \(\downarrow V\) is characterized by its atoms:
\[
f\in\downarrow V
\quad\Longleftrightarrow\quad
\text{every atom below \(f\) is a pair contained in a class of \(V\)}.
\]
For the reverse implication, pack \(f\) into \(R\). Every member of \(f\) contains a pair. If its receiving class belonged to \(Z\), that pair would be an atom outside the specified set.

The pair graph identifies exactly the corresponding atom set on the other side. Thus
\[
\alpha(\downarrow V)=\downarrow V',
\qquad V'=V'_\kappa(\alpha(R)).
\]
The coordinate \(f|_V\) is the greatest element of \(\downarrow V\) below \(f\). Order isomorphisms preserve this characterization, proving
\[
\alpha(V)=V',
\qquad
\alpha(f|_V)=\alpha(f)|_{V'}.
\]

This argument accommodates repeated classes and components containing several overlap components of \(R\). Neither atomisticity nor a classification of shapes is required.

Occurrence transfers to \(B\), because whenever \(V_\kappa(R)\neq\varnothing\), its image is the fixed family \(\alpha(V_\kappa)\).

### Sufficiency: line 28

**CORRECT.**

Occurrence and the overlap observation imply (U1): if any class of \(R\) overlaps \(V_\kappa\), then it belongs to \(\kappa\); hence \(V_\kappa\subseteq R\), and every class of \(R\) overlapping it is already included with its full multiplicity.

Together with the assumed (U2), this makes \(V_\kappa\) a unit. The global restriction identity
\[
\alpha(f)|_{V'_\kappa}=\alpha(f|_{V_\kappa})
\]
then transfers (U2) to \(V'_\kappa\). This identity also covers realizations avoiding the component: both restrictions are empty.

The kernel argument is valid. If a kernel group had a pair in a bad component, a realization class containing that group would lie in that component, contradicting its being a kernel group. Hence the simple-image correspondence gives a bijection
\[
\psi:M^K\longrightarrow M'^K.
\]

On each residual branch \(\downarrow R^K\), both \(\alpha\) and its inverse send simple families to simple families. Lemma 26.1 therefore makes \(\alpha\) act member by member there. The product coordinates give
\[
\alpha(f)=\psi(f^K)+\sum_{\kappa\ {\rm bad}}\alpha(f|_{V_\kappa}),
\]
exactly the required formula.

Condition (a) follows by applying this memberwise action to \(\downarrow\langle T\rangle\); (b) follows from the realization correspondence; (c) follows from preservation and reflection of equivalence.

### Necessity and minimality: line 30

**CORRECT.**

Suppose a class \(E\) belongs to a unit \(U_j\), and \(E\) is adjacent to \(F\) through a pair \(p\). The atom \(\langle p\rangle\) is mapped inside \(U'_j\), so \(\pi(p)\) is contained in a class of \(U'_j\). That class overlaps \(F\). Applying (U1) in a realization containing \(F\) forces \(F\) itself to belong to \(U'_j\). The inverse argument propagates membership back to \(A\).

Thus an entire pair-graph component belongs to one matched pair of units.

A bad group cannot be a kernel group, since kernel groups have simple images. Applying (U1) to a realization class containing it places that class in a unit. Therefore every bad component is contained in one matched pair of units.

If the component occurs in \(R\), that unit lies in \(R\). Moreover, (U1) excludes additional copies of any of its classes outside the unit. Hence \(V_\kappa(R)\) is exactly the fixed submultiset of that unit belonging to \(\kappa\). This proves occurrence with multiplicities.

Finally, this submultiset satisfies (U1), so the repaired Corollary P.3 gives (U2). The same reasoning proves the asserted containment in every system of units.

### Corollary P.3: `moveP.md`, line 55

The sentence

> “A submultiset of a unit that satisfies (U1) is a unit.”

is **WRONG literally for the empty submultiset**, since units are required to be nonempty. The repair is:

> **A nonempty submultiset of a unit that satisfies (U1) is a unit.**

Every application in Q.1 is nonempty.

For completeness, the repaired statement has a short independent proof. Let \(V\subseteq U\), with \(U\) a unit and \(V\) satisfying (U1). Then
\[
(f|_U)|_V=f|_V,
\qquad U|_V=V.
\]
The latter equality follows because (U1) excludes every class of \(U-V\) from overlapping \(V\). Applying restriction to \(V\) to the alternatives in (U2) for \(U\) gives precisely (U2) for \(V\).

This proof uses no additivity property of equivalence.

## 2. Theorem Q.2 — CORRECT

### Transfer to rewritten systems: lines 32–34

**CORRECT.** The transfer does not require fact (E) or cancellation of common subfamilies.

The necessary properties are:

- \(e_X(D)\) is the union of the full packing ideals \(\downarrow e_X(R)\);
- \(e_X\) is an order isomorphism onto this union;
- rewritten realizations form one equivalence class, disjoint from all other families;
- \(\Theta\) preserves and reflects the transported equivalence.

Lemma 25.5 and Proposition 29.1 supply the first two properties, including T4a. The definition of transported equivalence supplies the remaining properties.

The proof of Q.1 then applies:

- the restriction and product arguments concern packing;
- Lemma 26.1 concerns isomorphisms of packing ideals;
- the repaired P.3 uses only nested restrictions and (U2);
- transfer of (U2) uses preservation and reflection of equivalence.

For necessity, Definition 29.2 supplies the required formula for \(\Theta\). For sufficiency, Q.1 constructs the unit maps and kernel bijection, while
\[
k\approx l\iff\Theta(k)\approx'\Theta(l)
\]
supplies \((\mathrm c_{\mathrm{full}})\) directly.

In particular, this proof does not repeat the invalid cancellation argument discussed in Remark 29.4.

### Canonical units and the correction to `moveP.md`: line 36

**CORRECT with a scope clarification.** Replace consequence (1) by:

> For a fixed diagram isomorphism \(\alpha\) and fixed admissible sets \(X,X'\), the rewritten map has a canonical minimal system of units whenever a system exists.

This corrects the blanket assertion in `moveP.md`, line 79, that units admit no canonical choice.

Fixing \(X,X'\) matters. For example, take
\[
A=(\{1^2,3\},\{5\}),\qquad
B=(\{1^3,3\},\{2,4\}),
\]
and the expansion isomorphism
\[
113\longmapsto\{11,13\},
\]
fixing \(11\) and \(13\). With \(X=\{113\}\), \(X'=\varnothing\), it has a presentation without units. With both expansion sets empty, it is a (B′) using the whole realizations as units. These unit systems belong to different rewritten systems.

Consequences (2) and (3) are **CORRECT** with the stated scope.

## 3. Example Q.3 — CORRECT

### Independent computation

I wrote and ran [`check_q3.py`](../scripts/general-intervals/v30/referee/ans376/check_q3.py) from the definitions, without importing the author’s programs. It enumerates realizations from \(W,y\), generates families by packing, computes equivalence from
\[
[f]=(W-C(f))\uplus\{\sigma(g):g\in f\},
\]
and enumerates diagram isomorphisms using simultaneous refinement followed by exhaustive compatible matching.

The results are:

| Quantity | \(A\) | \(B\) |
|---|---:|---:|
| Realizations | 2 | 2 |
| Groups | 10 | 8 |
| Families | 127 | 127 |
| Equivalence classes | 113 | 113 |
| Nonempty submultisets of realizations satisfying (U1) | 0 | 0 |

The realizations are exactly those in line 43:
\[
\begin{aligned}
R_1&=\{uuuv,uvw,vv,vv\},\\
R_2&=\{uuuv,uw,vv,vvv\},
\end{aligned}
\]
and
\[
\begin{aligned}
R'_1&=\{uu,uuv,uvw,vv,vv\},\\
R'_2&=\{uu,uuv,uw,vv,vvv\}.
\end{aligned}
\]

The program verifies:

- reducedness and sum-freeness;
- admissibility of \(X=\{uuu,uuuv\}\);
- the identity bijection \(M\setminus X=M'\);
- correspondence of realizations under expansion;
- preservation and reflection of the full order and equivalence relations on all \(127^2\) ordered pairs of families.

Thus the asserted move (N\*) is independently verified.

**Numerical, exact finite result:** there is exactly **one** diagram isomorphism. Simultaneous refinement already produces 127 singleton cells on each side; the exhaustive matching confirms that the sole isomorphism is the expansion map.

### Failure of (B′): line 44

**CORRECT.** The written obstruction is sufficient for the given map.

There is also a short proof that \(A\) has no units, using its listed realizations:

- The classes \(uuuv,uvw,uw\) form an overlap chain
  \[
  uuuv\;-\;uvw\;-\;uw.
  \]
  A unit containing any one of these would be forced by (U1) to contain classes absent from one of the realizations.
- A unit containing \(vvv\) is impossible because \(vv\) in \(R_1\) overlaps it, while \(vvv\notin R_1\).
- A unit containing \(vv\) would have to contain all its copies in every realization. Their multiplicities are two in \(R_1\) and one in \(R_2\), which is impossible.

This exhausts all classes.

Together with the independently verified uniqueness, the conclusion that **no single (B′) joins these presentations** is correct.

## 4. Theorem Q.4 — CORRECT

### Component structure and T2/T3a: lines 50–52

**CORRECT.**

Since T3b is excluded, (N2) makes every member of \(X\) a realization class. Proposition 33.15(2) gives isolation condition \((*)\).

Every pair in a T2, T3a or T4a group occurs in an expansion member. Consequently, if a target realization class contains the image of such a pair, its source overlaps the expanded class and must be that class. This identifies the stated pair-graph component.

Exactly the groups in \(X\) have nonsimple images; inverse images of target simple families are simple. Occurrence follows from \((*)\) and (A), including multiplicity one.

For T2 and T3a the target component is a pair block or a union of two pair blocks. Lemma 33.17 and the restriction identity therefore give (U2).

### T4a local structure: lines 54–56

**CORRECT.**

The simple family \(\langle uuu\rangle\) has a three-element chain as its lower ideal. Its simple image must therefore be \(\langle ttt\rangle\); its unique pair is \(tt=\psi(uu)\).

Thus the five-element correspondence in line 55 is valid, with
\[
V=\{uuuu\},\qquad V'=\{tt,ttt\}.
\]
Both families satisfy (U1), with the stated multiplicities.

### Exchange and counting: lines 58–60

**CORRECT.**

Fact (E) provides equal contents and a sum-preserving bijection of family members. Keeping the remaining single elements in their original classes and replacing each family member by its partner produces the required exchanged realization.

For counting,
\[
|\alpha(k)|=|k|+x(k).
\]
Equivalent families have equal numbers of members on both sides, so
\[
k\approx l\implies x(k)=x(l).
\]
This includes realizations, which is needed when the merged families in (v) or (vi) happen to be realizations.

For clarity, in (vi) explicitly choose \(R^*\) to be the exchanged realization obtained from a packing of \(f\) into \(R\). The references to “partners” already indicate this intended choice.

### Cases (i)–(iv): lines 62–68

**CORRECT.**

In (i), packing the distinguished member into \(ttt\) leaves the unique class \(tt\) untouched. Exchange preserves it and hence forces the whole \(V'\) to occur. Since the other family has no member belonging to \(V'\), its class \(ttt\) would have to consist entirely of retained single elements. That would require an untouched \(ttt\) in the original realization, contradicting the chosen packing.

Cancellation in (ii) is legitimate in the original sum-free systems \(A\) and \(B\). It is not cancellation in a rewritten equivalence relation.

In (iii), the target \(uu\) occupies the unique class \(g\), leaving two single \(u\)'s. The corresponding original class would have to be \(g\), but the occurrence of \(uuu\) there leaves only one single \(u\).

In (iv), exchange retains the class \(tt\) as single elements. The remaining class \(ttt\) can accommodate only one of the two target \(tt\) members.

### Case (v): line 70

**CORRECT.** The counting step yields
\[
x(f_0)=x(m_1)+x(m_2)+x(h_0)
\]
and
\[
1+x(f_0)=[G\in X]+x(h_0).
\]
Subtracting gives
\[
[G\in X]=1+x(m_1)+x(m_2).
\]
Hence \(G\in X\).

Each \(m_i\) is a group, so \(|G|\ge4\). Among the allowed shapes, only T4a has at least four elements. Therefore
\[
G=zzzz,\qquad m_1=m_2=zz.
\]
The partner sums give \(2z=2u\), hence \(z=u\). Thus \(h\) contains \(uu\), contradicting \(h|_V=\varnothing\).

The merged families \(F,H\) are equivalent: their contents agree, and on both sides two sums \(2u,2u\) are replaced by \(4u\).

### Case (vi): line 72

**CORRECT.** Use the exchanged packing as specified above.

Both target \(uu\) members must lie in the unique class \(g\) of \(R^*\), and together they fill it. Their partners therefore fill a class
\[
N=n_1+n_2
\]
of \(R\).

The two counting equalities give
\[
[N\in X]-x(n_1)-x(n_2)=1,
\]
so \(N\in X\). As in (v), its size forces
\[
N=zzzz,\qquad n_1=n_2=zz,
\]
and their sums force \(z=u\). Thus \(N=g\).

This is a **second occurrence** of \(g\) in \(R\): the occurrence containing the member \(a=g\) of \(f\) is already completely filled, so it cannot also contain \(n_1,n_2\). This contradicts (A).

### Exhaustiveness: line 74

**CORRECT.** The possible restrictions are
\[
\varnothing,\quad uu,\quad uuu,\quad\{uu,uu\},\quad g.
\]
There are ten unordered unequal pairs. The pair \(\{\varnothing,g\}\) is allowed by (U2); the remaining nine are exactly those excluded in (ii)–(vi).

Therefore (U2) holds, and Q.1 proves Q.4 with the stated units.

## 5. Verification scope

The principal proof steps were checked directly against the definitions and cited dependencies. Example Q.3 was independently recomputed in full by `check_q3.py`, which exited successfully.

The larger random and census totals in lines 80–81 were **not independently rerun**; they remain author-reported computations. No network access, external writes, or Lean runs were performed.

**Required textual repairs:** add “nonempty” to P.3; qualify canonicality for (R) by fixed \(X,X'\); explicitly identify the exchanged realization in Q.4(vi). None changes the four principal verdicts.