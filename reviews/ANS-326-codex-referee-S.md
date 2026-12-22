# REQ-326 — Referee report on the proposed proof of (S)

## Verdict

**GAP in the frozen proof, repairable.** I found no counterexample to Theorem 1 or Corollary 2. After the corrections and additional finite checks below, their conclusions follow from the cited earlier results.

The principal findings are:

1. **Lemma S is WRONG as stated:** it needs \(g\ne h\). Its intended application to E1 edges satisfies this condition.
2. **The inverse-normalization case \(R=\{(p^3)^i,u^3\}\) has incorrect content bookkeeping:** the relevant deficit is \(3\), not \(4\). This case remains excludable.
3. **The stated version of (C4) is insufficient when its family equals \(R\):** an assertion about isomorphisms of the proper part is needed. I independently verified that stronger assertion for all three families.
4. **The (C2) list needs the external-colour case \(\{abc,abd\}\)**, or an explicit convention encompassing it. I independently verified this additional case.
5. Several compressed arguments in Theorem B require the explanations supplied below. In particular, **(H′) is sufficient**; no hidden use of Lemma A’s memberwise additivity is necessary.

All line references below are to the frozen `S_proof_v1.md`, denoted **S**. “CORRECT” for an argument using an earlier theorem means correct conditional on that cited theorem; it does not mean that I reverified its entire antecedent proof or formalization.

## 1. Verdicts by statement

| Statement or step | Verdict | Finding |
|---|---|---|
| F1, S:35 | **CORRECT** | Reducedness supplies a merged realization of every top entry; sum-freeness then prevents that entry from being a value of \(W\). |
| F2, S:36 | **CORRECT** | A rank-\((r-1)\) family is a lower cover of a realization. Content increase \(2\) occurs only by adding a pair. |
| Lemma A, S:40–52 | **CORRECT** | The induction works with repeated members and with either part of rank two. Lower-cover collections must consistently be sets. |
| Theorem B, S:60–143 | **GAP, repaired** | The row exclusions survive, but require corrected normalization bookkeeping and several explicit case arguments. |
| Lemma T, S:147–149 and S:211 | **CORRECT** | The rank-three upper-cover argument excludes two bad pairs among three distinct atoms. |
| Lemma S, S:151–159 and S:221 | **WRONG as stated** | Add \(g\ne h\). A rank-five counterexample to the unrestricted statement is given below. |
| Theorem B′, S:172–176 | **GAP, repaired** | Explain why a boundary extension \(z\) is non-simple, and use the repaired proof of B. No additivity assumption is otherwise needed. |
| Lemma A′, S:194–201 | **CORRECT** | Minimality supplies additivity below the chosen element. The rank-two-part case is explicitly accounted for. |
| Lemma M, S:207–209 | **CORRECT** | The listed upper covers have the stated numbers of lower covers, including coinciding pair types. |
| Lemma D, S:213–215 | **CORRECT** | Both assertions follow from the upper-cover list and Lemma M. |
| Lemma V, S:217–219 | **GAP, repaired** | The proof assumes three distinct atoms. Handle \(h=g'\) first by Lemma M. |
| (C1), S:227 | **CORRECT, independently recomputed** | All 105 displayed source families and all relevant \(g\ne h\) were covered. |
| (C2), S:228–231 | **GAP in explicit coverage, repaired** | Include \(\{abc,abd\}\) for two distinct external colours. All displayed cases and this addition passed. |
| (C3), S:232 | **CORRECT, independently recomputed** | Proper-part isomorphisms were used, including the cases where the tested family can equal \(R\). |
| (C4), S:233 | **CORRECT for full ideals; insufficient as used** | The proper-part strengthening also passed and repairs Section 5.5. |
| Lemma L, S:237 | **CORRECT** | Its primary proof uses a rank-four family strictly below \(R\), so (C1) applies legitimately. |
| Lemma P2, S:239–243 | **GAP, repaired** | Expand the external-colour case and replace the blanket rank-four completion assertion by the case-specific argument below. |
| Lemma P3, S:245–247 | **CORRECT** | The three prohibited configurations are exactly covered by (C2). |
| Lemma W, S:251–253 | **CORRECT after repairing V** | Normality supplies an adjacent member; M and V force it to be the specified partner. |
| Neighbour count, S:255–262 | **GAP of exposition, repaired** | Equal atom types and repeated pair members need explicit treatment. No additional obstruction remains. |
| Two-member case, S:266–271 | **GAP, repaired** | Use the proper-part strengthening of (C4) when \(r=5\) and \(y=R\). |
| Theorem C, S:186 | **GAP in the presented proof, repaired** | Follows from the corrected E1 version of S, the expanded finite checks, and the completed neighbour count. |
| Theorem 1, S:277–279 | **GAP through dependencies, repaired** | Its own transport through \(\theta\), including the proper part, is correct. |
| Corollary 2, S:281–283 | **GAP through dependencies, repaired** | The induction is valid. Explain preservation of the local marked diagrams under Proposition 9.40; rank zero is immediate. |

## 2. Lemmas A and A′

### 2.1 Lemma A

The identity in S:47 is correct with multiplicities retained in families and duplicate resulting lower covers identified:
\[
\partial(a\uplus b)=
\{a'\uplus b:a'\in\partial a\}
\cup
\{a\uplus b':b'\in\partial b\}.
\]

Every element on the right has smaller rank. If one part becomes empty, the required additivity identity is automatic. Otherwise the induction hypothesis applies.

Thus
\[
\partial\gamma(a\uplus b)
=
\partial(\gamma a\uplus\gamma b).
\]
The second family has at least two members. If the first is also non-simple, paper 5, Lemma 3.2 identifies them. Otherwise paper 5, Lemma 3.3(iv) forces rank two or three, precisely the ranks excluded by (A).

This argument does not require \(a\) and \(b\) to have disjoint atom sets, distinct members, or simple images individually.

For the top, the same calculation gives
\[
\partial z=\gamma(\partial R),
\qquad z=\gamma A_0\uplus\gamma B_0.
\]
Every proper element below \(z\) lies below a lower cover of \(z\), and every element of the source proper part lies below a coatom of \(R\). Hence
\[
\downarrow z=J\cup\{z\}.
\]
The extension is therefore an order isomorphism.

### 2.2 Lemma A′ and a part of rank two

Choose a crossing bad element of minimal rank among those violating (A). Below it, crossing elements of smaller rank are not bad. The induction used in Lemma A therefore establishes additivity on all its lower covers, giving the twin-pair comparison in S:199.

In rank three, suppose
\[
\gamma a=\langle u^3\rangle,\qquad
\gamma b=\langle u^2\rangle.
\]
A rank-two family with a chain as its principal ideal is either:

- a simple monochromatic triple \(\langle aaa\rangle\); or
- two equal pairs \(\{g,g\}\).

In the first case, injectivity on atoms gives \(b=aa\), producing E3. In the second, \(b=g\), so the crossing element is \(\{g,g,g\}\). Its boundary is a singleton, whereas the boundary of \(\langle u^4\rangle\) has two elements. This is impossible.

Thus the argument does cover the possibility that the rank-two part is non-simple. Repeated occurrences create no additional case.

## 3. Theorem B and the weaker hypothesis (H′)

### 3.1 Why (H′) supplies the needed formal isomorphism

Suppose
\[
\partial z=\gamma_R(\partial R).
\]
The image of the source proper part is exactly
\[
\bigcup_{f\in\partial R}\downarrow\gamma_R(f)
=
\bigcup_{t\in\partial z}\downarrow t
=
\downarrow z\setminus\{z\}.
\]
Consequently \(\gamma_R\cup\{R\mapsto z\}\) is an isomorphism
\[
\downarrow R\longrightarrow\downarrow z.
\]

There is one additional point absent from S:172: **\(z\) is non-simple** when \(R\) has at least two members and \(r\ge5\).

Indeed, normalization never decreases the number of members. If \(z\) were simple, its degree would be \(r+1\ge6\), so neither normalization rule applies to it. A gluing
\[
N(R)\longrightarrow N(z)=z
\]
would then map a multiset with at least two members onto a singleton, contradicting paper 5, Theorem 1.1 and the definition of a gluing.

This proves that Lemma N applies under (H′). Everything below uses this extended formal isomorphism, its boundary equality, and the source realization’s actual content. It does not use the stronger additivity conclusion of Lemma A.

### 3.2 The one-member top

S:68 is correct. A simple top of rank \(r\ge5\) has a defining group of size \(r+1\ge6\). Paper 6, Theorem 4.1 excludes an isomorphic non-simple top. Both diagrams therefore have a unique top realization, and the whole rank-\((r-1)\) layer is its boundary.

This observation applies directly in B′ and Theorem 1, independently of a partition hypothesis.

### 3.3 Rows N1, N2, N3 and N6

The conclusion of S:76 is right, but the implication “one atom, therefore one value” needs its missing qualification.

A family having one atom can also consist entirely of repetitions of a mixed pair. That case has a chain as its principal ideal. In the present rows, however, \(\downarrow z\) is not a chain: it contains the incomparable rank-two elements
\[
\langle c^3\rangle,\qquad \langle c^2,c^2\rangle.
\]
Therefore \(R\) cannot consist only of repeated pairs. It has a member of size at least three.

A member of size at least three with only one pair type is monochromatic. Its atom is \(a^2\), and every other member, having no other atom available, is also a power of \(a\). Thus \(W\) has one value.

If \(W'\) contains another value, reducedness puts that value in a nontrivial realization class, producing an atom different from \(c^2\). Otherwise both pairs are one-valued and have unique realizations. The argument using (U) and Lemma 3.2 then excludes the row.

The imported table should explicitly retain the restrictions from ANS-323, notably \(i\ge1\) in N6.

### 3.4 Row N4

The normalization argument in S:81 is correct: an inverse normalization producing a \((2,1)\)-member also leaves a pair, whereas \(N(R)\) here consists solely of repeated \((2,1)\)-members. Hence
\[
R=(a^2b)^k.
\]

The uniqueness argument in S:82 needs the following counting step.

Any class in another realization has the form \(a^u b^v\) and satisfies
\[
ua+vb=2a+b.
\]
If \(u>2\), positivity forces \(v=0\); then
\[
b=(u-2)a,
\]
which either identifies \(a=b\) or violates sum-freeness through a subgroup of that class. If \(u=1\), the equation similarly gives
\[
a=(v-1)b,
\]
again impossible.

Thus \(u\in\{0,2\}\). There are \(k\) classes and \(2k\) occurrences of \(a\), so every class has \(u=2\), and then \(v=1\).

This global count is necessary: the equation alone does not exclude \(u=0\).

The target realization and extra coatom in S:83 are correct. The extra coatom has \(k+1\) members, whereas every lower cover of \(z=(e^2w)^k\) has \(k\).

### 3.5 Row N5

The chain argument is correct, with this explicit justification.

A member of size at least four already supplies incomparable elements. A non-monochromatic triple supplies different atoms. A monochromatic triple together with any other member either supplies a second atom or supplies the incomparable elements \(\langle u^3\rangle\) and \(\langle u^2,u^2\rangle\). Since \(r\ge5\), the remaining chain possibility is
\[
R=g_0^r
\]
for a pair \(g_0\).

Its realization is unique. For \(g_0=ab\), a different class of sum \(a+b\) must be a pure power, say \(a^t\). Then
\[
b=(t-1)a,
\]
which contradicts distinctness or sum-freeness. The monochromatic case is immediate.

The singleton-boundary argument in S:88 then excludes N5.

### 3.6 Rows N7–N9: normalization and the choice of \(F'\)

The displayed list of source shapes is exhaustive once the isomorphism is first conjugated by the canonical normalization isomorphisms.

For two pair types, the only relevant inverse operation in these ranks replaces exactly two copies of a square pair by a monochromatic triple. An inverse isolated-\(u^2v\) operation cannot occur: the additional copies needed to reach rank at least five would make the proposed member non-isolated.

For N9 with \(i\ge2\), the possibilities are:

- \(R=(p^3)^i q^\ell\), with \(q\ne p^2\);
- when \(\ell=2\), the additional possibility
  \[
  R=\{(p^3)^i,u^3\},\qquad u\ne p.
  \]

For \(i=1\), normalization gives a two-copy pair factor and the other pair factor, yielding the two shapes in S:101.

There are two necessary clarifications.

**Choice of deleted pair.** In a source shape
\[
R=\{u^3\}\uplus g_2^s,\qquad s\ge3,
\]
choose the deletion in the longer pair factor. This yields the inverse images displayed in S:108. An arbitrary choice among pair types of multiplicity at least two need not yield that row.

**N9 splitting.** In S:96, the second relevant split of \(c^3x\) is
\[
c^3x\longmapsto\{c^2,cx\};
\]
the remaining part is a pair, not a single value.

The claim \(F'\notin J\) is correct: its distinguished member has degree greater than every member of \(z\).

### 3.7 A genuinely incorrect deficit entry

S:113 says:

> “In the third row, \(\{(p^3)^i,u^3\}\) is the same with \(q=u^2\).”

This is false for content bookkeeping. For this source shape the correct row is
\[
\begin{array}{c|c|c|c}
R&a&b&\delta(a)\\ \hline
\{(p^3)^i,u^3\}&
(p^3)^i&
\{p^2,u^2\}\uplus(p^3)^{i-1}&
3.
\end{array}
\]
Normalization preserves rank, but changes content.

For example,
\[
R=\{a^3,a^3,b^3\},\qquad a=\{a^3,a^3\}
\]
has \(\delta(a)=3\).

This case still gives a contradiction. Adding one value to \(a\) cannot create the atom \(u^2\), since \(a\) contains no \(u\). The only relevant common upper cover is
\[
F=(p^3)^i\uplus\{u^2\}\le R.
\]

The same distinction must be made in S:127: \(W=p^{3i}+C(q)^\ell\) describes the first source shape, whereas the inverse-normalized source has
\[
W=p^{3i}+u^3.
\]

### 3.8 Completeness of the \(F\)-list

For the rows with \(\delta(a)=4\), F2 forces a content increase of two, so \(F\) is obtained by adding a pair. Comparing the other prescribed lower cover forces the missing pair type, giving \(F\le R\).

For the rows with \(\delta(a)=3\), there are two possibilities:

- add a pair, again giving \(F\le R\);
- add one value to a member.

In the latter case, comparison with \(b\) forces \(q=pv\). The possible exceptional families are precisely
\[
\{p^2\}\uplus(p^3)^{i-2}\uplus\{p^3v\},
\]
and, for the swapped rank-five case,
\[
\{p^2v,p^3\}.
\]

Each has deficit two, so its only possible realization completion adds \(p^2\). The first completion has only \(i-2\) copies of the sum \(3p\), rather than at least \(i\). The second would require
\[
\{2p,3p,2p+v\}
=
\{3p,3p,p+v\},
\]
which is impossible.

For \(i=2\), the small-component automorphism exchanges
\[
\langle p^3\rangle
\quad\text{and}\quad
\langle p^2,p^2\rangle,
\]
while fixing the top and the unique coatom \(\{p^3,p^2\}\). This gives exactly the two alternatives for \(b\) in S:111. It creates no further candidates.

### 3.9 Row N10

The initial fibre argument in S:120–124 is correct. In particular, it does not assume a bijection of groups:
\[
C(f_1)=C(f_2),\qquad S(f_1)=S(f_2)
\]
comes from the commuting lift and Lemma 2.5.

Here are the necessary details for the compressed exclusions.

#### \(A=p^3\)

The candidates for \(f_1\) are
\[
\langle p^3v\rangle
\quad\text{or}\quad
\{p^3,h\}.
\]
The simple candidate has content size four and rank three. Equal content and rank force \(f_2\) to be the same simple family.

For \(f_1=\{p^3,h\}\), the other family has one pair and one triple.

If
\[
f_2=\{p^2,T\},
\]
content gives \(T=p+h\), and equality of sums gives \(\sigma h=2p\). The pair \(h\) contains no \(p\), so write \(h=vw\). Also \(v\ne w\): otherwise \(2v=2p\), hence \(v=p\).

The pair \(q\subseteq pvw\), distinct from \(h\) and \(p^2\), must be \(pv\) or \(pw\). In the ordinary source shape, the other colour is then absent from \(W\), a contradiction. In the inverse shape \(q=u^2\), a square divisor of \(pvw\) distinct from \(p^2\) would be \(h\), also impossible.

If
\[
f_2=\{q,p^2+u'\},
\]
content gives
\[
q+u'=p+h.
\]
Equality of sums has two matchings:

- \(\sigma q=3p\): if \(q=pv\), then \(v=2p\), contradicting sum-freeness through \(p^2\); if \(q\) contains no \(p\), the content equation forces \(u'=p\) and \(q=h\).
- \(\sigma q=\sigma h\): then \(u'=p\), again forcing \(q=h\).

This covers the \(i=1\), \(A=p^3\) case as well.

#### \(A=\{p^2,p^2\}\)

This occurs only in the two-triple small component. The upper-cover list gives exactly
\[
\{p^2,p^2,h\},\qquad
\{p^2,p^2v\},\qquad
\langle p^4\rangle.
\]

For the first, any different decomposition of its content into three pairs would replace two \(p^2\)-pairs and \(h=h_1h_2\) by
\[
\{p^2,ph_1,ph_2\}.
\]
Equality of sums forces one \(h_j=p\), making the decomposition unchanged.

For the second, the only different pair–triple decomposition is
\[
\{pv,p^3\}.
\]
Equality of its sum multiset with \(\{p^2,p^2v\}\) forces \(v=p\), again making the families equal.

For \(\langle p^4\rangle\), equal content and rank already force \(f_2=f_1\).

#### \(A=\{g_1,g_1\}\), \(g_1=ab\)

The upper-cover candidates in S:138 are exhaustive, including \(a=b\).

For \(f_1=\{g_1,g_1,h\}\), cancellation gives
\[
g_2+k=g_1+h,\qquad
\{\sigma g_2,\sigma k\}
=
\{\sigma g_1,\sigma h\}.
\]
Different pairs with the same sum share no value. The two possible matchings therefore force \(g_2=h\) or \(g_2=g_1\), both forbidden.

For \(f_1=\{ab,abv\}\), a distinct \(f_2\) must have the form
\[
\{g_2,ab+w\},
\qquad g_2+w=abv.
\]
Matching sums either gives \(w=v\) and \(g_2=ab\), or gives \(w=0\). Neither is allowed.

The simple candidate again forces \(f_2=f_1\).

Thus N10 is excluded using only formal shape, content, sums, and the specified small-component automorphism.

### 3.10 Completion of B and B′

After these corrections, every \(z_R\) belongs to \(D'\), hence is a realization. Distinct source realizations have different boundaries, so their images are distinct.

The first half of the extension hypothesis gives an injection of realization sets. The reverse half gives an injection back. Finiteness then gives equality of the boundary collections, and Theorem 9.41(3) extends the given proper lift.

This proves the asserted one-sided statement when the realization counts are already known to agree, and proves B′ under (H′).

## 4. Section 5: repairs and completeness

### 4.1 Counterexample to Lemma S as written

Take the normal-form rank-five family
\[
R=\{aaa,aa,bb,bb\}.
\]
The component \(\{aaa,aa\}\) has an automorphism exchanging
\[
\langle aaa\rangle
\longleftrightarrow
\langle aa,aa\rangle
\]
and fixing its other elements. Extend it by the identity on the \(\{bb,bb\}\) component, and restrict to the proper part of \(R\).

Choose \(C=aaa\), \(g=aa\) inside \(C\), and \(h=aa\) inside the separate pair member. Then
\[
\gamma\{g,h\}=\langle aaa\rangle
\]
is simple, but \(C\) has shape \((3)\), not \((2,1)\).

I verified this automorphism by checking every lower-cover set.

The repair is:

> In Lemma S, assume \(g\ne h\).

The proof in S:153–159 is then valid. All uses of this lemma for E1 edges already have \(g\ne h\).

### 4.2 Lemma V and coinciding atoms

In S:219, the assertion that every relevant lower cover has two atoms is not justified if \(h=g'\).

Handle that case first. The simultaneous presence of the two families in Lemma V would give
\[
\{g,h,h\}\le R,
\]
contradicting Lemma M.

Otherwise \(g,g',h\) are distinct, and the displayed proof works: both rank-three images must be
\[
\{G,\gamma g'\},
\]
contradicting injectivity.

Thus the statement of V is correct; its proof needs this preliminary case.

### 4.3 The precise finite inputs

The independent computations establish the exclusion conclusions of (C1)–(C3), with the following explicit addition to (C2):

\[
\boxed{\{ab,ab\}\text{ cannot be simple in }\{abc,abd\},
\quad a,b,c,d\text{ distinct}.}
\tag{C2*}
\]

This distinguishes two genuinely different external colours. A uniform relabelling of \(\{abc,abc\}\) does not produce this family.

For (C4), the needed strengthening is:

\[
\boxed{
\begin{gathered}
Y=\{aa,Q\},\qquad
Q\in\{aaaab,aaabb,aaabc\};\\
\text{no isomorphism }\downarrow Y\setminus\{Y\}\to J
\text{ onto a down-closed }J\subseteq U\\
\text{maps }\{aaa,aa\}\text{ to a simple element.}
\end{gathered}}
\tag{C4-}
\]

I independently verified both the full-ideal version and (C4−).

The stronger version is indispensable to the written proof when \(r=5\), \(|K|=5\), and \(Y=R\). The definition of “can be simple in \(Y\)” in S:225 concerns a full principal ideal and does not itself supply this case.

### 4.4 Lemma P2 and the rank-four completion assertion

The conclusion of P2 follows from the expanded checks, but S:243 should not assert without qualification that every prescribed choice of \(T_1,T_2\) admits a rank-four completion using only additional pair members.

For example, the bare rank and member-size assumptions do not supply such a completion for
\[
R=\{aa,aaabc\},\qquad T_1=T_2=aa:
\]
after those two pairs, only three entries remain in the available member, insufficient for two more pairs.

Use the following case-specific argument instead.

For \(g=aa\):

- If both members properly contain \(aa\), choose subgroups \(aax\). The first list of (C2) excludes all possibilities except two copies of \(aaa\).
- If one member is exactly \(aa\), four-subgroups of the other exclude \(aaaa,aabb,aabc\). The surviving possibilities are precisely \(aa,aaa,aab,aaab\).

For \(g=ab\):

- If both members properly contain \(ab\), choose three-subgroups. The possibilities are \(aab,abb,abx\). The displayed checks together with (C2*) cover all coincidences of the external colours.
- If one member is exactly \(ab\) and the other contains an external colour, a four-subgroup \(abcx\) is excluded directly whenever available. If that other member is exactly \(abc\), the rank assumption forces another member, from which a filler pair can be selected.
- The subgroup \(aabb\) is excluded directly. What remains is \(a^kb\) or \(ab^k\).

Lemma D supplies the assertions about a third member containing \(g\) and a second disjoint copy of \(g\) in either member.

### 4.5 Restricting \(\gamma\)

The restrictions required by the repaired proof are legitimate:

| Finite input | Rank of tested family | Required restriction |
|---|---:|---|
| C1 | 4 | Always a full ideal strictly below \(R\). |
| C2 and C2* | 4 | Always a full ideal strictly below \(R\). |
| C3 | 4, 5 or 7 | The computation allows the proper part, so it applies also when the family equals \(R\). |
| C4 | 5 | Full ideal if strictly below \(R\); use C4− when it equals \(R\). |

For \(Y<R\), down-closedness of the image makes
\[
\gamma:\downarrow Y\longrightarrow\downarrow\gamma Y
\]
an isomorphism. Restricting further to its proper part also gives a down-closed image.

### 4.6 The neighbour count

After the preceding repairs, the member-type list is exhaustive.

For pair members, the argument in S:256 correctly distinguishes different partner atoms, equal partner atoms, and combinations of E1–E3.

For a member \(aab\):

- E3 is impossible.
- P2 restricts E2 partners to the pair members \(aa\) and \(ab\).
- With an E1 edge, W forces every partner to be the same member.
- Without E1, two distinct E2 partners are excluded by C3.

For \(abc\), the corrected E1 version of S excludes E1, and P2 excludes E2.

For \(aaa\), D and P3 exclude two different partners.

For a member \(M\) of size at least four, first address **equal partner atoms**, omitted from S:260:

- Two E2 partners with the same atom contradict D.
- Two E3 partners with the same atom contradict P3.
- An E2 and an E3 partner using the same atom also contradict P3 if the partner occurrences differ.

Now suppose the partner atoms are distinct. P2 and P3 leave only:

1. \(aa\) and \(ab\), with \(aaab\subseteq M\); or
2. two square atoms \(aa,bb\), both from E3, with \(aaabbb\subseteq M\).

These are exactly the C3 configurations in S:260. The argument applies to arbitrarily large \(M\), including members of size at least five.

This completes the proof that \(\Gamma\) is a matching. In particular, repeated member occurrences and one member meeting two others through the same atom create no missing case.

### 4.7 Two members

For \(R=\{K_1,K_2\}\):

- E1 forces both members to have rank at most two, hence \(r\le4\).
- E2 with a square atom gives \(r\le4\) by P2.
- E2 with \(ab\) gives \(\{ab,a^kb\}\) or its symmetric version. The proper-part C3 test for \(\{ab,aaaab\}\) applies, including equality with \(R\).
- E3 gives \(R=\{aa,K\}\), where \(|K|\ge5\) and \(aaa\subseteq K\). A five-subgroup is either \(a^5\), handled by C2, or one of the three C4 shapes. Use C4− in the equality case.

Thus there is no edge. Together with the matching argument, this proves the corrected Theorem C.

## 5. Theorem 1 and Corollary 2

### 5.1 Transport through the normal form

S:279 is correct.

Each normalization operation preserves rank and increases the number of members. Therefore \(N(R)\) still has at least two members.

An order isomorphism
\[
\theta:\downarrow N(R)\longrightarrow\downarrow R
\]
maps the unique greatest element to the unique greatest element. Consequently it maps:

- the proper part onto the proper part;
- the coatoms onto the coatoms.

Hence
\[
\widetilde\gamma=\gamma_R\theta
\]
has precisely the domain required by Theorem C. Applying the corrected C and Lemma A gives
\[
\partial z
=
\widetilde\gamma(\partial N(R))
=
\gamma_R(\partial R).
\]

No partition of the members of \(R\) needs to be transported through \(\theta\). Only the boundary extension is transported. This avoids any assumption that normalization preserves members or content.

The repaired B′ now extends the given proper lift, proving Theorem 1.

### 5.2 Induction for marks

For rank zero, the assertion is immediate. For ranks one through four, use Proposition 9.43.

For \(r\ge5\), Proposition 9.40 identifies the diagram over a coatom interval with that of its reduced pair. Every rank-three lower interval in that coatom interval is the same lower interval as in the original interval, with the same diagram. Its distinguished mark is therefore unchanged by reduction.

The restricted interval isomorphism preserves these marks, so induction supplies its lift. Theorem 9.41(3), using uniqueness on overlaps, glues the coatom lifts to a lift over the proper part. Theorem 1 extends it to the top.

Thus Corollary 2 follows after the stated repairs.

## 6. Independent computations

### 6.1 Method and exhaustiveness

I wrote the programs from the definitions without reading the author’s scripts.

The universal-poset search represents groups and families as sorted tuples retaining multiplicities. It constructs lower covers by splitting a member and dropping singleton parts.

To search for a prohibited simple image, it fixes that image, up to colour renaming:

- two different pairs map to \(\langle u^2v\rangle\);
- two equal pairs map to \(\langle u^3\rangle\);
- \(\{aaa,aa\}\) maps to \(\langle u^4\rangle\).

It then extends the map upwards, requiring exact equality of lower-cover sets and injectivity.

Unassigned atoms can map to pairs using existing colours or one or two fresh colours. There is no target alphabet bound of \(a,\ldots,f\). Above rank one, every colour of an image element already occurs in an atom below it, so no additional fresh-colour choice is necessary.

This enumerates the relevant maps up to target colour renaming. Some equivalent labellings can occur more than once; the counts below are search leaves, not asserted orbit counts.

As an independent validation of the poset construction, a separate recursive implementation of the packing definition agreed with the generated order on **60,642 ordered comparisons across 117 families**. Positive controls found each of the three expected simple/non-simple twin changes.

### 6.2 C1–C4

| Check | Scope | Result |
|---|---|---|
| C1 | 105 displayed families; 320 relevant choices of \(g\ne h\) | No prohibited image. |
| C2 | 47 queries covering the displayed cases and \(\{abc,abd\}\) | No prohibited image. |
| C3 | Seven non-vacuous proper-part queries, including the stronger assertion for \(\{aa,ab,aaab\}\) | No prohibited image. |
| C4 | All three full ideals | No prohibited image. |
| C4− | All three proper parts | No prohibited image. |

All source equality patterns needed in the proof are represented. In particular, filler pairs coinciding with the existing pair \(ab\) were included. Values outside \(a,\ldots,f\) introduce no additional source patterns: C1 uses at most six colours, and the other tested configurations use fewer. Target colours were unrestricted as explained above.

I verified the exclusion conclusions, not the author’s raw enumeration counts such as “2, 2, 5 isomorphisms” under an unspecified counting convention.

### 6.3 Theorem C: rank-five and rank-six normal forms

For each family below, I enumerated proper-part embeddings into down-closed subsets of \(U\), up to the target-labelling convention above. For every search leaf, I tested (A) directly over member partitions and verified the resulting boundary extension.

| Rank | \(R\) | \(|\downarrow R|\) | Search leaves | Leaves changing simplicity |
|---:|---|---:|---:|---:|
| 5 | \(aaaa,\ aa,\ aa\) | 11 | 1 | 0 |
| 5 | \(aaa,\ aaa,\ aa\) | 9 | 1 | 0 |
| 5 | \(aab,\ aa,\ aa,\ aa\) | 13 | 3 | 0 |
| 5 | \(aab,\ abb,\ aa\) | 26 | 4 | 1 |
| 5 | \(aab,\ aab,\ ab\) | 16 | 3 | 0 |
| 5 | \(aa,\ aaaab\) | 20 | 1 | 0 |
| 5 | \(aa,\ aaabb\) | 28 | 1 | 0 |
| 5 | \(aa,\ aaabc\) | 37 | 1 | 0 |
| 6 | \(aaaa,\ aa,\ aa,\ aa\) | 14 | 1 | 0 |
| 6 | \(aaa,\ aaa,\ aaa\) | 10 | 1 | 0 |
| 6 | \(aab,\ abb,\ aa,\ bb\) | 45 | 6 | 3 |
| 6 | \(aab,\ abb,\ abc\) | 69 | 4 | 0 |
| 6 | \(aa,\ aaaaab\) | 31 | 1 | 0 |
| 6 | \(ab,\ aaaaab\) | 33 | 1 | 0 |

All **29 search leaves across 14 normal forms** admitted a partition satisfying (A).

These are finite tests, not a catalogue verification in ranks five or six.

### 6.4 Theorem 1: actual arithmetic interval pairs

Realizations were enumerated from the scalar values and target sums. The programs constructed the diagrams, fibres, and all isomorphisms between the fixed proper diagrams, then tested which induced bijections of quotient fibres and whether their top boundaries extended.

Here \(\uplus\) denotes multiset union.

| Case | Source \((W;y)\) | Target \((W';y')\) | Realizations per side | Proper lifts | Changing simplicity | Extended |
|---|---|---|---:|---:|---:|---:|
| Rank 5, R2 | \((1^5,100^3;\ 2,102,201)\) | \((1^4,100^3;\ 103,201)\) | 1 | 1 | 1 | 1 |
| Rank 6, R2 | Previous source with \(10000^2\) added to \(W\), \(20000\) to \(y\) | Same addition to previous target | 1 | 1 | 1 | 1 |
| Rank 5, small component | \((1^6,100,10000;\ 3,3,10100)\) | Same pair | 1 | 2 | 1 | 2 |
| Rank 6, small component | \((1^6,100^2,10000^2;\ 3,3,10100,10100)\) | Same pair | 1 | 2 | 1 | 2 |
| Rank 5, \(\Delta\) factor | \((1,3^3,5,100^2,10000;\ 6,9,10200)\) | \((1,3^3,5,100^3,10000;\ 6,9,200,10100)\) | 2 | 4 | 4 | 4 |

All five pairs were checked to be reduced and sum-free.

There were **10 compatible proper lifts**, of which **8 changed simplicity**. Every one extended. The last example has non-singleton fibres and two top realizations, so the tests are not confined to value-injective diagrams.

I also enumerated common-cover candidates for eight representative N7–N9 boundary configurations, including both \(i=2\) alternatives and the inverse-normalization deficit-three case. They agreed with the corrected lists above.

### 6.5 Reproducibility and limitations

Programs retained in the working folder:

- `verify_u.py` — universal-poset searches for C1–C4 and C4−;
- `test_normal.py` — partition and boundary-extension tests;
- `test_intervals.py` — arithmetic realizations, fibres and proper lifts;
- `validate_engine.py` — direct packing comparisons and positive controls;
- `check_boundary_candidates.py` — representative common-cover enumerations.

The corresponding JSONL logs are also retained there.

I did **not** reproduce:

- the historical catalogue counts in S:163–179 or S:273;
- the rank-five catalogue of 783 normal forms;
- the author’s 377,408 or 6,068,478 enumeration counts;
- the antecedent computations behind paper 6, Theorem 4.1 or Proposition 9.43;
- the Lean formalizations of paper 5.

No network access was used. No prohibited project material or author scripts were read.

At most two Python computations ran concurrently, and every job finished within the ten-minute limit. The requested priority reduction through `nice -n 15` was denied; I did not retry that operation or change permissions. An optional final `py_compile` check was also blocked because the environment selected a cache directory outside the working folder; that check was not retried. The actual program executions and recorded mathematical checks completed successfully.

## 7. Required corrections

1. **S:151 and S:221:** add \(g\ne h\) to Lemma S and identify its use as an E1 lemma.
2. **S:219:** handle \(h=g'\) by Lemma M before invoking the three-distinct-atoms argument.
3. **S:228–230:** explicitly include the \(\{abc,abd\}\) case, or state an unambiguous independent-external-colour convention.
4. **S:233 and S:269:** state and use the proper-part strengthening C4−.
5. **S:243:** replace the blanket rank-four completion assertion by the case-specific P2 argument.
6. **S:260:** explicitly exclude equal partner atoms and repeated partner occurrences using D and P3.
7. **S:76:** explain why the one-atom source cannot be a repeated mixed-pair chain.
8. **S:82:** insert the global class-count argument proving uniqueness of \((a^2b)^k\).
9. **S:93–103:** specify the deletion in the longer factor when required, distinguish the N9 pair remainder, and apply paper 5, Theorem 1.2 after normalization.
10. **S:109–115 and S:127:** separate \(R=\{(p^3)^i,u^3\}\), correct its deficit to \(3\), and use its actual content.
11. **S:131:** explicitly note \(v\ne w\) before using absence of the other colour from \(W\).
12. **S:172:** prove that an (H′) extension is non-simple.
13. **S:283:** explain preservation of the local marked diagrams under Proposition 9.40 and mention the trivial rank-zero base.
14. **S:17–32 and S:287:** restore the restrictions in the imported Lemma N table and give the complete dependency list.

## 8. Dependencies of the corrected conclusion

The corrected proof uses:

- **Paper 5:** the packing model; Lemmas 3.1, 3.2 and 3.3(iv); normalization and its rank-preserving isomorphism, including Proposition 5.5; Theorems 1.1, 1.2 and 2.2; and the local description of gluings.
- **Paper 6:** Lemma 2.5, Theorem 4.1, Proposition 9.40, Theorem 9.41 and Proposition 9.43.
- **ANS-323:** the precise necessary-form classification Lemma N, including its parameter restrictions and listed target realizations.
- **New finite inputs independently checked here:** C1–C3 with the explicit C2* case, and C4−.

The historical catalogues and exploratory counts in Sections 3–4 are unnecessary for the corrected proof.

**Final recommendation:** accept Theorem 1 and Corollary 2 after the listed corrections. The frozen draft should not be accepted unchanged: it contains a false auxiliary statement, incorrect content bookkeeping in an inverse-normalization case, and an insufficiently stated finite input at the two-member rank-five endpoint.
