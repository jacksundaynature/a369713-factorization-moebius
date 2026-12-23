# REQ-344: Referee report, general-coordinate side avoidance, and mixed fibres

## Results and status

**PROVED.**

1. L1 is correct after supplying the missing argument in step (4). Consequently, the stated side-pair rigidity theorem holds in every rank.
2. Under a mark-moving isomorphism, (9) holds for all four core coordinates \(m,km,b,kb\) whenever the residual coordinate has rank at most one.
3. For arbitrary residual coordinates:
   - a witness for \(E(m,z)\) consisting entirely of pairs is excluded from every side realization;
   - a witness for \(E(b,z)\) consisting of pairwise distinct pairs is excluded;
   - a more general, explicitly checkable singleton-attachment criterion also excludes some witnesses containing triples.
4. Mixed coincidences between either \(m\) or \(km\) and any of \(0,k,h\), at arbitrary residual coordinates, force a marked side-pair witness. Hence they forbid moving the mark. This handles the \(m\)–\(k\) trade of ANS-341 in every rank.

**COMPUTER-ASSISTED.**

- The complete supplied rank-five catalogue has 268 nonorbit pairs. The side-pair theorem, the new general-coordinate lemmas, and the existing mixed-fibre exclusions account for all 268.
- In the specified rank-six sample, these arguments account for 319 of 330 nonorbit pairs. Eleven pairs remain outside the present criteria.
- The assertion in `L1.md:24–25` that all 220 pairs outside marked-side-pair coverage fail (9) is incorrect: 17 satisfy (9) and fail only (M).

**CONJECTURAL / NOT PROVED HERE.** General (TW′), unrestricted (9), and unrestricted (M).

## 1. Notation and elementary facts

Write
\[
A_t=\{ccc,xe\},\qquad B_t=\{cc,cxe\},\qquad x+e=2c,
\]
and
\[
k=\langle cc\rangle,\quad m=\langle xe\rangle,\quad
h=\langle ccc\rangle,\quad v=\langle cxe\rangle.
\]

The designated nonmarked outer atom is \(b\); its other outer companion is denoted \(o\). When considering an isomorphism \(\beta\), the convention is
\[
\beta(b)=m'(\beta t).
\]
In particular, \(\beta\) moves the actual source mark.

For a family \(F\), let \(C(F)\) be its content multiset and \(S(F)\) its member-sum multiset. The rank is
\[
r(F)=\sum_{G\in F}(|G|-1).
\]
Thus
\[
2r(F)-|C(F)|=\sum_{G\in F}(|G|-2),
\]
so \(F\) consists entirely of pairs exactly when \(|C(F)|=2r(F)\).

I use content and sum uniqueness from Lemma 2.5, and coordinate equivariance from Theorem 9.64. I do **not** assume that content size is preserved by an arbitrary order isomorphism.

Two elementary observations will be used repeatedly.

**Signature substitution.** If \(F\) and \(G\) have equal content and equal member-sum multisets, a selected packing of \(G\) into a realization can be replaced by \(F\). Match their members by sum and retain the unselected inputs in each realization member. Global content and every final member sum remain unchanged.

Consequently, a formal family with the signature of a known fitting family also fits.

**Cover content.** A family cover merges two blocks. Its content increase is:

- two occurrences when both blocks are singletons;
- one occurrence when precisely one block is a singleton;
- zero occurrences when neither is a singleton.

A known multiset content difference therefore identifies the singleton occurrences involved.

## 2. Referee report on L1

Line references below refer to the supplied `L1.md`.

| Location | Verdict |
|---|---|
| Lines 3–4: setting and target naming | **CORRECT.** |
| Step (1), lines 8–9 | **CORRECT.** Removing literal \(xe\) leaves content \(W-\{x,e\}\) and sums \(y-\{2c\}\), the signature of \(\{ccc\}\uplus R_0\). |
| Step (2), lines 10–11 | **CORRECT.** The coatom \(h\) is intrinsically distinguished, and equivariance gives the stated target coordinate and content. |
| Step (3), lines 12–14 | **CORRECT.** The transported cover adds exactly \(X,E\), so it merges those two singletons and creates literal \(XE\). |
| Corrected step (4), lines 16–20 | **GAP, repaired below.** The multiplicity argument is correct, but the stated uniqueness assertion was left unwritten. |
| Corollary, lines 27–28 | **CORRECT**, after repairing step (4), using ANS-341 Lemmas 2.1–2.2. |
| Side-pair rigidity, lines 36–39 | **CORRECT**, with the cited exposure and duality arguments. |
| Line 40: the two atomic coordinates | **CORRECT**, but the conclusion extends to all four coordinates at residual bottom. |
| Numerical assertion, lines 24–25 | **WRONG as written.** Seventeen of the other 220 pairs satisfy (9). |

### 2.1 Repair of step (4)

**PROVED — Repeated distinct-pair lemma.**

Let \(p=ab\), with \(a\ne b\). For \(n\ge2\), if a family \(F\) has exactly one lower cover, namely \(\{p\}^{n-1}\), then
\[
F=\{p\}^{n}.
\]

**Proof.** Suppose \(F\) has a member \(G\) of size at least three.

If \(|G|\ge4\), splitting off one singleton produces a lower cover still containing a member of size at least three. It cannot equal \(\{p\}^{n-1}\).

If \(|G|=3\) and \(G\) is not pure, its different pair refinements give different lower covers. If \(G=uuu\), splitting it produces the square pair \(uu\), which is not the distinct-entry pair \(p\).

Therefore all members of \(F\) are pairs. Removing different pair types gives different lower covers, so all members have one common type. The specified lower cover identifies that type as \(p\), and rank identifies the multiplicity as \(n\). ∎

Now let \(n\) be the maximum number of disjoint \(xe\) copies packing into \(S\). Since one literal \(xe\) is removed,
\[
\{xe\}^{n}\preceq S,\qquad
\{xe\}^{n}\npreceq S-\{xe\}.
\]
The maximum is additive over realization members.

The atom \(xe\) maps to the unique pair representative \(CX\). Induction with the repeated distinct-pair lemma gives
\[
\gamma(\{xe\}^{j})=\{CX\}^{j}\qquad(1\le j\le n).
\]
Step (3) gives
\[
\gamma(S-\{xe\})=S'-\{XE\}.
\]
The deleted target member \(XE\) contains no \(C\), so deleting it does not reduce the packing capacity for \(CX\). Hence
\[
\{CX\}^{n}\preceq S'-\{XE\}.
\]
Applying \(\gamma^{-1}\) contradicts the definition of \(n\). This completes L1.

### 2.2 Side-pair rigidity

**PROVED, in every rank.**

- If \(xe\) packs into a side realization, no presentation isomorphism moves the mark.
- If the pair of \(b\) packs into a side realization, no presentation isomorphism has \(\beta(b)=m'(\beta t)\).

The first statement follows by source exposure, foreign-core elimination preserving the exposed pair, and L1. The second follows by the established inverse-BL duality.

This proof does not require the lifted image of the source marked pair to remain literal. Thus it avoids the \(CXX\) issue of ANS-342.

### 2.3 Correction to the numerical statement

**COMPUTER-ASSISTED counterexample to `L1.md:25`.**

Take
\[
W=(2^2,5^4,6,8^2),\qquad y=(7,10,14,15),
\]
with core \((c,x,e)=(5,2,8)\), and choose \(b=\langle2\,5\rangle\).

The two realizations are
\[
\{(2,5),(2,8),(5,5,5),(6,8)\},
\]
and
\[
\{(2,5),(5,5),(2,5,8),(6,8)\}.
\]
Both are core realizations. There are no side realizations, so (9) holds vacuously.

Nevertheless, the residual pair \((2,5)\) gives
\[
E(0,q_0\{(2,5)\})=E(b,0_{P_0}),
\]
so (M) fails. The interval has 40 elements.

The corrected decomposition of the other 220 rank-five pairs is:
\[
143\text{ nonmarked side-pair cases}
+60\text{ general-coordinate cases}
+17\text{ (M)-only cases}.
\]

## 3. Classification of the first failures

For reproducibility, “first” means minimum evaluation rank, with ties resolved by core-coordinate priority
\[
m,\ km,\ b,\ kb,
\]
followed by the lexicographic choices implemented in `census344.py`.

A shape such as \(2223\) lists member sizes. The tables select one first witness per pointed pair; the output also records all minimum-rank coordinate types.

### 3.1 Complete supplied rank five

**COMPUTER-ASSISTED.** The calculation reconstructed all realizations, refinements, evaluations, and pointed automorphisms.

| Classification | Pairs |
|---|---:|
| Orbit pairs | 202 |
| Nonorbit: marked pair packs into a side realization | 48 |
| Nonorbit: nonmarked pair packs into a side realization, with no marked side pair | 143 |
| Nonorbit: (9) holds and (M) fails | 17 |
| Nonorbit: general-coordinate side failure after both side-pair tests pass | 60 |
| **Total nonorbit** | **268** |

The last 60 have exactly the following first-witness classification.

| \(d\) | Residual rank | Shape of \(f\) | Shape of \(S\) | Pairs | Status by the lemmas below |
|---|---:|---|---|---:|---|
| \(m\) | 2 | \(222\) | \(2223\) | 34 | Excluded |
| \(b\) | 2 | \(222\) | \(2223\) | 26 | Excluded |

In the nonmarked cases the three pair members of \(f\) are distinct. The residual coordinate is the residual top.

Among all minimum-rank coordinate choices, 29 pairs have only \(m\), 26 only \(b\), and five have both. There is no first failure at \(km\) or \(kb\) in these 60 cases.

### 3.2 Rank-six sample

The sample consists of every 97th row of the filtered unprotected catalogue:
\[
0,97,194,\ldots,18721.
\]
It contains 194 pointed presentations and 388 designated outer-atom pairs.

**COMPUTER-ASSISTED.**

| Classification | Pairs |
|---|---:|
| Orbit pairs | 58 |
| Nonorbit: marked side pair | 94 |
| Nonorbit: nonmarked side pair, with no marked side pair | 130 |
| Nonorbit: (M) only | 2 |
| Nonorbit: remaining general-coordinate side failures | 104 |
| **Total nonorbit** | **330** |

The 104 cases have the following first-witness classification. “Excluded” permits any certificate available in that pointed presentation.

| \(d\) | Residual rank | Shape of \(f\) | Shape of \(S\) | Pairs | Excluded |
|---|---:|---|---|---:|---:|
| \(m\) | 2 | \(222\) | \(22223\) | 31 | 31 |
| \(m\) | 2 | \(222\) | \(2233\) | 7 | 7 |
| \(b\) | 2 | \(222\) | \(22223\) | 26 | 26 |
| \(b\) | 2 | \(222\) | \(2233\) | 5 | 5 |
| \(m\) | 3 | \(2222\) | \(22223\) | 11 | 11 |
| \(b\) | 3 | \(2222\) | \(22223\) | 9 | 9 |
| \(m\) | 3 | \(223\) | \(2233\) | 7 | 4 |
| \(m\) | 3 | \(223\) | \(2224\) | 6 | 0 |
| \(b\) | 3 | \(223\) | \(2233\) | 2 | 0 |
| **Total** | | | | **104** | **93** |

The new marked attachment criterion applies to 54 of these 104 pairs; the nonmarked distinct-pair criterion applies to 52; their overlap has 13 pairs. Thus their union has
\[
54+52-13=93
\]
pairs.

Including side-pair rigidity and the two (M)-only exclusions gives
\[
94+130+93+2=319
\]
of the 330 nonorbit pairs.

## 4. General-coordinate side avoidance in every rank

### 4.1 A singleton-attachment criterion

**PROVED.**

Suppose \(f\in D\) satisfies
\[
q(f)=E(m,z),
\]
and contains no literal \(xe\). Suppose it has a literal pair member \(J\) of sum \(2c\). Put
\[
T=c\uplus J,\qquad
g=(f-\{J\})\uplus\{T\},\qquad
L=g\uplus\{cc\}.
\]
Assume:

1. \(T\npreceq f\);
2. \(L\) is \(\beta\)-admissible.

Then \(\beta\) cannot move the mark.

**Proof.** Signature comparison gives
\[
q(g)=E(v,z),\qquad q(L)=E(t,z).
\]
It also shows that \(g,L\) fit. There are covers
\[
f\prec g\prec L.
\]

Choose target names so that
\[
\beta(m)=\langle CX\rangle,\qquad X+E=2C.
\]
Lift \(L\), and write \(f'=\gamma f\), \(g'=\gamma g\), \(L'=\gamma L\).

Equivariance gives the multiset differences
\[
C(g')-C(f')=\{E\},\qquad
C(L')-C(g')=\{C,C\}.
\]
Thus the first cover attaches singleton \(E\) to an existing group; the second adds literal \(CC\).

If \(J=cc\), then \(T=ccc\). Its image is the unique representative \(CCC\). Since \(T\npreceq f\), this cube is absent below \(f'\) and present below \(g'\). Attaching \(E\ne C\) cannot create it, a contradiction.

Otherwise \(J=ab\), where
\[
a+b=2c,\qquad a,b,c\text{ are distinct}.
\]
The family
\[
\{cc,cab\}\preceq L
\]
is the large representative of a \(\Delta\) element \(s\). Its cube coatom is the same \(h\) as that of \(t\). Therefore \(\beta s\) has center \(C\), and
\[
\gamma\langle cab\rangle=\langle CUV\rangle,
\qquad U+V=2C.
\]

This triple is absent below \(f'\) and present below \(g'\). Since the cover adds only \(E\), the triple must contain \(E\). Since it also contains \(C\), its remaining entry is \(X\). Hence
\[
\beta s=\beta t,
\]
so \(s=t\), forcing \(J=xe\), contrary to the hypothesis. ∎

This criterion uses two explicitly constructed covers whose endpoint values lie in \(\operatorname{im}E\). It does not require an arbitrary chain from \(f\) to the top to remain in that image.

### 4.2 Marked witnesses consisting of pairs

**PROVED, for arbitrary residual coordinates.**

If \(\beta\) moves the mark and \(f\) consists entirely of pairs, then
\[
q(f)=E(m,z)\quad\Longrightarrow\quad xe\in f.
\]

**Proof.** Assume \(xe\notin f\). Its sum multiset contains \(2c\). Choose a distinct-entry pair \(J\) of that sum if one exists; otherwise choose \(J=cc\).

Use the construction of Section 4.1. The triple \(cJ\) cannot pack into the pair family \(f\).

If \(J\) has distinct entries, \(L\) has no pure-cube member, so it is admissible. If \(J=cc\), its only possible pure cube is \(ccc\), and the choice of \(J\) ensures that no distinct-entry pair of sum \(2c\) occurs elsewhere in \(L\). Thus \(L\) is again admissible.

Section 4.1 gives the contradiction. ∎

Combining this with side-pair rigidity proves:

> **PROVED:** Under a mark-moving isomorphism, no pair family in a side realization can represent \(E(m,z)\), for any \(z\).

Also, if a pair-family witness for \(E(km,z)\) has literal member \(cc\), removing it reduces the witness to this theorem.

### 4.3 Nonmarked witnesses consisting of distinct pairs

**PROVED, for arbitrary residual coordinates.**

Suppose
\[
\beta(b)=m'(\beta t).
\]
If \(f\) consists of pairwise distinct pairs, then
\[
q(f)=E(b,z)\quad\Longrightarrow\quad b\text{ is a literal member of }f.
\]

**Proof.** By source symmetry take \(b=\langle ce\rangle\), and suppose \(ce\notin f\).

Choose a pair member \(J\in f\) of sum \(c+e\). It contains no \(c\), since otherwise it would equal \(ce\). Put
\[
T=x\uplus J,\qquad
g=(f-\{J\})\uplus\{T\},\qquad L=g\uplus\{cc\}.
\]
Then
\[
q(g)=E(v,z),\qquad q(L)=E(t,z).
\]
The triple \(T\) contains no \(c\), has sum \(3c\), and is not pure: purity would force \(x=c\). Thus \(L\) has no cube and is admissible.

Lift \(L\). Since \(\beta(b)=\langle XE\rangle\), equivariance gives
\[
C(g')-C(f')=\{C\},\qquad
C(L')-C(g')=\{C,C\}.
\]
Consequently,
\[
L'=\{CC\}\uplus g',
\]
and \(g'\) is obtained from \(f'\) by attaching \(C\) to one member \(J'\).

The sum multisets of \(f'\) and \(g'\) differ by replacing \(2C\) with \(3C\), so
\[
s(J')=2C.
\]

Because \(f\) consists of distinct pairs, \(\downarrow f\) is Boolean. Therefore \(\downarrow f'\) is Boolean. Every member of \(f'\) must be either a pair or a triple of shape \(aab\). Indeed:

- \(aaa\) has a three-element, rank-two principal ideal;
- \(abc\) has a five-element, rank-two principal ideal;
- \(aabb\) has a nine-element, rank-three principal ideal.

None is Boolean. Every group of size at least four contains one of these three forbidden subgroups.

There are now two cases.

**Case 1: \(J'\) is a pair.**

If \(J'=CC\), then \(CCC\preceq g'\). Its inverse image is \(ccc\), which cannot pack into \(g\): the only source triple is \(T\), which is nonpure.

Otherwise \(J'=UV\), with \(U\ne V\) and \(U+V=2C\). Then
\[
\{CC,CUV\}\preceq L'
\]
is a large \(\Delta\) representative with center \(C\). Its inverse image must be a large \(\Delta\) representative with center \(c\). Its triple contains \(c\), whereas the only triple in \(L\) is \(T\), which contains no \(c\). This is impossible.

**Case 2: \(J'=aab\).**

Since \(s(J')=2C\), sum-freeness implies that \(J'\) contains no \(C\). Therefore
\[
C\uplus J'
\]
has shape \(aabC\), with three distinct values. Its principal ideal has 11 elements and rank three.

But every rank-three family below \(L\) has at most 10 elements in its principal ideal. All source members have size at most three, so such a family is either three pairs or a triple together with a pair. The respective bounds are
\[
2^3=8,\qquad 5\cdot2=10.
\]
The inverse image of \(C\uplus J'\) is therefore impossible. ∎

Combining this with side-pair rigidity proves:

> **PROVED:** No family of pairwise distinct pairs in a side realization can represent \(E(b,z)\), for any residual coordinate \(z\).

The distinctness hypothesis is material. Repeated source pairs give chain factors, allowing pure cubes in the image; the Boolean argument then does not apply.

### 4.4 All four coordinates at residual ranks zero and one

**PROVED, in every rank.**

Under the proposed mark-moving isomorphism,
\[
q(\downarrow S)\cap
E\bigl(\{m,km,b,kb\}\times\{z:r(z)\le1\}\bigr)=\varnothing
\]
for every side realization \(S\).

At residual bottom, the representatives of \(m,b,km,kb\) necessarily contain the corresponding outer pair. For example, the two possible pair partitions of the content of \(km\) are
\[
\{cc,xe\},\qquad \{cx,ce\};
\]
only the first has sum multiset \(\{2c,2c\}\). Thus all four bottom coordinates are covered by side-pair rigidity.

For a residual atom, its content is a pair.

- A witness for \(E(m,z)\) is a rank-two family with content size four, hence a pair family. Section 4.2 applies.
- For \(E(b,z)\), an admissible side lift has target coordinate \(E'(m',\beta_0z)\). The target residual coordinate is again an atom, so the image is a pair family. Apply Section 4.2 to \(\beta^{-1}\), then side-pair rigidity.
- A witness for \(E(km,z)\) is three pairs, with content
  \[
  c^2xeuv
  \]
  and at least two member sums \(2c\). If it contains neither \(xe\) nor \(cc\), those two sum-\(2c\) pairs contain no \(c\), using all four possible non-\(c\) occurrences. The remaining \(c,c\) would have to form \(cc\), a contradiction. Thus it contains \(xe\), or contains \(cc\) and reduces to Section 4.2 after deleting that member.
- The \(kb\) case follows in the target presentation by the same argument.

For the lifting step, an arbitrary pair-family packing survives foreign-core elimination: at most one pair packs into a removed cube \(ddd\), and that pair is \(dd\); the removed pair \(uv\) survives inside \(duv\). Thus admissibility can be obtained without losing these witnesses.

## 5. Mixed fibres in every rank

### 5.1 A general replacement argument

**PROVED.**

For
\[
d\in\{m,km\},\qquad a\in\{0,k,h\},
\]
a coincidence
\[
E(d,z)=E(a,w)
\]
forces a side realization admitting two disjoint copies of \(xe\). Consequently, no presentation isomorphism moves the mark.

**Proof.** Choose residual representatives \(F,G\) for \(z,w\), respectively. The coincidence says
\[
\Sigma(D_d\uplus F)=\Sigma(D_a\uplus G),
\]
where \(\Sigma=(C,S)\).

Complete \(G\) inside a residual realization \(R_0\), and consider
\[
A_t\uplus R_0=\{ccc,xe\}\uplus R_0.
\]
The core representatives of \(0,k,h\) fit inside the \(ccc\) member, leaving the literal member \(xe\) untouched.

Replace the selected \(D_a\uplus G\) by \(D_d\uplus F\) using signature substitution. The inserted family contains another \(xe\). Thus the resulting realization admits two disjoint marked pairs.

A core realization admits at most one marked pair: its core contributes one, and U3 excludes another in its residual groups. Therefore the constructed realization is side. Side-pair rigidity finishes the proof. ∎

In particular, the previously unhandled types
\[
m\text{--}k,\qquad m\text{--}h,\qquad km\text{--}h
\]
are now excluded under a mark-moving isomorphism, without restrictions on either residual coordinate.

By equivariance, the corresponding statements hold for the class \(\{b,kb\}\) when \(\beta(b)=m'\).

### 5.2 The rank-three \(m\)–\(k\) trade

For the ANS-341 example,
\[
F=\{cu,cv\},\qquad G=\{xu,ev\},\qquad J=\{ca,cb\},
\]
and
\[
E(m,q_0F)=E(k,q_0G).
\]
Apply the preceding replacement to
\[
\{ccc,xe\}\uplus G\uplus J.
\]
It gives exactly
\[
S_+=\{cxe,xe\}\uplus F\uplus J.
\]
The two disjoint marked pairs are explicit.

**PROVED:** Every realization of an \(m\)–\(k\) coincidence is mark-rigid by this argument, including the named rank-seven example.

**COMPUTER-ASSISTED:** Fresh reconstruction of that example again gave six realizations, 432 interval elements, and 540 families. The replacement produced the displayed \(S_+\).

### 5.3 Additional mixed-fibre exclusions from Section 4

Suppose
\[
E(m,z)=E(d,w),
\]
where \(d\in\{0,k,o,b,ko,kb\}\), and \(w\) has a residual representative consisting entirely of pairs.

The canonical representative on the right is a pair family containing no \(xe\): residual groups cannot contain \(xe\), by U3. Section 4.2 therefore excludes the coincidence under a mark-moving isomorphism.

A common central-pair signature can also be cancelled. For instance,
\[
E(km,z)=E(kb,w)
\quad\Longrightarrow\quad
E(m,z)=E(b,w).
\]
These observations exclude further higher-rank classes, but require the indicated hypotheses on representatives.

### 5.4 What remains for general (M)

Combine the preceding results with ANS-341 Section 3.1. Among mixed label pairs, the following schematic types are not completely excluded by the present arguments:

| Label classes | Remaining schematic core pairs |
|---|---|
| \(L_m\) versus \(L_b\) | \(m\)–\(b\), \(m\)–\(kb\), \(km\)–\(b\), \(km\)–\(kb\) |
| \(L_m\) versus the third outer class | \(m\)–\(o\), \(m\)–\(ko\), \(km\)–\(o\), \(km\)–\(ko\) |
| \(L_b\) versus the third outer class | \(b\)–\(o\), \(b\)–\(ko\), \(kb\)–\(o\), \(kb\)–\(ko\) |
| Two-pair class versus \(v\) | \(km\)–\(v\), \(kb\)–\(v\) |

This is a list of types not settled here, not an assertion that each type occurs. Several entries reduce by cancelling a common \(k\).

**COMPUTER-ASSISTED:** All 24 mixed nonorbit pairs in the complete rank-five catalogue, and all nine mixed nonorbit pairs in the rank-six sample, contain at least one of the previously excluded ANS-341 schemas. Thus mixed fibres leave no additional untreated pair in these two finite ranges.

## 6. Precisely what remains for (9)

### 6.1 The eleven sampled pairs

All eleven have (M). Their failure lies in (9), beyond the present witness criteria.

| First coordinate | Residual rank | Witness shape | Side shape | Pairs |
|---|---:|---|---|---:|
| \(m\) | 3 | \(223\) | \(2233\) | 3 |
| \(m\) | 3 | \(223\) | \(2224\) | 6 |
| \(b\) | 3 | \(223\) | \(2233\) | 2 |

Their original filtered row indices and designated pairs are:

| Row | Designated nonmark pair |
|---:|---|
| 2813 | \(ce\) |
| 9215 | \(cx,ce\) |
| 12222 | \(cx,ce\) |
| 14938 | \(cx,ce\) |
| 15811 | \(ce\) |
| 17169 | \(cx,ce\) |
| 17266 | \(ce\) |

These are failures of coverage by the present all-rank criteria, not counterexamples to (TW′).

### 6.2 A concrete remaining configuration

Take
\[
(c,x,e)=(16,9,23),
\]
\[
W=(8,9,10,11,14,16^4,23),\qquad
y=(25,32,34,48).
\]
There is a signature identity
\[
\{(9,23),(11,14),(8,10,16)\}
\approx
\{(8,10,14),(9,16),(11,23)\}.
\]
The right-hand family \(f\) refines the side realization
\[
S=\{(8,10,14),(9,16),(11,23),(16,16,16)\},
\]
and
\[
q(f)=E(m,1_{P_0}).
\]

The only member of \(f\) with sum \(2c=32\) is the triple
\[
(8,10,14).
\]
Thus the marked singleton-attachment criterion cannot start with a pair \(J\). Attaching \(c\) creates a four-entry group, so the auxiliary \(\Delta\)-core argument of Section 4.1 is unavailable.

**COMPUTER-ASSISTED:** This interval has 248 elements.

### 6.3 Unrestricted remaining cases

The all-rank argument still needs to handle:

- \(E(m,z)\) witnesses with larger members that do not admit the singleton-attachment certificate;
- \(E(b,z)\) witnesses beyond families of distinct pairs;
- \(E(km,z)\) and \(E(kb,z)\) witnesses that cannot be reduced by deleting literal \(cc\).

Endpoint content comparisons alone do not ensure that the intermediate values of an arbitrary branch chain lie in \(\operatorname{im}E\). The proofs above succeed by constructing particular intermediate values \(E(v,z)\) and \(E(t,z)\); no corresponding construction has been proved for all remaining witnesses.

## 7. Verification and artifacts

**COMPUTER-ASSISTED.** The checks used the earlier independent literal-refinement engine as a read-only import. Pointed automorphism membership was recomputed; catalogue orbit fields were not used.

| Artifact | Purpose |
|---|---|
| `census344.py` | Reconstruction, first-coordinate classification, and certificate search |
| `census5.json`, `census6.json` | Complete per-pair records for the stated ranges |
| `census5.log`, `census6.log` | Census totals |
| `verify344.py` | Fresh witness, certificate, mixed-schema, and small-family checks |
| `verification.json`, `verification.log` | Verification results |

Verification checked the actual fitting families and coordinate identities for attachment certificates. It also independently confirmed the small principal-ideal counts used above:
\[
3,\quad5,\quad9,\quad11
\]
for \(aaa,abc,aabb,aabC\), respectively, and reconstructed the rank-seven replacement example.

The final verification returned **PASS**. The record timestamp read with `TZ=Asia/Tokyo date` was **2026-12-23 12:12:32 JST**.

No network or Lean process was used. The local prior material examined included L1, TWIST, ANS-341, ANS-342, the branch-lifting appendix, and the relevant earlier checking programs. No novelty claim is made.

**Final status:** L1 and side-pair rigidity are established after the explicit repair. The new all-rank criteria account for every supplied rank-five nonorbit pair and all but eleven sampled rank-six nonorbit pairs. General (TW′) remains unproved.