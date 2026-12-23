# REQ-345: Mixed fibres are excluded; the remaining obstruction is a central-letter coatom

## Results and status

**PROVED, in every rank, using the previously established branch-lifting, equivariance, and side-pair theorems.**

1. Under a mark-moving isomorphism, **all of (M) holds**, at arbitrary residual coordinates.
2. All of (9) holds for \(E(m,z)\) and \(E(b,z)\), with no restriction on the sizes or multiplicities of witness members.
3. All four coordinates \(m,km,b,kb\) satisfy (9) when \(r(z)\le2\).
4. If two distinct unprotected cores have the same cube coatom, neither mark can move.
5. If \(ccc\) packs into a side realization, the mark of \(t\) cannot move.
6. Every remaining \(km\) obstruction can be localized to an admissible side realization and a single coatom obtained by splitting off \(c\) from a member of sum \(3c\). The \(kb\) case reduces to this case by a justified witness-duality argument.

**COMPUTER-ASSISTED.**

- The new arguments account for all eleven previously uncovered pairs in the specified rank-six sample.
- A rank-eight example with **700 elements**, **750 families**, and **four realizations** isolates the remaining difficulty: \(E\) is injective, neither single-outer coordinate has a side witness, and the only moving coordinate meeting a side branch is \(E(km,1_{P_0})\).
- This is the smallest example found in the bounded construction search described below, **not a certified global minimum**.

**CONJECTURAL / NOT PROVED HERE.**

The remaining central-letter coatom assertion in Section 7. Consequently, unrestricted (9), (TW′), and Conjecture 9.39 remain unproved.

The new proofs inherit the computer-assisted dependencies of the cited earlier theorems. They are not Lean proofs.

## 1. Setting and the proposed substitution

Use
\[
A_t=\{ccc,xe\},\qquad B_t=\{cc,cxe\},\qquad x+e=2c,
\]
and
\[
k=\langle cc\rangle,\quad m=\langle xe\rangle,\quad
h=\langle ccc\rangle,\quad v=\langle cxe\rangle.
\]
Let \(b=\beta^{-1}(m'(\beta t))\), and let \(o\) be the third outer atom. Thus
\[
L_m=\{m,km\},\qquad L_b=\{b,kb\},
\]
with all remaining core states in \(L_0\).

Write \(\Sigma(F)=(C(F),S(F))\) for content and member-sum multisets.

The established facts used below are:

- equality of evaluations is equality of signatures;
- matched-sum signature substitution preserves realizations;
- the literal-core consequences of (U1)–(U3);
- branch lifting and coordinate equivariance;
- side-pair rigidity for \(xe\) and the pair of \(b\);
- replacing a moved foreign small core \(A_s\) by \(B_s\) preserves side status for \(t\).

### Check of the observation in the request

| Location | Verdict |
|---|---|
| REQ-345, lines 6–8 | **CORRECT.** Substitution inserts a packing of \(xe\); if the result is side, side-pair rigidity applies. |
| Line 9, the displayed replacement of ANS-344 §6.2 | **CORRECT.** That example is resolved below by cube-side rigidity. |
| Line 9, duality for \(b,kb\) | **CORRECT after supplying the witness-duality argument in Section 6.** Lifting the entire original side realization is unnecessary. |
| Lines 10–12 | **CORRECT as the core/side exchange reduction.** For the four-coordinate problem one must retain \(E(d,z)\): irreducible \(km\) exchanges cannot all be rewritten as \(E(m,z)\). Section 8 gives an injective-\(E\) example demonstrating this distinction. |

## 2. Residual groups cannot contain a frozen output properly

### Lemma 2.1 — Frozen residual subgroups

**PROVED.** Let \(R_0\) be a residual realization. If \(J\) is a nontrivial subgroup of one of its members and
\[
s(J)\in\{2c,3c\},
\]
then \(J\) is that whole member.

**Proof.** Write the member as \(J\uplus U\). In
\[
B_t\uplus R_0=\{cc,cxe\}\uplus R_0,
\]
exchange \(J\) with the core member of the same sum.

If \(s(J)=2c\), the resulting realization contains \(cc\uplus U\) and the unchanged \(cxe\). If \(s(J)=3c\), it contains the unchanged \(cc\) and \(cxe\uplus U\).

In either case \(B_t\) packs into the result. The literal-member consequence of (U2) forces \(U=\varnothing\). ∎

In particular:

- no residual group contains \(ccc\);
- a residual \(cc\) is a literal member;
- residual groups cannot contain \(xe\), by this lemma and (U3).

The lemma applies to groups of arbitrary size, not just pairs.

## 3. Complete exclusion of mixed fibres

### Lemma 3.1 — Actual-mark mixing forces a marked side pair

**PROVED.** Suppose
\[
E(d,z)=E(a,w),\qquad d\in\{m,km\},\quad a\notin\{m,km\}.
\]
Then a side realization admits \(xe\). Consequently no isomorphism moves the mark of \(t\).

**Proof.** Choose residual representatives \(F,G\) of \(z,w\).

First suppose \(a\ne h\). Every such \(a\notin\{m,km\}\) has a representative \(D_a\) below \(B_t\). Complete \(G\) inside a residual realization \(R_0\), and replace
\[
D_a\uplus G
\quad\text{by}\quad
D_d\uplus F
\]
inside \(B_t\uplus R_0\).

The inserted \(D_d\) contains \(xe\). Its sum is \(2c\), so its matched old group is either:

- the selected core \(cc\), which is a whole member; or
- a selected residual group of sum \(2c\), which is a whole member by Lemma 2.1.

Thus the new realization has **literal member \(xe\)**.

It has no literal \(ccc\). Indeed:

- the original \(B_t\uplus R_0\) has none;
- the inserted \(D_d\uplus F\) has no cube \(ccc\);
- a newly assembled cube could only consist of an inserted \(cc\) and an unselected singleton \(c\);
- this cannot occur in a residual member, by Lemma 2.1;
- the selected part of the core triple leaves either nothing or one of its outer letters, never \(c\). If the triple is unselected, it remains \(cxe\).

The result cannot be an \(A_t\) realization, since it has no \(ccc\). It cannot be a \(B_t\) realization, since its literal \(xe\) would then be residual, contrary to (U3). Hence it is side.

Now suppose \(a=h\). Work in \(A_t\uplus R_0\), replacing \(\{ccc\}\uplus G\) by \(D_d\uplus F\). The original literal \(xe\) remains. The inserted \(xe\) is matched to a residual sum-\(2c\) group and is literal by Lemma 2.1. The result therefore admits two disjoint copies of \(xe\). A core realization admits at most one, so the result is side.

Side-pair rigidity finishes both cases. ∎

### Theorem 3.2 — All of (M)

**PROVED.** If \(\beta\) moves the mark of \(t\), every fibre of \(E\) is monochromatic for \(L_m,L_b,L_0\).

**Proof.** Lemma 3.1 excludes mixing \(L_m\) with its complement.

Apply the same lemma to \(\beta^{-1}\) at \(\beta t\), using equivariance. Since \(\beta(b)=m'(\beta t)\), this excludes mixing \(L_b\) with its complement. These two exclusions give (M). ∎

This closes every schematic pair in ANS-344 §5.4, including
\[
km\text{--}o,\qquad km\text{--}v,
\]
and their \(kb\) counterparts. No cancellation hypothesis or restriction on residual representatives is needed.

## 4. Cube-side rigidity

### Lemma 4.1 — Two unprotected cores with a common cube cannot move

**PROVED.** Suppose distinct unprotected cores \(t,s\) have the same cube coatom \(\langle ccc\rangle\). Every presentation isomorphism preserves both marks.

**Proof.** For either core,
\[
E_t(m_t,1)=E_s(m_s,1)=u,
\]
because both expressions have signature
\[
C(u)=W-\{c,c,c\},\qquad S(u)=y-\{3c\}.
\]

The target cores share a cube coatom, hence a center \(C\). By equivariance, the content deficit of \(\beta u\), relative to \(W'\), is:

- \(C^3\), if the corresponding mark is preserved;
- \(C^2\eta\), if it moves, where \(\eta\ne C\) is the omitted target outer letter.

These deficits must agree for \(t\) and \(s\). A preserved and a moved mark give different deficits. If both move, equality forces their omitted outer letters to agree. Their centers also agree, so the relation “outer letters sum to \(2C\)” forces the target cores to coincide. This contradicts \(\beta t\ne\beta s\).

Thus neither mark moves. ∎

In particular, a moved \(t\) is the only unprotected core with its cube coatom.

### Lemma 4.2 — Repeated core cubes are preserved by principal lifts

**PROVED.** If a principal lift \(\gamma\) is defined on a family containing \(ccc\), and \(\gamma\{ccc\}=\{CCC\}\), then
\[
\gamma\bigl(\{ccc\}^{j}\bigr)=\{CCC\}^{j}
\]
whenever the source family exists in its domain.

**Proof.** The family \(\{ccc\}^{j}\) has one atom and one lower cover. Its image has only atom \(CC\), so every image member is a power of \(C\).

A family of powers of \(C\) has exactly one lower cover only when all members are copies of \(CC\), or all are copies of \(CCC\). A member of size at least four has distinct singleton and two-block splittings; a mixture of squares and cubes also has distinct lower covers.

The image contains \(\gamma\{ccc\}=\{CCC\}\), excluding the square-only case. Rank gives exactly \(j\) cubes. The same argument applies to \(\gamma^{-1}\). ∎

Consequently principal lifts preserve
\[
\nu_c(F)=\max\{j:\{ccc\}^{j}\preceq F\}
       =\sum_{G\in F}\left\lfloor\frac{\operatorname{mult}_c(G)}3\right\rfloor.
\]

### Theorem 4.3 — Cube-side rigidity

**PROVED.** If \(ccc\) packs into a side realization, no presentation isomorphism moves the mark of \(t\).

**Proof.** Assume that \(\beta\) moves it.

First expose a literal cube. If a side realization has a member \(ccc\uplus U\), \(U\ne\varnothing\), take a member \(J\) of sum \(3c\) and replace
\[
\{ccc\uplus U,J\}
\quad\text{by}\quad
\{ccc,J\uplus U\}.
\]
The resulting realization has no literal \(xe\): the original side realization could not have one alongside its cube packing, and \(J\uplus U\) has at least three entries.

A realization with literal \(ccc\) and no literal \(xe\) is side. It cannot be \(A_t\); if it were \(B_t\), the cube together with the \(xe\) inside \(cxe\) would violate the literal-member property. Thus exposure preserves side status.

Now eliminate moved foreign small cores. Their replacement preserves side status. None can have center \(c\), by Lemma 4.1, and \(A_t\) cannot pack into a side realization. Therefore the exposed \(ccc\) survives. We obtain an admissible side realization \(S\) with literal \(ccc\).

Put
\[
g=S-\{ccc\},\qquad a=g\uplus\{cc\}.
\]
There are covers
\[
g\prec a\prec S,
\]
with
\[
q(g)=E(m,1),\qquad q(a)=E(km,1),\qquad q(S)=E(t,1).
\]

Name the target core so that
\[
\beta(m)=\langle CU\rangle,\qquad U+V=2C.
\]
Equivariance gives
\[
C(\gamma a)-C(\gamma g)=\{C,C\},\qquad
C(\gamma S)-C(\gamma a)=\{V\}.
\]
The first target cover adds a separate literal \(CC\); the second attaches \(V\ne C\) to an existing member. Neither changes the maximum packing number of \(CCC\). Hence
\[
\nu_C(\gamma S)=\nu_C(\gamma g).
\]

Lemma 4.2 and its inverse give
\[
\nu_C(\gamma S)=\nu_c(S),\qquad
\nu_C(\gamma g)=\nu_c(g).
\]
But deleting the literal cube gives
\[
\nu_c(S)=\nu_c(g)+1,
\]
a contradiction. ∎

## 5. All single-outer-coordinate witnesses are excluded

### Theorem 5.1 — Literal detection for \(E(m,z)\)

**PROVED.** Under a mark-moving isomorphism,
\[
q(f)=E(m,z)\quad\Longrightarrow\quad xe\text{ is a literal member of }f.
\]

**Proof.** Suppose \(f\) has no literal \(xe\). Choose a residual representative \(F_0\) of \(z\), complete it inside \(R_0\), and substitute
\[
\{xe\}\uplus F_0\longmapsto f
\]
inside \(A_t\uplus R_0\), using the packing with \(xe\) in its core member and \(F_0\) in \(R_0\).

The literal \(ccc\) remains untouched. The resulting realization has no literal \(xe\):

- untouched residual members cannot be \(xe\);
- an altered member can become the two-entry group \(xe\) only by inserting a literal member \(xe\), which \(f\) lacks.

It is therefore a side realization with literal \(ccc\), contradicting Theorem 4.3. ∎

Combining this with side-pair rigidity proves **all of (9) for \(m\)**.

In particular, the 248-element example of ANS-344 §6.2 is resolved. The argument does not attach \(c\) to its triple; it relocates the exchange while retaining the cube.

### Witness normalization

If \(f\preceq S\), with \(S\) side, replace every moved \(A_s\) packing into \(f\) by \(B_s\), simultaneously in \(f\) and \(S\).

The replaced members are literal in both families. Side status for \(t\) survives, the value of \(f\) stays fixed, and the number of literal pure cubes in \(f\) decreases. Thus the process gives
\[
\widehat f\preceq\widehat S,
\]
where \(\widehat f\) is admissible and \(\widehat S\) remains side.

This normalizes the **witness**, without requiring the entire side realization to become admissible.

### Theorem 5.2 — All of (9) for \(b\)

**PROVED.** No side realization has a witness for \(E(b,z)\), at any residual coordinate.

**Proof.** Normalize such a witness as above and lift \(\widehat f\). Equivariance gives
\[
q'(\gamma\widehat f)=E'(m',\beta_0z).
\]
The inverse isomorphism moves the target mark, so Theorem 5.1 in the target says that \(\gamma\widehat f\) contains literal \(m'\).

Its atom pulls back to the pair of \(b\), which consequently packs into \(\widehat f\preceq\widehat S\). This contradicts side-pair rigidity for \(b\). ∎

Repeated pairs, triples, and larger members are all covered.

## 6. The two-pair coordinates

### 6.1 Immediate reductions

**PROVED.** A side witness \(f\) for \(E(km,z)\) has no literal \(cc\).

Otherwise deleting that member gives a side witness for \(E(m,z)\), excluded by Theorem 5.1.

Also, if some residual representative \(F_0\) of \(z\) satisfies
\[
\{cc\}\uplus F_0\in D_0,
\]
then
\[
E(km,z)=E(m,q_0(\{cc\}\uplus F_0)),
\]
so the witness is excluded. Thus an irreducible remaining case cannot absorb a central pair into its residual coordinate.

### 6.2 Witness duality after (M)

**PROVED.** A normalized admissible side witness in any of the four active coordinates lifts to a witness that completes only to side realizations in the target.

**Proof.** Let \(p\) be its active source pair: \(xe\) for \(m,km\), and the pair of \(b\) for \(b,kb\). Side-pair rigidity says \(p\) does not pack into the source side realization.

Suppose the lifted witness completed to a target core realization. Decomposing its packing into core and residual parts gives another \(E'\)-coordinate for its value. By Theorem 3.2, that core coordinate has the same active label. Its representative contains the pair \(\beta(p)\).

Pulling this atom back through the principal lift puts \(p\) below the normalized source witness, a contradiction. ∎

This supplies unrestricted duality between the \(km\) and \(kb\) problems. It avoids the isolated-foreign-cube difficulty in normalizing an entire side branch.

### 6.3 Localization to one coatom

**PROVED.** Every remaining \(km\) witness can be localized to an admissible side realization \(R\) with
\[
f\prec R,\qquad
f=R-\{cK\}+\{K\},\qquad s(K)=2c,
\]
and
\[
q(f)=E(km,1_{P_0}).
\]

**Proof.** Normalize the witness \(f\), and put
\[
u=E(t,z).
\]
The value \(u\) covers \(q(f)=E(km,z)\). The prescribed-representative property of the order gives a family \(R\) representing \(u\), with \(f\prec R\).

Their content difference is exactly one \(c\). Hence the cover attaches singleton \(c\) to a member \(K\), and the sum difference gives \(s(K)=2c\).

The family \(f\) has no \(xe\) packing, and adding \(c\ne x,e\) cannot create one. Thus \(R\) is side.

Moreover \(R\) is admissible. A moved small core packing into it must have literal cube and pair members. Neither can be the newly created nonpure member \(cK\), so that small core would already pack into \(f\).

Restrict to the reduced lower interval \([\hat0,u]\). The core remains unprotected, its residual coordinate \(z\) becomes the residual top, and its rank is
\[
r(u)=r(z)+3.
\]
This gives the asserted form. ∎

There is another literal member \(J\) of \(R\), also a member of \(f\), with
\[
s(J)=2c:
\]
the sums of \(f\) contain the two distinguished copies of \(2c\).

Neither \(J\) nor \(K\) is \(cc\) or \(xe\). Sum-freeness then gives
\[
J\cap\{c,x,e\}=K\cap\{c,x,e\}=\varnothing.                 \tag{1}
\]
For example, if a sum-\(2c\) group contains \(x\), its remainder sums to the input value \(e\); unless the group is exactly \(xe\), this violates sum-freeness.

### 6.4 Residual rank at most two

**PROVED.** There is no \(km\) side witness when \(r(z)\le2\).

A residual representative has at most \(2r(z)\le4\) content occurrences. Therefore
\[
|C(f)|\le 4+4=8.
\]
But \(J,K\) supply at least four occurrences outside \(\{c,x,e\}\), while the signature of \(km\) supplies \(c,c,x,e\). Thus \(|C(f)|\ge8\).

Equality is necessary. Then \(f\) consists of four pairs: \(J,K\), and a partition of \(c,c,x,e\) into two pairs. The latter is either
\[
\{cc,xe\}\quad\text{or}\quad\{cx,ce\}.
\]
The first contradicts the reductions above; the second contains the pair of \(b\), contradicting side-pair rigidity.

Witness duality proves the same assertion for \(kb\). Together with Section 5, this establishes (9) for all four coordinates when \(r(z)\le2\).

## 7. The exact remaining assertion

The preceding reductions leave the following statement.

> **(K), CONJECTURAL.** Let \(\beta\) move the mark of an unprotected \(t\). No side realization has a member of sum \(3c\) containing \(c\).

Given the proved results above, **(K) in every rank is equivalent to (TW′) as a universal statement**.

- A violation of (K), say \(cK\) with \(s(K)=2c\), gives the side coatom
  \[
  f=R-\{cK\}+\{K\},\qquad q(f)=E(km,1).
  \]
  The impossible singleton remainder \(K=\{2c\}\) is excluded by sum-freeness.
- Conversely, every \(km\) obstruction localizes to precisely such a violation, by Section 6.3.
- Witness duality handles \(kb\).
- Theorem 3.2 and Section 5 already supply (M) and the \(m,b\) parts of (9).

Thus the remaining configuration can be taken to have:

\[
R=\{J,cK\}\uplus H,\qquad
f=\{J,K\}\uplus H,
\]
where
\[
s(J)=s(K)=2c,\qquad
\Sigma(f)=\Sigma(\{cc,xe\}\uplus F_0),
\]
with \(F_0\) a residual top realization, and:

- \(R\) and \(f\) are admissible;
- \(R\) is side;
- \(f\) has no literal \(cc\);
- neither \(xe\) nor the pair of \(b\) packs into \(R\);
- \(ccc\) does not pack into \(R\);
- (1) holds;
- \(r(F_0)\ge3\).

The lifted cover attaches the omitted target outer letter to an existing member. The cube-capacity argument does not contradict this: the source member \(cK\) is not the distinguished cube.

No exclusion of this configuration is proved here.

## 8. A 700-element remaining configuration

Take
\[
(c,x,e)=(60,44,76),
\]
and define
\[
J=(51,69),\qquad K=(40,40,40),
\]
\[
F_0=\{(40,40,980),(40,1025),(51,1005),(69,1000)\},
\]
\[
H=\{(44,1025),(60,1000),(60,1005),(76,980)\}.
\]

Let
\[
W=(40^3,44,51,60^3,69,76,980,1000,1005,1025),
\]
\[
y=(120,180,1056,1060,1065,1069).
\]

Its rank is \(14-6=8\).

### 8.1 The exchange

**PROVED.** There is the signature identity
\[
\boxed{\{cc,xe\}\uplus F_0\ \approx\ \{J,K\}\uplus H.}       \tag{2}
\]

The contents agree, and
\[
S(F_0)=S(H)=\{1056,1060,1065,1069\},\qquad
s(J)=s(K)=120.
\]

Put
\[
S_K=\{J,cK\}\uplus H,\qquad f=\{J,K\}\uplus H.
\]
Then
\[
f\prec S_K,\qquad q(f)=E(km,1_{P_0}).
\]
There is no literal \(cc\) to delete, and the residual input multiset contains no \(60\), so a residual \(cc\) cannot be added.

### 8.2 Exactly four realizations

**PROVED.** The complete realization list is
\[
A_t\uplus F_0,\qquad B_t\uplus F_0,\qquad
S_J=\{cJ,K\}\uplus H,\qquad S_K=\{J,cK\}\uplus H.          \tag{3}
\]

For completeness, each large output must contain exactly one of the four large inputs. All small inputs together sum to \(540\), below every large output, and two large inputs exceed every output.

The possible attachments are:

| Large input | Output and attached small inputs |
|---|---|
| \(980\) | \(1056:76\), or \(1060:40,40\) |
| \(1000\) | \(1060:60\), or \(1069:69\) |
| \(1005\) | \(1056:51\), or \(1065:60\) |
| \(1025\) | \(1065:40\), or \(1069:44\) |

There are exactly two perfect matchings, producing \(F_0\) or \(H\).

After \(F_0\), the remaining small inputs give \(A_t\) or \(B_t\). After \(H\), the remaining inputs are \(40^3,51,60,69\); output \(120\) is either \(40^3\) or \(51,69\), giving \(S_J,S_K\).

### 8.3 Reduced, sum-free, and unprotected

**PROVED.**

All listed realization members have at least two entries, so the pair is reduced.

Every merged subgroup without a large input has sum at least \(80\) and at most \(180\), outside \(W\). A subgroup containing a large input also avoids \(W\): the only additional proper case to check is
\[
980+40=1020\notin W
\]
inside \((40,40,980)\). Thus the pair is sum-free.

For unprotectedness:

- **U1:** no member in (3) contains \(60,60,44,76\).
- **U2:** above \(t\), the distinguished outputs \(120,180\) cannot join a large input, since every required attachment to a large input is at most \(89\). Nor can \(120\) attach residual inputs to reach \(180\): no residual subset sums to \(60\). Thus both distinguished outputs remain frozen.
- **U3:** the unique residual realization is \(F_0\), and none of its pairs sums to \(120\).

### 8.4 (M) holds, but the remaining \(km\) witness exists

**PROVED.** The residual interval is \(B_5\), with 32 elements. Its possible merged sums are
\[
80,1020,1060,1065,1056,1069,
\]
and its family is determined by its member-sum multiset.

These sums are disjoint from the core sums
\[
104,120,136,180.
\]
Consequently equality of two \(E\)-values first determines their residual families. The remaining core signature determines the core coordinate. Hence \(E\) is injective, so (M) holds for either designated nonmark.

**COMPUTER-ASSISTED.** Exact enumeration gives
\[
q(\downarrow S_J\cup\downarrow S_K)\cap\operatorname{im}E
=
\{E(0,0),\,E(0,\langle40\,40\rangle),\,E(km,1),\,E(t,1)\}.
\]
Thus among \(m,km,b,kb\), the only side intersection is
\[
E(km,1).
\]

Replacing \(f\) in \(S_K\) by the left side of (2) has exactly two outcomes:

- \(A_t\uplus F_0\), when the inserted \(cc\) enters \(cK\);
- \(B_t\uplus F_0\), when the inserted \(xe\) enters \(cK\).

Both are core realizations. This realizes the precise remaining exchange pattern.

### 8.5 Size and limitations

**COMPUTER-ASSISTED.**

| Object | Count |
|---|---:|
| Realizations | 4 |
| Families | 750 |
| Interval elements | 700 |
| Residual elements | 32 |
| \(E\)-coordinates | 352 |
| Distinct \(E\)-values | 352 |

The rank numbers are
\[
1,17,69,149,198,164,81,20,1.
\]

An independent pointed color-refinement computation excludes an automorphism fixing \(t\) and carrying \(m\) to either other outer atom; both exclusions occur at refinement round four.

Therefore this is **not a counterexample to (TW′)**. It is an example left untreated by the all-rank arguments above. The unresolved question concerns mark-moving isomorphisms to arbitrary other presentations.

The 700-element minimum is only within the 300 indexed cyclic constructions tested. No global minimality is claimed.

## 9. Verification, proof checks, and remaining status

The three delicate transitions in the proofs were checked explicitly:

1. **Cube preservation during normalization.** It requires Lemma 4.1. Without excluding another moved core of center \(c\), normalization could delete the cube.
2. **No cube creation in the mixed-fibre substitution.** This requires the full frozen-subgroup lemma, not merely the earlier statement about residual \(cc\). A cube assembled from an inserted square would otherwise leave a gap.
3. **Duality of arbitrary witnesses.** The witness is normalized and lifted; the entire original side realization is not assumed to lift. Theorem 3.2 excludes a core completion of its image.

The remaining cover \(K\prec cK\) falls outside these arguments. In the 700-element example,
\[
cK=(40,40,40,60)
\]
has shape \(aaab\), one of the exceptional simple/non-simple shapes. Assuming that its lift is necessarily a literal group with a predetermined letter correspondence would be unjustified.

The working-folder artifacts are:

| File | Purpose |
|---|---|
| `probe345.py`, `probe345.json` | Common-center and previous-witness checks |
| `search345.py`, `search_summary.json` | Initial isolated-\(km\) construction |
| `minimize345.py`, `minimize_summary.json` | Bounded 300-construction search |
| `final_example.json` | The displayed 700-element example |
| `verify345.py` | Independent target-sum enumeration and splitting-closure verification |
| `verification345.json`, `verification345.log` | Final results |

The independent verifier reproduced the four realizations, all 750 families, all 700 values, injectivity of \(E\), the exact side intersection, and both core exchange outcomes. It also checked the eleven previously uncovered sampled pairs: nine have marked relocation-to-cube certificates; the other two have admissible \(b\)-witness certificates.

Final verification returned **PASS**. The verification record was checked at **2026-12-23 12:38:57 JST**.

No network or Lean process was used. Local prior work examined included ANS-344, the relevant ANS-341 arguments, the branch-lifting appendix, and the current general-interval manuscript. No global novelty claim is made.

**Final mathematical status:** (M) is established in every rank. The \(m,b\) parts of (9) are established at all residual coordinates, and all four parts hold through residual rank two. Completing the central-letter coatom assertion (K) would finish (TW′) and the stated route to Conjecture 9.39. That assertion remains unproved.