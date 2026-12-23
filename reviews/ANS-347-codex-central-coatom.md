# REQ-347: The central-letter coatom assertion and the completion of (TW′)

## Result and status

**PROVED, with the existing computer-assisted dependencies listed below:** assertion **(K)** holds in every rank. Consequently **(TW′)** holds, and **Conjecture 9.39 holds in every rank**.

The decisive observation is on the target side. If
\[
\beta(m(t))=\langle CU\rangle,\qquad U+V=2C,
\]
then the target residual output multiset contains **no** \(C+U\). Therefore every representative of
\[
E'(\langle CC\rangle\vee\langle CU\rangle,\hat1)
\]
has exactly one member of sum \(C+U\), and has at most one completion to a realization.

For a hypothetical violation
\[
R_K=\{J,cK\}\uplus H,\qquad s(J)=s(K)=2c,
\]
this gives a contradiction:

- If \(J\ne K\), transferring \(c\) produces two distinct admissible realizations above the same family.
- If \(J=K\), the normal-form classification forces the receiving member in the lifted family to occur at least twice.

The second case requires a separate argument. It cannot be discarded: an explicit rank-nine example below has \(J=K\), exactly one side realization, and no marked pair or central cube in that side realization.

**COMPUTER-ASSISTED:** independent finite checks reproduce the 700-element example, test the repeated-member argument on 39 formal families, and examine bounded rank-eight and rank-nine constructions.

The new arguments have complete written proofs below. This report has not been independently refereed or formalized in Lean.

## 1. Setting and dependencies

Write
\[
A_t=\{ccc,xe\},\qquad B_t=\{cc,cxe\},\qquad x+e=2c,
\]
where \(c,x,e\) are distinct. Let
\[
k=\langle cc\rangle,\quad m=\langle xe\rangle,\quad
h=\langle ccc\rangle,\quad v=\langle cxe\rangle.
\]
A realization is *side* if neither \(A_t\) nor \(B_t\) packs into it.

Let \(\beta:P\to P'\) move the mark of the unprotected element \(t\), and put
\[
b=\beta^{-1}(m'(\beta t)).
\]
The two active coordinate classes are
\[
L_m=\{m,km\},\qquad L_b=\{b,kb\},
\]
where juxtaposition denotes the indicated rank-two join in \(\Delta\). The other seven core states form \(L_0\).

For a family \(F\), write
\[
\Sigma(F)=(C(F),S(F)),
\]
where \(C(F)\) is its content and \(S(F)\) its multiset of member sums.

The proof uses the following established results.

| Dependency | Source and use |
|---|---|
| Evaluation, signatures, prescribed representatives, and covers | General-interval paper, Lemmas 1.1 and 2.5; lower-interval paper, Lemma 3.1. Equal evaluations in a sum-free interval are exactly equal signatures. |
| Unprotectedness and literal core members | General-interval paper, Theorem 9.51 and Proposition 9.60; `branch.md`, Section 7. A moved core is unprotected, and its small-branch groups are literal members whenever they pack. |
| Principal lifts and equivariance | Theorems 9.63 and 9.64. Admissible families lift uniquely, compatibly on overlaps, and coordinates commute with \(\beta\). |
| Side-pair rigidity and normalization | Theorem 9.68 and its proof. Under a mark-moving isomorphism, neither \(xe\) nor the pair of \(b\) packs into a side realization. Moved foreign small branches can be replaced by large branches while preserving side status. |
| Normal forms and all isomorphisms between them | Lower-interval paper, Definition 1.0′, Theorem 1.2, Proposition 3.7, Theorem 5.2, Lemma 5.3, and Proposition 5.5. Used only for the repeated-member case of (K). |
| Mark-preserving isomorphisms lift | General-interval paper, Theorem 9.49. Used at the final step. |

These results retain their published computational dependencies. The reductions from ANS-345 needed here are rederived below rather than assumed as additional conjectures.

Throughout, “member” means a literal member of a formal family. A singleton is not a member.

## 2. Preliminary rigidity

### Lemma 2.1 — Frozen residual subgroups

**PROVED.** If \(R_0\) is a residual realization and a nontrivial subgroup \(J\) of one of its members satisfies
\[
s(J)\in\{2c,3c\},
\]
then \(J\) is that entire member.

**Proof.** Write the member as \(J\uplus U\). In
\[
\{cc,cxe\}\uplus R_0
\]
exchange \(J\) with the core group having the same sum.

For \(s(J)=2c\), the resulting realization contains \(cc\uplus U\) and the unchanged \(cxe\). For \(s(J)=3c\), it contains the unchanged \(cc\) and \(cxe\uplus U\). In either case \(B_t\) packs into the result. Its literal-member property forces \(U=\varnothing\). ∎

Consequently no residual group contains \(ccc\): its subgroup \(cc\) would be proper. No residual group contains \(xe\), by (U3).

### Lemma 2.2 — Distinct unprotected cores sharing a cube have fixed marks

**PROVED.** If distinct unprotected cores \(t,s\) share the cube coatom \(\langle ccc\rangle\), no presentation isomorphism moves either mark.

**Proof.** The two expressions
\[
E_t(m_t,\hat1),\qquad E_s(m_s,\hat1)
\]
have the same signature:
\[
C=W-\{c,c,c\},\qquad S=y-\{3c\}.
\]
Their images therefore agree.

The target cores share their cube coatom and hence their center \(C\). By equivariance, the content deficit of the common image is \(C^3\) when the corresponding mark is preserved, and \(C^2\eta\), with \(\eta\ne C\), when it moves.

One preserved mark and one moved mark give different deficits. If both move, equality forces their omitted outer letters to agree. Together with the common center and the relation between the two outer values, this makes the target cores equal, contrary to injectivity. ∎

### Lemma 2.3 — Cube-side rigidity

**PROVED.** If \(ccc\) packs into a side realization, the mark of \(t\) cannot move.

**Proof.** Assume it moves.

First expose a literal cube. If a side realization has a member \(ccc\uplus U\), \(U\ne\varnothing\), exchange its cube with another member \(J\) of sum \(3c\):
\[
\{ccc\uplus U,J\}\longmapsto\{ccc,J\uplus U\}.
\]
The original realization contains no \(xe\), by side-pair rigidity. The new one has no literal \(xe\), since the only new noncube member has at least three entries. A realization with a literal cube and no literal \(xe\) cannot be a core realization, by the literal-member property. Thus it remains side.

Normalize moved foreign small branches. Their centers differ from \(c\), by Lemma 2.2, so the exposed cube survives. Obtain an admissible side realization \(S\) with literal \(ccc\). Put
\[
g=S-\{ccc\},\qquad a=g\uplus\{cc\}.
\]
Then
\[
g\prec a\prec S,\qquad
q(g)=E(m,\hat1),\qquad q(a)=E(km,\hat1).
\]

Name the target outer values so that
\[
\beta(m)=\langle CU\rangle,\qquad U+V=2C.
\]
Equivariance gives
\[
C(\gamma a)-C(\gamma g)=\{C,C\},\qquad
C(\gamma S)-C(\gamma a)=\{V\}.
\]
Thus the first target cover adds a separate \(CC\), and the second attaches \(V\ne C\) to an existing member.

Principal lifts preserve
\[
\nu_c(F)=\max\{j:\{ccc\}^{j}\preceq F\}.
\]
Indeed, \(\{ccc\}^j\) has one atom and one lower cover. Its image has only atom \(CC\), so all its members are powers of \(C\). A family of powers with one lower cover consists entirely of squares or entirely of cubes. It contains the image \(CCC\), so it consists of exactly \(j\) cubes. The inverse gives the converse.

Neither target cover above changes \(\nu_C\): adding a separate square does not, and attaching \(V\ne C\) does not. Therefore
\[
\nu_c(S)=\nu_C(\gamma S)
=\nu_C(\gamma g)=\nu_c(g).
\]
Deleting a literal cube decreases this number by one, a contradiction. ∎

## 3. The target residual output that cannot occur

Fix the naming
\[
t'=\beta t,\qquad \beta(m)=\langle CU\rangle,\qquad U+V=2C.
\]
Thus \(m'(t')=\langle UV\rangle\). The inverse isomorphism moves the target mark, and its pulled-back actual source mark is \(\langle CU\rangle\).

### Lemma 3.1 — No residual \(CU\)

**PROVED.** The pair \(CU\) does not belong to the target residual diagram.

**Proof.** Otherwise, for a residual atom \(z'\),
\[
E'(\hat0,z')=E'(\langle CU\rangle,\hat0).
\]
Applying equivariance for \(\beta^{-1}\) gives
\[
E(\hat0,\beta_0^{-1}z')=E(m,\hat0).
\]
Equality of signatures says that the source residual atom is represented by \(xe\). This contradicts (U3). ∎

This uses only equivariance and (U3), not the full assertion (M).

### Lemma 3.2 — No residual output \(C+U\)

**PROVED.**
\[
C+U\notin y_0'.
\]

**Proof.** Suppose a target residual realization has a member \(L\) of sum \(C+U\). Lemma 3.1 gives \(L\ne CU\).

Start with the core realization
\[
\{CC,CUV\}\uplus R_0'.
\]
Exchange the subgroup \(CU\) of its triple with the member \(L\). The result is
\[
T=\{CC,VL,CU\}\uplus(R_0'-\{L\}).
\]
It contains literal \(CU\).

It is side:

- There is no literal \(CCC\). Residual groups contain no cube, by Lemma 2.1, and \(VL\ne CCC\) because \(V\ne C\).
- There is no literal \(CUV\). It cannot be \(VL\), since \(L\ne CU\). It cannot be residual, since a residual \(CUV\) would contain the forbidden residual pair \(UV\) of sum \(2C\).

Thus neither target core representative packs into \(T\). But side-pair rigidity for \(\beta^{-1}\), part (b), forbids the pair \(CU\) in a target side realization. Contradiction. ∎

### Corollary 3.3 — A unique receiving member and a unique completion

**PROVED.** If
\[
q'(f')=E'(k'\vee\langle CU\rangle,\hat1),
\]
then \(f'\) has exactly one member of sum \(C+U\), and at most one upper cover representing \(y'\).

**Proof.** Its signature is
\[
C(f')=W'-\{V\},\qquad
S(f')=\{2C,C+U\}\uplus y_0'.
\]
Lemma 3.2 and \(U\ne C\) give exactly one member of sum \(C+U\).

Any completion to a realization is a cover with content difference \(\{V\}\), so it attaches \(V\) to one member. Comparing the sum multisets forces that member to have sum \(C+U\). There is only one such member, hence at most one completion. ∎

## 4. The repeated-member case

Two distinct receiving groups give two different upper covers. Repeated identical groups do not. The following formal lemma handles that distinction.

### Lemma 4.1 — A repeated-group coatom survives a principal-ideal isomorphism

**PROVED from the normal-form classification.** Let
\[
R=\{J,cJ\}\uplus H,\qquad f=\{J,J\}\uplus H,
\]
where \(c\notin J\), \(|J|\ge2\), and \(J\) is not a pure square \(aa\).

For every order isomorphism
\[
\gamma:\downarrow R\longrightarrow\downarrow R',
\]
there are groups \(Q,T\), literal members of \(R'\), and a letter \(v\notin Q\), such that
\[
T=vQ,\qquad
\gamma\{J\}=\{Q\},\qquad
\gamma\{cJ\}=\{T\},
\]
and
\[
\boxed{\gamma f=R'-\{T\}+\{Q\}.}                         \tag{4.1}
\]
In particular, \(\gamma f\) contains at least two copies of the member receiving \(v\).

**Proof.**

**First, the two designated members survive source normalization.** The group \(J\) is adjacent to \(cJ\). Thus an \(aab\) member among them cannot be isolated. Any repeated color that could trigger an R2 normalization of either designated member occurs at least twice in the other. Such an R2 step is therefore blocked.

If \(|J|=2\), the assumptions say that \(J=ab\) and \(cJ=abc\) have distinct letters; neither is normalizable. Consequently every normalization step acts on \(H\).

The canonical normalization maps also respect the replacement \(cJ\mapsto J\):
\[
f\longmapsto N(R)-\{cJ\}+\{J\}.                          \tag{4.2}
\]
For an R2 step on another member, the possible common part is its one shared atom; the R2 map is equivariant in that atom. For an isolated-\(aab\) step the assertion is the product construction. Thus both constructions leave the designated members intact and give (4.2).

**Second, the component containing these two members is not exceptional.** They lie in one component, since they share every pair of \(J\). For \(n=|J|\ge3\), that component contains members of sizes \(n,n+1\). None of the nine exceptional components of the lower-interval Theorem 1.2 has this pair of sizes. For \(n=2\), it contains a distinct-letter triple, also excluding every exceptional component.

Conjugate \(\gamma\) by canonical normalizations. Theorem 1.2 writes the resulting isomorphism as a gluing followed by automorphisms supported on the nine exceptional components. Those automorphisms are the identity on the designated component and fix the tops of all other components. Hence the normalized image of (4.2) is
\[
N(R')-\{T\}+\{Q\}.
\]

The gluing on \(cJ\) is induced by a color bijection: \(cJ\) is not of shape \(aab\), the only shape allowing the extra pair exchange in a monomial-induced local isomorphism. Therefore
\[
T=vQ,\qquad v\notin Q.
\]

**Third, \(Q,T\) also survive reverse normalization.** They are literal, unchanged members of \(R'\).

For \(n\ge3\), a nonpair group created by normalization has a repeated square \(a^2\). If it were either \(Q\) or \(T\), the other designated group would contain the same \(a^2\), blocking that R2 step. The two nonpair groups cannot come from one original member, since normalization creates at most one nonpair descendant of an original member. The existence of a square in another original member is preserved by every normalization operation, so performing other steps first does not evade the obstruction.

For \(n=2\), \(Q\) is a distinct-letter pair and \(T\) a distinct-letter triple. The triple cannot be created by normalization. Creating \(Q\) by an isolated-\(aab\) split would be blocked by its common pair with \(T\).

Thus the target canonical maps likewise commute with \(T\mapsto Q\). Reversing target normalization gives (4.1). Since \(R'\) already contains \(Q\), replacing \(T\) by another \(Q\) leaves at least two copies. ∎

The pure-square exclusion is essential. There is an isomorphism
\[
\downarrow\{aa,aab\}\cong\downarrow\{aaab\}
\]
that sends the coatom \(\{aa,aa\}\) to the single group \(aaa\). The latter receives \(b\) only once. Section 9 includes this as a negative control.

## 5. Proof of (K)

### Theorem 5.1 — Central-letter coatom rigidity

**PROVED.** If \(\beta\) moves the mark of an unprotected \(t\), no side realization has a member \(cK\) with
\[
s(K)=2c.
\]

**Proof.** Suppose such a side realization exists.

Side-pair rigidity gives no \(xe\) packing. The remainder \(K\) has at least two entries: a singleton remainder would be the input value \(2c\), contradicting sum-freeness because \(cc\) is mergeable. Also \(K\ne cc\), by cube-side rigidity. Thus \(cK\) is nonpure and has at least three entries.

Normalize all moved foreign small branches. Their replaced members are literal cubes and pairs, so they cannot remove this nonpure member \(cK\). We obtain an admissible side realization, still denoted
\[
R_K=\{J,cK\}\uplus H,
\]
where \(J\) is a member of sum \(2c\), available because \(2c\in y\).

We have \(J\ne xe\). Nor can \(J=cc\): transferring \(c\) would produce
\[
\{ccc,K\}\uplus H,
\]
a realization with a cube and no \(xe\), hence a side realization, contradicting Lemma 2.3.

Sum-freeness now gives
\[
J\cap\{c,x,e\}=K\cap\{c,x,e\}=\varnothing.                \tag{5.1}
\]
Indeed, a sum-\(2c\) group containing \(c\) is \(cc\), or its remaining subgroup sums to the input value \(c\). A group containing \(x\) is \(xe\), or its remainder sums to the input value \(e\); similarly for \(e\).

Set
\[
f=\{J,K\}\uplus H.
\]
It is an admissible coatom of \(R_K\), and its signature gives
\[
q(f)=E(km,\hat1).
\]
Its principal image therefore satisfies
\[
q'(\gamma f)=E'(k'\vee\langle CU\rangle,\hat1).           \tag{5.2}
\]
Corollary 3.3 applies.

**Case 1: \(J\ne K\).** Transfer \(c\) to obtain
\[
R_J=\{cJ,K\}\uplus H.
\]
It is side: (5.1) shows that the transfer creates no \(xe\).

It is admissible. If a moved small core packed into it, its cube and pair would have to be literal members. Neither can be the new nonpure member \(cJ\), so both would already be members of the admissible family \(f\).

The distinct admissible realizations \(R_J,R_K\) have distinct principal images, by inverse uniqueness. Their lifts agree on \(f\). Thus \(\gamma f\) has two different realization covers, contradicting Corollary 3.3.

**Case 2: \(J=K\).** Now
\[
R_K=\{J,cJ\}\uplus H,\qquad f=\{J,J\}\uplus H.
\]
By (5.1), \(c\notin J\). Moreover \(J\) cannot be a pure square \(aa\), since \(2a=2c\) would give \(a=c\), and \(J=cc\) was excluded.

Apply Lemma 4.1 to the principal lift of \(R_K\). It gives
\[
\gamma f=R_K'-\{vQ\}+\{Q\},
\]
with at least two literal copies of \(Q\) in \(\gamma f\).

The content difference in this cover is \(\{V\}\), by (5.2), so \(v=V\). Comparing member sums forces
\[
s(Q)=C+U.
\]
Thus \(\gamma f\) has at least two members of sum \(C+U\), again contradicting Corollary 3.3.

Both cases are impossible. ∎

This proves (K) for arbitrary target presentations, not just for automorphisms of the source presentation.

## 6. Completion of (TW′)

### 6.1 Detection of the actual marked pair

**PROVED.** Under a mark-moving isomorphism,
\[
q(f)=E(d,z),\quad d\in\{m,km\}
\quad\Longrightarrow\quad xe\preceq f.                  \tag{6.1}
\]

For \(d=km\), suppose \(xe\) does not pack into \(f\). The value
\[
u=E(t,z)
\]
covers \(q(f)\). The prescribed-representative property supplies \(g\succ f\) with \(q(g)=u\).

The signature difference is one \(c\), and the sum difference replaces \(2c\) by \(3c\). Therefore
\[
g=f-\{K\}+\{cK\},\qquad s(K)=2c.
\]
Adding \(c\ne x,e\) cannot create \(xe\), so \(g\) contains no \(xe\).

Pass to the reduced presentation of \([\hat0,u]\). The element \(t\) remains unprotected, the restricted isomorphism moves its mark, and \(g\) is a side realization with member \(cK\). This contradicts (K).

For \(d=m\), the value \(E(km,z)\) covers \(E(m,z)\). A prescribed extension of \(f\) along that cover adds a separate \(cc\), since the content difference is \(\{c,c\}\). This cannot create an \(xe\) packing. The \(km\) case therefore proves the \(m\) case.

Side-pair rigidity now excludes every side witness for \(E(m,z)\) or \(E(km,z)\).

### 6.2 The other two active coordinates

**PROVED.** No side realization has a witness for \(E(b,z)\) or \(E(kb,z)\).

Suppose \(f\preceq S\) is such a witness. Normalize every moved small branch packing into \(f\), simultaneously in \(f\) and \(S\). The selected groups are literal in both. Their replacements preserve the value of \(f\), preserve side status of \(S\), and decrease the number of literal pure cubes in \(f\). The resulting witness \(\widehat f\) is admissible.

Its lift satisfies, by equivariance,
\[
q'(\gamma\widehat f)=E'(m',\beta_0z)
\quad\text{or}\quad
E'(k'm',\beta_0z).
\]
Apply (6.1) to \(\beta^{-1}\). The target actual marked pair \(UV\) packs into \(\gamma\widehat f\). Pulling its atom back through the principal lift puts the pair of \(b\) into \(\widehat f\preceq\widehat S\), contrary to side-pair rigidity.

Thus all four active coordinates avoid all side branches. This is **(N)**, called (9) in ANS-345.

### 6.3 Complete exclusion of mixed fibres

**PROVED.** Every fibre of \(E\) is monochromatic for \(L_m,L_b,L_0\).

For completeness, here is the signature-substitution argument.

Suppose
\[
E(d,z)=E(a,w),\qquad d\in L_m,\quad a\notin L_m.
\]
Choose residual representatives \(F,G\) of \(z,w\).

If \(a\ne h\), choose its core representative \(D_a\) below \(B_t\), complete \(G\) inside \(R_0\), and substitute
\[
D_a\uplus G\longmapsto D_d\uplus F
\]
inside \(B_t\uplus R_0\).

The inserted \(xe\) is literal. Its matched old group of sum \(2c\) is either the whole core \(cc\), or a whole residual member, by Lemma 2.1.

The resulting realization has no literal cube. The original large-core realization has none, and residual families contain no cube. An inserted \(cc\) cannot acquire an unselected \(c\) in a residual member, by Lemma 2.1. In the core triple, selecting a nonmarked pair leaves an outer letter, not \(c\); selecting the triple leaves nothing.

Thus the new realization has literal \(xe\) and no literal cube. It cannot be small-core. It cannot be large-core, since its literal \(xe\) would then be residual, contrary to (U3). It is side, contradicting side-pair rigidity.

If \(a=h\), make the substitution inside \(A_t\uplus R_0\). The old literal \(xe\) remains, and the inserted \(xe\) is literal by Lemma 2.1. The result admits two disjoint \(xe\) pairs. A core realization admits at most one, because its residual part admits none. Again the result is side, a contradiction.

This excludes mixing \(L_m\) with its complement. Apply the same argument to \(\beta^{-1}\), using equivariance, to exclude mixing \(L_b\) with its complement. These exclusions give **(M)**.

Combining Sections 6.1–6.3 proves **(TW′)** in every rank.

## 7. From (TW′) to Conjecture 9.39

Let \(\sigma\) exchange \(m\) and \(b\), fixing the third outer atom. Define
\[
\tau(E(d,z))=E(\sigma d,z),\qquad
\tau(u)=u\quad(u\notin\operatorname{im}E).
\]

**PROVED.** This is an automorphism.

Condition (M) makes it well defined: within each of \(L_m,L_b,L_0\), the transformation makes the same fixed change to the content and sum multisets. It is an involution.

To verify order preservation, consider a cover \(u\prec u'\). If neither endpoint is active, both are fixed. Otherwise choose prescribed representatives \(f\preceq g\) and a realization \(R\) above \(g\). By (N), \(R\) cannot be side. Thus it is a core realization with a residual part. The chosen packing decomposes the cover into core and residual coordinates
\[
u=E(d,z),\qquad u'=E(d',z'),\qquad d\le d',\ z\le z'.
\]
Consequently
\[
E(\sigma d,z)\le E(\sigma d',z').
\]
So \(\tau\) preserves all covers and, being an involution, is an automorphism. This proves (TW).

The twist fixes the entire lower interval of every other element \(s\ne t\) of type \(\Delta\). Here is the argument.

If such an \(s\) were moved, write \(s=E(d,z)\) with \(\sigma d\ne d\). A moved rank-two core coordinate is two pairs; its residual coordinate has rank one, giving six content entries, whereas a \(\Delta\) element has five. Thus \(d\) must be an outer pair, and its residual coordinate must be a pure triple. Both \(s\) and \(\tau s\) would then have that same triple as their cube and different outer pairs of \(t\) with the same sum. The three outer-pair sums of \(t\) are distinct. Contradiction.

If an atom below a fixed \(s\ne t\) were moved, it and its image would be distinct outer atoms of \(t\). Their union contains all three values \(c,x,e\). Those would therefore be the three values of \(s\). Their midpoint is unique, so \(s\) would have the same core as \(t\), giving \(s=t\). Thus all atoms below \(s\) are fixed. The rank-two elements of \(\Delta\) have different sets of atoms below them, so they too are fixed.

Now start with any isomorphism \(\beta:P\to P'\). If it moves a mark at \(t\), compose it on the right with this twist. Since
\[
\tau(m(t))=b=\beta^{-1}(m'(\beta t)),
\]
the composition preserves the mark at \(t\). It has exactly the same behavior on every other mark.

Repeating reduces the number of moved marks by one each time. Eventually an isomorphism preserving all marks is obtained. Theorem 9.49 lifts that isomorphism to the diagrams.

Therefore:

> **PROVED, with the listed established dependencies.**  
> If two reduced sum-free intervals are isomorphic, their diagrams are isomorphic. This is Conjecture 9.39 in every rank.

This proves existence of a liftable isomorphism. It does not assert that the original isomorphism lifts.

## 8. Attacks on the three weakest steps

### 8.1 Could the target residual output \(C+U\) survive?

The apparent escape is a residual member \(L=CU\): exchanging it with the core subgroup merely permutes equal groups.

That escape is excluded separately by Lemma 3.1, directly from equivariance and source (U3). For every other \(L\), the exchanged realization has literal \(CU\) and neither core representative. The two possible hidden core groups are explicitly excluded:

- residual \(CCC\) by frozen residual subgroups;
- residual \(CUV\) by residual (U3).

Thus the output exclusion does not assume literal detection for an arbitrary lifted witness and does not depend on (K).

### 8.2 Could the second realization lose admissibility?

Yes, this needed checking. The transfer changes the member \(J\) into \(cJ\), which might contain new subgroups.

However every moved small core is unprotected. Its cube and pair must be literal members in any realization admitting it. The new \(cJ\) is neither a pure cube nor a pair. Hence a moved small core in \(R_J\) would already be literal in \(f\), contradicting admissibility of \(f\).

This check avoids assuming that every side realization automatically lifts.

### 8.3 Could normalization destroy the repeated receiving member?

It can in general. The explicit pure-square counterexample
\[
\{aa,aab\}\longleftrightarrow\{aaab\},\qquad
\{aa,aa\}\longleftrightarrow\{aaa\}
\]
shows that an unrestricted repeated-member claim is false.

The proof uses both exclusions that prevent this:

1. \(J\ne aa\), forced here by \(s(J)=2c\) and the exclusion of \(cc\).
2. \(c\notin J\), forced by sum-freeness.

They make the designated component nonexceptional and block normalization of both designated members. The shared-atom equivariance of the normalization maps is also required; a claim about global letter bijections would not suffice.

The finite checks below test the stronger persistence statement (4.1), including extra members sharing the atom \(J\), and recover the pure-square failure as a negative control.

## 9. Computations and the suggested approaches

All computations here were performed from integer multiset definitions or the formal packing definition. No earlier enumeration program was imported.

### 9.1 The 700-element example

**COMPUTER-ASSISTED.** The independent reconstruction gives:

| Object | Count |
|---|---:|
| Realizations | 4 |
| Families | 750 |
| Interval elements | 700 |
| \(E\)-coordinates | 352 |

The rank numbers are
\[
1,17,69,149,198,164,81,20,1.
\]

The complete lower-cover audit requested in suggestion 1 is:

| Family | Lower covers | Lower covers whose values lie in \(\operatorname{im}E\) |
|---|---:|---|
| \(R_J\) | 8 | Exactly \(f\), at \(E(km,\hat1)\) |
| \(R_K\) | 8 | Exactly \(f\), at \(E(km,\hat1)\) |
| \(f\) | 6 | None |

Thus no additional lower cover of \(f\) supplies the missing coordinate argument. The useful feature is the pair of upper extensions of \(f\).

**PROVED by Theorem 5.1:** no pointed isomorphism from this interval to **any** reduced sum-free presentation can move this mark. This answers the cross-presentation existence question without a bound on target values or the number of target presentations. All presentations themselves were not enumerated.

### 9.2 A genuine repeated-member configuration

**COMPUTER-ASSISTED.** Take
\[
(c,x,e)=(60,44,76),\qquad J=K=(31,40,49),
\]
and
\[
H=\{(44,1000),(60,1002),(60,1004),(76,975)\}.
\]
A residual realization is
\[
F_0=\{(31,31,1000),(40,49,975),(40,1004),(49,1002)\}.
\]
Then
\[
\{cc,xe\}\uplus F_0\approx\{J,J\}\uplus H.
\]

The presentation is
\[
W=(31^2,40^2,44,49^2,60^3,76,975,1000,1002,1004),
\]
\[
y=(120,180,1044,1051,1062,1064).
\]
Its rank is nine. Exact enumeration gives:

| Object | Count |
|---|---:|
| Realizations | 3 |
| Families | 1,950 |
| Interval elements | 1,868 |

The realizations are precisely
\[
A_t\uplus F_0,\qquad B_t\uplus F_0,\qquad
\{J,cJ\}\uplus H.
\]
The pair is reduced, sum-free, and \(t\) is unprotected. The sole side realization contains neither \(xe\) nor \(ccc\).

Here the transfer \(J\leftrightarrow K\) gives the same realization. It therefore demonstrates why the repeated-member argument is necessary.

**PROVED by Theorem 5.1:** its mark cannot move to another presentation.

### 9.3 Formal isomorphism checks

**COMPUTER-ASSISTED.** The independent formal engine enumerated complete principal-ideal isomorphisms for 39 explicitly listed source families, of ranks three through nine. The largest source ideal had 3,560 elements.

It found 221 complete image assignments. Every one satisfied the stronger persistence statement of Lemma 4.1. These counts allow harmless duplication under global renaming of target colors.

There was no imposed target-color bound: colors were introduced at atoms; higher images were reconstructed from their exact lower-cover sets.

For the excluded pure-square control, eight assignments were enumerated and two violated the proposed persistence property, as expected.

These finite checks support the written normal-form argument; they do not replace its all-rank proof.

### 9.4 Bounded construction search

**COMPUTER-ASSISTED.** Six cyclic construction families were tested at seed indices \(0,\ldots,79\). Repeated anchors and duplicate presentations were discarded.

| Construction | Distinct presentations examined | Sum-free, unprotected (K)-configurations | With no marked-pair or cube side obstruction |
|---|---:|---:|---:|
| Rank 8, \(J=(51,69), K=40^3\) | 76 | 59 | 8 |
| Rank 9, \(J=(51,69), K=(25,27,31,37)\) | 76 | 39 | 5 |
| Rank 9, \(J=K=40^3\) | 25 | 14 | 0 |
| Rank 9, \(J=K=(31,40,49)\) | 59 | 41 | 5 |
| Rank 9, \(J=K=(35,35,50)\) | 50 | 31 | 1 |
| Rank 7, \(J=K=(51,69)\) | 24 | 24 | 0 |

This is a bounded construction search, not a census of ranks eight or nine. The negative cross-presentation conclusion for its valid configurations follows from the proof, not from a bounded search over other presentations.

### 9.5 Disposition of the suggested approaches

| Suggestion | Outcome |
|---|---|
| Other lower covers and capacity invariants | The complete 700-element cover audit gives no extra \(E\)-valued lower cover. The repeated-member invariant needed in the equal-group case is established by Lemma 4.1. |
| Symmetry \(J\leftrightarrow K\) | Works for \(J\ne K\), after checking side status and admissibility. \(J=K\) requires the separate argument. |
| Target side and inverse isomorphism | Decisive: inverse side-pair rigidity excludes the residual output \(C+U\), giving a unique completion. |
| Other presentations and small configurations | The theorem excludes mark-moving isomorphisms to arbitrary presentations for every (K)-configuration. Finite searches and examples were checked as above; all presentations were not enumerated. |
| Complete proof and weakest-step attacks | Supplied in Sections 2–8. |

## 10. Verification record and remaining status

The working-folder artifacts are:

| File | Purpose |
|---|---|
| `formal347.py` | Independent formal principal-ideal isomorphism enumeration |
| `formal347.json`, `formal347.log` | Persistence checks and pure-square negative control |
| `verify347.py` | Independent realization, signature, cover, and bounded-construction checks |
| `verification347.json`, `verification347.log` | Numerical results |
| `repeated_example347.json` | The displayed 1,868-element repeated-member example |

Both verification programs were rerun successfully. The final audit confirmed all stated counts and returned **FINAL AUDIT PASS** at **2026-12-23 12:56:24 JST**.

No network, Lean process, or subagent was used. Local prior work examined included ANS-345, the current general-interval paper and its branch-lifting and lifting appendices, and the lower-interval classification paper. No external prior-art search or global novelty claim is made.

**Final mathematical status:** (K), (TW′), and Conjecture 9.39 have written proofs in every rank, relative to the established dependencies listed in Section 1. No conjectural step remains in this derivation; independent refereeing of the new proof remains outstanding.