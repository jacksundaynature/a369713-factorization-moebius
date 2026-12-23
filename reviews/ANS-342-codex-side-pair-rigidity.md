# REQ-342: Literal exposure, partial side-pair rigidity, and the remaining exception

**PROVED:** A marked pair packing into a side realization can be made a literal member **before lifting**, while preserving side status and any doubled-pair packing.

**PROVED:** A literal pair whose image has distinct endpoints remains literal under a branch lift if two copies of that pair pack into the branch.

**PROVED:** These facts give an all-rank partial rigidity theorem and a direct proof of mark rigidity for the 432-element rank-seven example of ANS-341. The latter proof does not invoke Theorem 9.61.

**CONJECTURAL / UNRESOLVED:** The unrestricted assertions in Tasks 1–2 remain unproved. The first remaining literalness case is an isolated target triple \(CXX\), rather than \(CCX\). The equal-lower-cover argument does not apply when the competing family \(\{XX,CX\}\) is absent.

No counterexample to side-pair rigidity, (TW′), or Conjecture 9.39 is asserted.

Throughout, the results labelled **PROVED** use the established results allowed in the request, including the branch normal-form exception discussed in its remark (b).

Write
\[
A=\{ccc,xe\},\qquad B=\{cc,cxe\},\qquad
k=\langle cc\rangle,\qquad m=\langle xe\rangle,
\]
where \(x+e=2c\). The core is unprotected, and all presentations are reduced and sum-free. A realization is **side** if neither \(A\) nor \(B\) packs into it.

Suppose, when considering a mark-moving isomorphism, that target names are chosen so that
\[
\beta(m)=\langle CX\rangle,\qquad X+E=2C.
\]
The actual target mark is \(\langle XE\rangle\).

**PROVED — Lemma 1: exposing the marked pair before BL.**

If \(xe\) packs into a side realization \(R\), there is a side realization \(R^*\) containing \(xe\) as a literal member.

If \(\{xe,xe\}\preceq R\), the construction also preserves that packing.

**Proof.** There is nothing to do if \(xe\) is already literal. Otherwise select
\[
G=xe\uplus U\in R,\qquad U\ne\varnothing.
\]
By U2, \(2c\in y\). Choose a literal member \(J\in R\) of sum \(2c\). Since \(s(G)>2c\), these are different members. Replace
\[
\{xe\uplus U,J\}
\quad\longmapsto\quad
\{xe,J\uplus U\}.                                      \tag{1}
\]
Content and the multiset of member sums are unchanged, so the result is a realization.

It remains to prove that it is side. Use the literal-member property for \(A\) and \(B\).

A newly occurring \(A\) would require a new literal cube. The only possible new cube is
\[
J\uplus U=ccc.
\]
Since \(s(J)=2c\), this forces \(J=cc\), \(U=c\), and \(G=cxe\). But then \(B\preceq R\), contradicting side status. An unchanged cube cannot create \(A\), because it already packed together with the original \(xe\subseteq G\).

A newly occurring \(B\) would require the new member \(J\uplus U\) to equal \(cxe\); neither new member is a square. Its subgroup \(J\), of sum \(2c\), must then be \(xe\). Thus \(U=c\) and the old member \(G\) was already \(cxe\). Any accompanying literal \(cc\) would again put \(B\) in the old realization.

Hence the new realization is side.

For doubled packing, retain all unselected copies of \(xe\) in the unchanged members and in \(U\). If \(J=xe\), the exchange merely interchanges the two displayed members. Thus doubled packing survives. ∎

Now apply ANS-341, Lemmas 2.1–2.2. Foreign moved small cores can be eliminated, and every member containing \(xe\) remains unchanged. Consequently:

> **PROVED:** Every side witness for the marked pair can be replaced by a \(\beta\)-admissible side realization having literal member \(xe\). A doubled marked-pair witness can retain both properties.

This strengthens the starting statement in ANS-341: the source member need not remain merely some \(G\supseteq xe\).

**PROVED — Lemma 2: a doubled pair prevents loss of literalness.**

Let
\[
\gamma:\downarrow R\longrightarrow\downarrow R'
\]
be a branch lift. Suppose \(p\) is a literal pair member of \(R\),
\[
\{p,p\}\preceq R,
\]
and \(\gamma\langle p\rangle=\langle p'\rangle\), where \(p'\) has distinct endpoints. Then \(p'\) is a literal member of \(R'\).

**Proof.** The family \(\{p,p\}\) has a three-element-chain principal poset. Its image, over the distinct-entry atom \(p'\), must be \(\{p',p'\}\). The other rank-two family with a chain principal poset is a pure cube, whose atom is a square.

For completeness, apply the established normal-form description to the literal pair member.

Normalization retains existing pair members. Between normal forms, gluings preserve pair members. The additional automorphisms of the nine exceptional components also preserve literal-pair membership: components without a pair member are irrelevant; in the one-atom components the pair atom is fixed; and in
\[
\{aab,aa\},\qquad \{aab,ab\},
\]
the literal pair atom is distinguished from the other atom by admitting a doubled-pair state.

Thus \(p'\) is literal in \(N(R')\). Undoing a power normalization cannot remove this pair, because the pair created by that normalization is a square. The remaining possibility is undoing an isolated
\[
\{aa,ab\}\longleftrightarrow\{aab\}.
\]
Since \(p'\) is distinct-entry, it would be \(ab\). But an isolated \(aab\) member permits only one copy of \(ab\) in the entire branch. This contradicts \(\{p',p'\}\preceq R'\). ∎

The normal-form cases relevant to this lemma are therefore:

| Possible source of loss of a literal pair | Disposition |
|---|---|
| Power normalization producing a square pair | Excluded when the image pair has distinct endpoints |
| Additional automorphisms of normal-form components | Preserve literal-pair membership |
| Isolated \(aab\) normalization | Remains possible for a single pair; excluded by doubled packing |

In particular, a doubled marked-pair side witness supplies literal \(CX\) after lifting.

**PROVED — The proposed \(CCX\) exclusion is correct.**

The argument in REQ-342, lines 11–13, works as stated.

If \(CCX\in M'\), then
\[
\langle CCX\rangle,\qquad q'\{CC,CX\}
\]
are distinct elements with lower-cover set
\[
\{\langle CC\rangle,\langle CX\rangle\}.
\]
The second exists in the large core branch.

Their inverse images would be distinct elements with lower-cover set \(\{k,m\}\). Theorem 3.5 would require the corresponding pair atoms to be \(aa,ab\), sharing an endpoint. The pairs \(cc\) and \(xe\) are disjoint. This is impossible.

Thus
\[
\boxed{\beta(m)=\langle CX\rangle\ \Longrightarrow\ CCX\notin M'.} \tag{2}
\]

The same reasoning in the inverse direction excludes a source \(ccx\) or \(cce\) corresponding to the proposed preimage of the target mark.

**PROVED — Lemma 3: output transfer forces a joint side witness.**

Suppose \(\beta(m)=\langle CX\rangle\) and
\[
C+X\in y'.
\]
Then \(P\) has a side realization into which
\[
\{cc,xe\}
\]
packs.

**Proof.** Choose a \(\beta\)-admissible large-core realization. Such a realization exists: start with \(B\uplus F_0\) and eliminate foreign moved small cores. Their literal cubes and distinct-entry pair members must lie in \(F_0\), so the elimination preserves \(B\).

Its BL lift is
\[
T'=B'\uplus F_0',\qquad B'=\{CC,CXE\}.
\]
The two core groups are literal by U2.

The output \(C+X\) equals neither \(2C\) nor \(3C\). The latter equality would give \(X=2C\), contrary to sum-freeness because \(CC\in M'\). Hence some residual literal member \(J\in F_0'\) has sum \(C+X\).

This member is not \(CX\). Indeed, a residual \(CX\) would give
\[
E'(\beta_\Delta m,0')=E'(0,z'),
\]
and equivariance would yield a forbidden marked-versus-residual coincidence in \(P\), excluded by ANS-341, Section 3.1.

Sum-freeness now implies that \(J\) contains neither \(C\) nor \(X\): removing such an occurrence would leave a subgroup summing to the other input value, forcing \(J=CX\).

Apply the admissibility-preserving transfer of ANS-340:
\[
\{CXE,J\}\longmapsto\{CX,EJ\}.
\]
It produces an inverse-admissible realization
\[
H'=\{CC,CX,EJ\}\uplus(F_0'-\{J\}).                    \tag{3}
\]

This realization is side:

- A residual group cannot properly contain \(CC\), by U2; hence it cannot contain \(CCC\).
- A residual group cannot contain \(XE\), by U3; hence it cannot contain \(CXE\).
- The new group \(EJ\) contains neither \(C\) nor \(X\).

Therefore neither \(A'\) nor \(B'\) packs into \(H'\).

Inverse BL gives an admissible source realization \(H\). It is side: admissibility excludes \(A\), while \(B\preceq H\) would force \(B'\preceq H'\).

On the large core branch, the family \(\{cc,xe\}\) lifts to \(\{CC,CX\}\). Compatibility of BL restrictions therefore gives
\[
\{cc,xe\}\preceq H.
\]
∎

This argument does **not** claim that those two source pairs are literal members of \(H\). It avoids that unresolved assertion.

**PROVED — Partial side-pair rigidity theorem.**

Assume:

1. some side realization admits \(\{xe,xe\}\);
2. no side realization admits \(\{cc,xe\}\).

Then every presentation isomorphism preserves the mark of \(t\).

**Proof.** Suppose the mark moves. Lemma 1 and foreign-core elimination give an admissible side realization with literal \(xe\) and doubled marked-pair packing. Lemma 2 makes its image \(CX\) literal. Hence \(C+X\in y'\).

Lemma 3 then produces a source side realization admitting \(\{cc,xe\}\), contradicting condition 2. ∎

There is no restriction here on the multiplicity of \(2c\) in \(y\).

**PROVED — Application to the rank-seven example.**

Use the notation
\[
c=1000,\quad x=900,\quad e=1100,\quad
u=2500,\quad v=2400,\quad a=7251,\quad b=7151,
\]
and
\[
W=c^5x^2e^2uvab,\qquad
y=(2000,3000,3400,3500,8151,8251).
\]
Put
\[
F=\{cu,cv\},\quad G=\{xu,ev\},\quad
H=\{xa,eb\},\quad J=\{ca,cb\}.
\]

The complete realization list is
\[
\begin{array}{ll}
A\uplus F\uplus H,&B\uplus F\uplus H,\\
A\uplus G\uplus J,&B\uplus G\uplus J,\\
S_+=\{cxe,xe\}\uplus F\uplus J,&
S_-=\{ccc,cc\}\uplus G\uplus H.
\end{array}                                                   \tag{4}
\]

Here is a direct completeness argument. Outputs ending in \(51\) must use \(a\) or \(b\), and must be pairs; they give exactly \(H\) or \(J\). The outputs \(3400,3500\) give exactly \(F\) or \(G\): four inputs are too large, and triples of the smaller inputs have sum below \(3400\). Output \(2000\) is \(cc\) or \(xe\), while output \(3000\) is \(ccc\) or \(cxe\). Matching input multiplicities gives precisely (4).

The presentation is reduced and sum-free. U1 follows from the member sizes. For U2, the distinguished \(3000\) cannot enter another output: the small required attachments are unavailable, and either large output must contain \(a\) or \(b\), making such an attachment too large. Thus \(3000\) is fixed. The same argument fixes \(2000\), using the absence of residual subset sums \(1400,1500\). The residual realizations are \(F\uplus H\) and \(G\uplus J\), proving U3.

The only side realizations are \(S_+\) and \(S_-\). In \(S_+\), \(xe\) is literal and another copy packs inside \(cxe\), but \(cc\) does not pack. In \(S_-\), \(xe\) does not pack. Consequently,
\[
\{xe,xe\}\preceq S_+,
\qquad
\{cc,xe\}\npreceq R
\quad\text{for every side }R.
\]
The partial theorem applies.

> **PROVED:** The rank-seven example is mark-rigid across all reduced sum-free presentations.

This agrees with Theorem 9.61 and replaces ANS-341’s unresolved status for this particular example.

**PROVED — Tasks 1 and 2 are dual under BL.**

The unrestricted marked-side assertion and the unrestricted nonmark-side exclusion are equivalent.

For example, suppose a nonmark outer pair \(b\) packs into a source side realization and \(\beta(b)=m'\). The established elimination argument preserves this pair packing and gives an admissible side realization. Its BL lift is side and admits the actual target marked pair. Applying the marked-side assertion in \(P'\) to \(\beta^{-1}\) would exclude \(\beta\), because \(\beta^{-1}(m')=b\ne m\).

Conversely, a marked-side witness transported by a mark-moving \(\beta\) becomes a nonmark-side witness in \(P'\); the nonmark-side exclusion applied to \(\beta^{-1}\) gives the marked-side assertion.

Thus Task 2 requires no separate general theorem once Task 1 is proved. At present, both unrestricted statements remain unresolved.

**The first remaining gap: isolated \(CXX\).**

After Lemma 1, the source marked pair can be literal. For a single copy, however, the target normal-form exception can still absorb its image into
\[
CXX.
\]
Unlike the \(CCX\) case, the family \(\{XX,CX\}\) need not exist. There may be no second element with the same lower covers to pull back.

A concrete example is
\[
W'=(4,6^3,7^2,8^2),\qquad y'=(12,18,22),
\]
with
\[
(C,X,E)=(6,8,4).
\]
Its three realizations are
\[
\{666,48,778\},\qquad
\{66,468,778\},\qquad
R'=\{477,66,688\}.                                      \tag{5}
\]
The last is side and contains \(CXX=688\).

This is a reduced, sum-free, unprotected presentation. Its residual realization is \(778\); its residual pairs have sums \(14,15\), so U3 holds. In the upper interval, neither distinguished output \(12\) nor \(18\) can attach to reach \(22\), proving U2. U1 follows from the displayed members.

But
\[
\{88,68\}\notin D',
\]
because it requires three occurrences of \(8\), while \(W'\) has only two. Thus the competing element needed for the twin argument is absent. Also,
\[
C+X=14\notin y',
\]
so packing \(CX\) into this literal triple does not supply the output needed for transfer.

**COMPUTER-ASSISTED:** This interval has 62 elements and 72 families. It is the smallest such missing-competitor example found in the supplied rank-five catalogue.

Rank five is the smallest possible rank for this \(CXX\) configuration. In rank four the residual realization is one pair, so, after using \(CXX\), the remaining inputs are \(C,C,E,z\) and must form two pairs. One must have sum \(3C\). A pair \(Cz\) would require the forbidden input \(z=2C\); a pair \(Ez\) would require the forbidden input \(z=C+X\); the other possibilities do not sum to \(3C\).

Example (5) is **not** a counterexample to Task 2: no global mark-moving isomorphism is supplied. It proves that U1–U3 alone do not exclude this target shape.

There is also a concrete warning against treating agreement of the two branches on their overlap as sufficient.

Take
\[
W=(6,15^3,20^2,24,25^2),\quad y=(30,40,45,50),
\]
with core \((15,6,24)\), and side realization
\[
R=\{6\,24,\ 15\,15\,20,\ 15\,25,\ 20\,25\}.
\]
Both \(\downarrow R\) and \(\downarrow R'\), for \(R'\) in (5), are Boolean lattices of rank five. The atom correspondence
\[
\begin{array}{c|c}
15\,15&66\\
6\,24&68\\
15\,20&88\\
15\,25&47\\
20\,25&77
\end{array}
\]
induces a branch isomorphism agreeing with the proposed core map on the branch overlap. It sends the literal marked pair \(6\,24\) inside \(688\).

**COMPUTER-ASSISTED:** The ambient intervals have 89 and 62 elements, so this branch map cannot extend globally. An explicit ambient cross-order comparison also fails. Among the tested rank-five configurations, there were 504 such branch maps, and none preserved the entire induced order on the union of the core and side-branch images.

Therefore the missing assertion must use additional global compatibility. The local normal-form exception and overlap agreement do not prove literalness.

**The separate multiplicity obstacle.**

Even successful inverse literalness would not, by itself, settle the requested multiplicity argument.

The smallest marked-side example in the supplied rank-five catalogue is
\[
W=(6^3,8,9^3,10),\qquad y=(18,18,27),
\]
with core \((9,8,10)\). Its side realization is
\[
\{6^3\,9,\ 8\,10,\ 9\,9\}.
\]
It already has both \(cc\) and \(xe\) as literal members. Their equal sums cause no contradiction because \(2c=18\) occurs twice in \(y\). The residual cube \(6^3\), also of sum \(18\), has been absorbed into the class \(6^3\,9\) of sum \(27\).

This 46-element example is outside the new partial theorem: the marked pair packs only once, and a joint side witness already exists. It illustrates why retaining two literal pairs does not automatically retain all the old residual outputs of sum \(2c\).

**General residual coordinates and mixed fibres remain unresolved.**

The earlier residual-coordinate obstruction persists. For
\[
W=(6,8,9^2,10^3,11,12),\qquad y=(17,18,20,30),
\]
with core \((10,9,11)\),
\[
\{9\,11,\ 8\,9,\ 6\,12\}
\approx
\{6\,11,\ 8\,12,\ 9\,9\}.
\]
The right-hand family packs into the side realization
\[
\{6\,11,\ 8\,10\,12,\ 9\,9,\ 10\,10\},
\]
although the marked pair \(9\,11\) does not pack into that realization. Lemma 1 therefore cannot be applied directly to this witness for \(E(m,z)\).

The rank-three \(m\)–\(k\) trade in the rank-seven example is compatible with its mark rigidity. The argument above settles that presentation; it does not classify or exclude every higher-rank realization of an \(m\)–\(k\) trade. No general proof of (M), (9), or (TW′) follows.

**COMPUTER-ASSISTED — Verification record.**

All programs and outputs were written only in the assigned working folder. The checks reuse the earlier independent family engines as read-only imports; catalogue orbit fields were not used.

| Geometry and exposure check | Rank five | Rank six |
|---|---:|---:|
| Supplied unprotected pointed rows | 235 | 18,729 |
| Side-realization instances | 289 | 53,127 |
| Instances admitting the marked pair | 42 | 9,792 |
| Instances already having literal marked pair | 24 | 5,483 |
| Exposure exchanges checked | 21 | 4,602 |
| Failures | 0 | 0 |

The exposure checks also verified preservation of doubled marked-pair packing.

| Isomorphism check | Complete supplied rank five | Rank-six sample |
|---|---:|---:|
| Presentations | 224 | 194 |
| Unprotected points in those presentations | 235 | 242 |
| Isomorphisms | 16,214 | 27,297 |
| Mark-moving pointed cases | 9,440 | 13,141 |
| \(CCX\) exclusions checked | 9,440 | 13,141 |
| Doubled-literal retention checks | 315 | 162 |
| Failures | 0 | 0 |

The rank-six sample selects every 97th supplied unprotected row, builds the resulting 194 presentations, and then checks all unprotected cores and all automorphisms of those presentations. It is not a complete rank-six cross-presentation search.

The output-transfer construction was checked in 196 instances satisfying 187 output-dichotomy premises. Two independent engines agreed on all 432 elements, 540 families, and six realizations of the rank-seven example. Its 64 automorphisms preserve the mark and pass the doubled-literal checks.

The principal artifacts are:

| Files | Purpose |
|---|---|
| `probe342.py`, `probe5.json`, `probe6.json` | Complete supplied side geometry |
| `expose342.py`, `expose5.json`, `expose6.json` | Marked-pair exposure |
| `check342.py`, `checks5.json`, `checks6.json` | Isomorphism and literalness checks |
| `named342.py`, `named.json` | Output transfer and named examples |
| `local342.py`, `local.json` | Nonextendable local branch maps |
| `verify342.py`, `verification.json` | Coverage audit and independent verification |

Final verification returned **PASS**. The observed verification time was **2026-12-23 11:53:47 JST**.

No network search or Lean process was used. No novelty claim is made.

The unrestricted proof stops at excluding the isolated \(CXX\) absorption under a **global** mark-moving isomorphism. The source exposure step is repaired, the doubled-pair case yields the partial theorem above, and the rank-seven test example is now proved rigid directly.