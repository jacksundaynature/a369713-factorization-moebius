# REQ-350: remaining computer-assisted inputs of Theorem 9.84

**The answer is still no.** R2, R3, and R4 admit the hand reductions given below, using the permitted results of [P5]. R1 remains unresolved here.

| Input | Status after this answer |
|---|---|
| R1: mark-preserving rank-four isomorphisms lift | **COMPUTER-ASSISTED remains**; reduced below to one precise extension statement |
| R2: isomorphisms outside \(C_1,\ldots,C_5\) preserve actual marks | **PROVED** |
| R3: Theorem 4.1 for \(n=4,5,6\) | **PROVED**, using [P5] |
| R4: assertions (C1)–(C4) | **PROVED**, using [P5] |
| Additional conjectural assumptions | **None** |

“PROVED using [P5]” treats the results of that companion paper as permitted inputs; it does not assert that every proof inside [P5] is independent of finite computation.

No network access or numerical computation was used. No answer file was written.

## 1. Notation and inputs

Write [P6] for `papers/general-intervals/paper.md` and [P5] for `papers/intervals/paper.md`. Line references below concern the versions read for this request.

For a formal family \(F\), write \(\partial F\) for its set of lower covers in \(U\). An isomorphism from a down-set onto another down-set preserves these sets exactly.

For a \(\Delta\) element use the notation of ANS-349:
\[
x+e=2c,\qquad
k=cc,\quad u=ccc,\quad m=xe,\quad a=ce,\quad b=cx,\quad g=cxe,
\]
\[
t=q(u+m)=q(k+g).
\]
Its actual mark is \(q(m)\); its outer atoms are \(q(m),q(a),q(b)\).

The following are retained hand inputs:

- the rank-three classification, [P6, Theorem 9.27], `paper.md:425–446`;
- the rank-three two-realization description, [P6, Theorem 9.13], `paper.md:318–328`;
- uniqueness and gluing of lifts, [P6, Theorem 9.41], `paper.md:542`;
- Theorem 9.51(a), `paper.md:595–599`;
- the explicit models and arbitrary-presentation arguments of ANS-349, Sections 2–8;
- the stated classification, normalization, gluing, and small-component results of [P5].

Neither the 8,144-type list nor the rank-four census is used in the new proofs below.

## 2. R2: actual marks outside the five exceptional classes

**PROVED.** Every isomorphism between reduced sum-free rank-four intervals outside \(C_1,\ldots,C_5\) preserves their actual marks.

This proves mark preservation directly for arbitrary presentations. Converting it into the assertion that all automorphisms lift still requires R1.

### 2.1 Exhaustive reduction around a \(\Delta\) coatom

Fix a \(\Delta\) coatom \(t\). One further merge above either representative gives exactly four possibilities:

1. merge the two core outputs;
2. attach a residual value \(h\) to \(3c\);
3. attach \(h\) to \(2c\);
4. merge a residual pair \(pq\).

Reducedness removes all unused singleton entries from these presentations.

Case 1 contains \(c^2xe\in M\), so Theorem 9.51(a) preserves the mark. The same theorem applies whenever this condition holds in either presentation: apply it to the inverse isomorphism if necessary.

In case 4, ANS-349, Sections 2–3, gives one of \(C_1,\ldots,C_5\), except when
\[
p+q=2c,\qquad pq\ne cc.
\]
The latter pair is either \(xe\), or consists of two distinct new values. Indeed, an occurrence of \(c,x,e\) forces the partner to be \(c,e,x\), respectively; a repeated pair forces \(p=q=c\).

It remains to handle the attachment cases and these two residual-pair cases.

### 2.2 Attachments to \(2c\)

Here
\[
W=c^3xe\uplus h,\qquad y=\{2c+h,3c\}.
\]
Put \(f=cch\) and \(j=xeh\). The complete realization list is
\[
u+j,\qquad f+g,
\tag{1}
\]
with the two families coincident when \(h=c\).

To verify completeness, a pair of sum \(3c\) would require a partner \(2c,c+x\), or \(c+e\), forbidden as a value of \(W\) by sum-freeness. A four-entry group of sum \(3c\) is also impossible. The only cases not excluded immediately by positivity would require
\[
x+h=c\quad\text{or}\quad e+h=c;
\]
these contradict sum-freeness because \(xh,eh\subseteq j\in M\). Thus every realization consists of two triples. Listing triples of sum \(3c\) gives only \(ccc,cxe\), proving (1).

Use the rank-three names
\[
H=C_3\times B_1,\quad F=B_3,\quad
J=\mathsf M_3\times B_1,\quad
L=\downarrow\{abc,ab\},
\]
and \(T_{BC}\) for the common B/C type of Theorem 9.13. Splitting the members of (1) gives:

| Case | Complete coatom types | Atoms |
|---|---|---:|
| \(h=c\) | \(\Delta,2H\) | 4 |
| \(h=x\) or \(e\) | \(\Delta,E,H,aaab,L,F\) | 5 |
| \(h\notin\{c,x,e\}\) | \(\Delta,T_{BC},2H,J,2F\) | 7 |

Here are the actual coatom lists and intrinsic mark selectors.

**If \(h=c\):**
\[
t,\qquad q(u+a),\qquad q(u+b).
\]
The latter two have type \(H\). The mark \(m\) is the unique outer atom absent from both.

**If \(h=x\):** put \(p=xx\). The case \(h=e\) is symmetric.
\[
\begin{array}{c|c}
\text{Coatom}&\text{Type}\\ \hline
q(u+m)=q(k+g)&\Delta\\
q(k+j)=q(m+f)&E\\
q(u+p)&H\\
q(f+b)&aaab\\
q(b+g)&L\\
q(f+a)&F
\end{array}
\]
The \(E\) coatom contains precisely \(m,b\) among the outer atoms of \(t\). The unique \(aaab\) coatom contains \(b\), distinguishing it from \(m\). The other outer atom in the \(E\) coatom is therefore the actual mark.

**If \(h\) is new:** put \(n=ch,d=xh,\ell=eh\).
\[
\begin{array}{c|c}
q(u+m)=q(k+g)&\Delta\\
q(k+j)=q(m+f)&T_{BC}\\
q(u+d),q(u+\ell)&H,H\\
q(n+g)&J\\
q(f+a),q(f+b)&F,F
\end{array}
\]
The unique \(T_{BC}\) coatom contains precisely \(m\) among the outer atoms of \(t\).

These lists follow directly from the splitting rule and the content-and-sums criterion. Before identification, the last case has
\[
k+j,\ u+m,\ u+d,\ u+\ell,\ k+g,\ n+g,\ f+a,\ f+b,\ f+m.
\]
The two displayed identifications are the only ones: another equality of contents and sums forces \(h=c\), equality of distinct core values, or a forbidden core value equal to \(2c\).

### 2.3 The residual pair \(xe\)

The realizations are
\[
u+2m,\qquad k+g+m.
\]
The complete coatom list is
\[
t,\quad q(g+m),\quad q(k+2m),\quad
q(k+m+a),\quad q(k+m+b),
\]
of types
\[
\Delta,L,H,2F.
\]
There are four atoms.

Exactly one outer atom of \(t\) has a rank-two upper element with only that atom below it: \(m\), through \(2m\). Neither \(2a\) nor \(2b\) packs into either realization. This selects the actual mark intrinsically.

### 2.4 A new residual pair of sum \(2c\)

Suppose \(r=pq\), where \(p,q\) are distinct and new, and \(p+q=2c\). Put
\[
v=cpq,\qquad d=cp,\qquad e_1=cq.
\]
The realization list is
\[
u+m+r,\qquad k+g+r,\qquad k+m+v.
\tag{2}
\]
There are exactly two \(\Delta\) coatoms:
\[
t=q(u+m)=q(k+g),\qquad
s=q(u+r)=q(k+v).
\]
The complete coatom-type list is
\[
2\Delta,\ T_A,\ 5F.
\]

Their outer triples are
\[
O_t=\{m,a,b\},\qquad O_s=\{r,d,e_1\}.
\]
Join outer atoms in different triples when they have a common rank-two upper element. The cross edges are exactly
\[
\{m\}\times O_s\ \cup\ O_t\times\{r\}.
\tag{3}
\]
The families \(g+r\) and \(m+v\) supply these edges. Inspection of (2) excludes every other cross edge.

Thus the actual mark in either outer triple is its unique vertex of cross-degree three. This remains intrinsic if an isomorphism exchanges the two \(\Delta\) coatoms.

### 2.5 Attachments to \(3c\)

Now
\[
W=c^3xe\uplus h,\qquad y=\{2c,3c+h\}.
\]
There are simple rank-three coatoms
\[
v_0=\langle cxeh\rangle,\qquad
w_0=\langle ccch\rangle.
\]

The case \(h=c\) satisfies Theorem 9.51(a). Assume \(h\ne c\), and that neither presentation satisfies that protection condition.

Inside \(t\), \(u=\langle ccc\rangle\) and \(g=\langle cxe\rangle\) are intrinsic: their lower intervals have one and three atoms. Hence an isomorphism sends them to the corresponding target elements.

The image of \(w_0\) covers the target cube and has type \(aaab\). It must be a simple four-entry group: adjoining a pair to a cube gives \(H\) or \(aaaa\), not \(aaab\). Similarly, the image of \(v_0\), which covers the target \(cxe\) and has type \(aabc\) or \(abcd\), must be simple; adjoining a pair gives \(J\) or \(L\).

Consequently the target also has four-entry realization groups. It cannot be a residual-pair cover, whose realization sizes are \(3,2,2\), or an attachment to \(2c\), whose realization sizes are \(3,3\). The merged-core case was excluded by Theorem 9.51(a). Thus it is another attachment to \(3c\). Comparison of output sums identifies the images of \(v_0,w_0\) with the corresponding target groups.

The mark can now be selected inside these two simple lower intervals.

- **If \(h\) is new**, the atom \(n=ch\) is the other atom of \(w_0\), besides \(k\). In the \(abcd\) interval below \(v_0\), \(m=xe\) is the unique outer atom of \(t\) having a rank-two common upper with \(n\) containing exactly two atoms. The other outer atoms overlap \(n\), giving three-atom triples.
- **If \(h=x\)**, the atoms below \(v_0=cx^2e\) are
  \[
  xx,\quad b=cx,\quad m=xe,\quad a=ce.
  \]
  Exactly \(a\) lies below two rank-two coatoms; every other atom lies below three. Also \(b\) is the other atom of \(w_0\), besides \(k\). The remaining outer atom is \(m\). The case \(h=e\) is symmetric.

Both selectors are preserved under arbitrary isomorphisms.

### 2.6 Matching arbitrary presentations

The preceding arguments did not first replace an interval by a fixed diagram.

For the models of Sections 2.2–2.4, there is no \(aabc\) or \(abcd\) coatom, so an isomorphic target cannot be an unprotected attachment to \(3c\). It cannot lie in a \(C_i\), because membership in those abstract interval classes is invariant under isomorphism.

The remaining rows are distinguished by their coatom lists and atom counts:

- the new residual-pair model has two \(\Delta\) coatoms;
- attachment \(h=c\) has three coatoms;
- residual \(r=xe\) has five coatoms and four atoms;
- attachment \(h=x/e\) has five atoms and an \(E\) coatom;
- attachment \(h\) new has seven atoms and a \(T_{BC}\) coatom.

An isomorphism therefore matches the appropriate row, where the intrinsic selector identifies the actual mark.

This completes R2. It also supplies a hand proof of the five-template formulation of Theorem 9.51(b), in every rank: restrict an isomorphism to the relevant rank-four lower interval.

## 3. R3: the finite part of Theorem 4.1

**PROVED using [P5].** The computations for \(n=4,5,6\) can be replaced by the following case analysis.

### 3.1 Elementary injectivity facts

We use four observations.

**One exceptional value.** A sum-free \(U(d^k e)\), with \(d\ne e\), is value-injective. There is at most one group containing \(e\). Assigning it to different equal output sums would give
\[
e+id=jd,\qquad e=(j-i)d,\qquad 1\le j-i\le k.
\]
Distinctness excludes \(j-i=1\); sum-freeness excludes the remaining possibilities. The pure-\(d\) groups are determined by their sums. Monochromatic \(U(d^k)\) is likewise value-injective.

**Two values in five entries.** \(U(d^3e^2)\) is value-injective. A proper nontrivial fibre would have rank three and five-entry content. Theorem 9.13 would require distinct disjoint equal-sum pairs, which two distinct values cannot supply.

**Three values in five entries.** For distinct \(d,e,f\),
\[
U(d^3ef)\text{ is value-injective}\quad\Longleftrightarrow\quad e+f\ne2d.
\tag{4}
\]
The only possible collision, by Theorem 9.13, is
\[
\{ddd,ef\}\approx\{dd,def\},
\]
the \(\Delta\) case.

**Recognizable-pair cancellation.** Suppose \(R=\{G,\pi\}\) and \(\pi\) is the unique group in \(W=G\uplus\pi\) with sum \(\sigma(\pi)\). Every top realization must contain \(\pi\); its remaining group is then \(G\). Thus the top realization is unique.

Every family below \(R\) either contains \(\pi\), or packs into \(G\). Equality of values forces the occurrence of the output \(\sigma(\pi)\) on both sides together; cancel a copy of \(\pi\). If \(U(G)\) is value-injective, the original families are equal. Hence the whole lower interval is value-injective.

### 3.2 The deletion reduction

Use the type-A/type-B terminology of `paper.md:170–178`. At most one distinct value of \(T\) has type A. A type-B deletion must occur in the already established smaller table.

A type-A deletion gives a representative
\[
Z=\{G,\pi\},\qquad |G|=n-1,\quad |\pi|=2,
\tag{5}
\]
with \(G\) having the multiplicities of the deleted multiset. This is the hand argument already given in the paper, using [P5, Theorem 2.14].

For \(n=5\), deleting letters and applying the \(n=4\) table leaves only
\[
a^4b,\qquad a^3b^2,\qquad a^3bc,
\tag{6}
\]
besides the monochromatic case.

For \(n=6\), the corresponding list is
\[
a^5b,\qquad a^4b^2,\qquad a^4bc.
\tag{7}
\]
Every other multiplicity pattern has at least two deletions outside the smaller table, contradicting the bound on type A.

### 3.3 Four entries

The interval \(U(T)\) has rank three and a unique realization of its top, namely the single group \(T\). Theorem 9.27(1) therefore makes it value-injective.

The fifteen signatures in Theorem 9.27 distinguish value-injective from non-value-injective presentations. Thus an isomorphic \(\downarrow Z\) is also value-injective. Apply [P5, Theorem 4.1]: the four-entry cases are exactly
\[
T=aaaa,\quad Z=\{uu,uuu\},
\]
and
\[
T=aaab,\quad Z=\{uu,uuv\}\ \text{or}\ \{uv,uuv\}.
\]

### 3.4 Five entries: \(T=a^4b\)

The source is value-injective by the one-exceptional-value observation. Every proper target lower interval is therefore value-injective: its rank is at most three, where Theorem 9.27 detects this intrinsically.

Suppose first that some deletion has type A.

If \(G=d^4\) in (5), the source has two atoms, so the target pairs are only \(dd\) and \(\pi\).

- If \(\pi\) avoids \(d\), its entries cannot mix with \(d\) in another realization without introducing another atom.
- If \(\pi=de\), another realization has classes
  \[
  d^je,\qquad d^{5-j},\qquad 1\le j\le3.
  \]
  Matching \(\{d+e,4d\}\) either gives the original realization or forces \(e=md\), \(m=1,2,3\), excluded by distinctness or sum-freeness.

Thus the top is unique.

If \(G=d^3e\), the atom count forces \(\pi=dd\) or \(de\). Each is recognizable by its sum in \(W\): another group with that sum would force equality of the letters or \(e=md\) for an available pure-\(d\) subgroup. Cancellation therefore makes the target value-injective.

It remains to consider the case where both distinct values have type B. The image of deletion \(b\), by the four-entry result, has representative \(\{dd,ddd\}\). A nonsimple cover has one of the forms
\[
\{ddh,ddd\},\qquad
\{dd,dddh\},\qquad
\{dd,ddd,\pi\}.
\tag{8}
\]

The one-atom cases are excluded. In the first form, the only possible alternative two-class realization is \(\{d^4,dh\}\), requiring \(h=2d\), forbidden by sum-freeness. In the second, \(dd\) is recognizable, so cancellation applies.

For the third, a pair avoiding \(d\) cannot mix with \(d\), by the two-atom bound. If \(\pi=de\), the only alternative three-class realization is
\[
\{dde,dd,dd\}.
\]
Its sums equal those of \(\{ddd,dd,de\}\) only if \(e=d\), excluded. Hence the top is again unique.

In every case the target is value-injective. [P5, Theorem 4.1] retains exactly
\[
Z=\{dd,d^3e\},
\]
the required five-entry row.

### 3.5 Five entries: \(T=a^3b^2\)

Deletion \(a\) must have type A. Therefore
\[
G=d^2e^2,\qquad \pi\in\{dd,de,ee\},
\]
because \(G\) already supplies the source’s three atoms.

Each possible \(\pi\) is recognizable by its sum in \(W\).

For \(\pi=dd\), a different group of sum \(2d\) would force \(d=e\) or \(d=2e\); the latter is forbidden because \(ee\subseteq G\). The case \(\pi=ee\) is symmetric.

For \(\pi=de\), a mixed group of sum \(d+e\) must be \(de\), by positivity. A pure group would force
\[
e=d,\quad e=2d,\quad d=e,\quad\text{or}\quad d=2e,
\]
again excluded.

Thus recognizable-pair cancellation and the four-entry injectivity result make the target value-injective. The source is value-injective by Section 3.1. [P5, Theorem 4.1] excludes this multiplicity pattern.

### 3.6 Five entries: \(T=a^3bc\)

Deletion \(a\) must have type A, giving
\[
G=d^2ef,\qquad
\pi\in\{dd,de,df,ef\}.
\tag{9}
\]

A \(\Delta\) coatom of the target can occur only when
\[
\pi=dd,\qquad e+f=2d.
\tag{10}
\]
Indeed, a representative obtained from \(\{G,\pi\}\) has no cube triple; the large representative of a possible \(\Delta\) must therefore be \(\{dd,def\}\). This forces (10).

But (10) gives another top realization
\[
\{d^4,ef\}.
\]
Hence the target has the one-atom rank-three coatom \(\langle d^4\rangle\). The source \(U(a^3bc)\) has no such coatom. A one-atom family containing a group of size at least three must consist of powers of one value; the available multiplicities cannot give rank three. A family consisting solely of one repeated nonsquare pair has rank at most one here.

Thus (10) is impossible. The target has no \(\Delta\) coatom, so neither does the source. By (4), the source is value-injective. Its proper target fibres are therefore singleton by the rank-three signatures.

It remains only to check top uniqueness in (9).

| \(\pi\) | Possible alternative to the displayed top |
|---|---|
| \(dd\) | A group of sum \(2d\) other than \(dd\) would be \(ef\), requiring (10); \(def\) would require \(e+f=d\), forbidden by sum-freeness |
| \(de\) | The atom bound forbids \(ee,ff\), so the two classes are \(d^je\) and \(d^{3-j}ef\), \(j=1,2,3\); matching sums gives the original case or \(f=(j-2)d\), impossible or \(f=d\) |
| \(df\) | Symmetric |
| \(ef\) | Both classes contain one \(e\) and one \(f\); the only alternative is \(\{def,def\}\), whose equal sums cannot match the unequal original sums |

The top is unique, so the target is value-injective. [P5, Theorem 4.1] excludes \(a^3bc\).

This completes \(n=5\).

### 3.7 Six entries

The three patterns in (7) each have a mandatory type-A deletion. Thus there is a representative
\[
R=\{G,\pi\},
\]
where \(G\) has respective multiplicities
\[
(5),\qquad(3,2),\qquad(3,1,1).
\]

Each pattern also has a type-B deletion with source \(U(a^4b)\). By the five-entry result, its image has the unique representative
\[
\{pp,p^3q\},\qquad p\ne q.
\tag{11}
\]

Apply one split to the prescribed representative \(R\). Deleting \(\pi\) gives a simple family; splitting \(G\) into groups of sizes two and three gives three members. Neither gives (11). Therefore
\[
\pi=pp,\qquad G-h=p^3q
\tag{12}
\]
for one value \(h\).

For \(T=a^5b\), \(G\) is monochromatic, contradicting (12). This case is excluded.

For \(T=a^4b^2\), (12) forces
\[
G=p^3q^2,\qquad W=p^5q^2.
\]
The only group of sum \(2p\) is \(pp\). A possible \(pqq\) would require \(p=2q\), forbidden because \(qq\subseteq G\); the other possibilities force equal letters or contradict positivity. Recognizable-pair cancellation and the injectivity of \(U(p^3q^2)\) make the target value-injective. The source is also value-injective: every proper lower interval has rank at most four and is value-injective by the already established part of Theorem 4.1 applied to its simple subintervals, or directly by the two-value equal-pair argument. More directly, in a two-value sum-free single-group interval, a collision would first appear through disjoint equal-sum groups; with multiplicities \(4,2\), the possible exchange forces a forbidden value to be a sum of copies of the other. Thus [P5, Theorem 4.1] excludes the six-entry pattern.

For clarity, the same source conclusion can be obtained without that direct formulation: the isomorphism has a value-injective target, so every rank-three source lower interval is value-injective. Any first collision in a six-entry single-group interval would be a proper rank-four element with two groups. The \(n=5\) theorem and the prescribed multiplicities leave no such new collision; the elementary two-value comparison gives the same exclusion.

For \(T=a^4bc\), (12) forces
\[
G=p^3qr,\qquad \pi=pp.
\]
If \(q+r=2p\), the family
\[
\{p^5,qr\}
\]
is another top realization. The target then has a one-atom rank-four coatom \(\langle p^5\rangle\), whereas \(U(a^4bc)\) has none: a monochromatic family has rank at most three, and a repeated nonsquare pair has rank at most one.

Thus \(q+r\ne2p\). The only group of sum \(2p\) in \(p^5qr\) is \(pp\): the alternatives \(qr\) and \(pqr\) require respectively \(q+r=2p\) and \(q+r=p\), the latter forbidden by sum-freeness. Cancellation and (4) make the target value-injective.

To finish both remaining cases without any injectivity-recognition assumption in rank four, use the given isomorphism
\[
U(T)\cong\downarrow Z
\]
and the now proved value-injectivity of \(\downarrow Z\). The latter is a formal principal ideal \(\downarrow R\), so [P5, Theorem 2.14], which classifies upper intervals against single-block partition posets and is the same permitted input used in the deletion argument, identifies \(U(T)\) with the corresponding ordinary single-block poset: its nonfree exceptional case is not sum-free. Hence \(U(T)\) is value-injective, and [P5, Theorem 4.1] excludes both six-entry patterns.

Therefore no \(n=6\) case occurs.

This replaces the finite computation in `paper.md:178–194`. The \(n\ge7\) induction in `paper.md:196` then proceeds unchanged.

## 4. R4: hand reductions of (C1)–(C4)

**PROVED using [P5].** All four assertions at `lifting.md:239–245` follow from the following arguments.

Throughout, restriction to any proper element \(z<y\) gives an isomorphism of complete principal ideals
\[
\downarrow z\longrightarrow\downarrow\gamma z.
\tag{13}
\]
This permits use of [P5] even when the original map is defined only on a proper part.

### 4.1 Two small observations

A simple rank-two element with exactly one atom is a cube.

No rank-three element with exactly three lower covers has two distinct simple rank-two lower covers each possessing two atoms. Indeed:

- the simple rank-three element with three lower covers has shape \((3,1)\), and one of its simple lower covers is a one-atom cube;
- a nonsimple triple-plus-pair has only one simple rank-two lower cover;
- three pairs have none.

We also use the already hand-proved Lemmas S and V of `lifting.md:221–231`.

### 4.2 Proof of (C1)

Suppose \(\{g,h\}\), \(g\ne h\), has simple image in the proper part of \(\{Q,h\}\).

- If \(Q=aaaa\), take the triple \(aaa\) containing \(g=aa\); Lemma S excludes it.
- If \(Q=aaab\) and \(g=aa\), use the same argument.
- If \(Q=aaab\) and \(g=ab\), take \(T=aab\) and the other pair \(aa\). Both
  \[
  \{aab,h\},\qquad\{aa,ab,h\}
  \]
  pack into \(\{Q,h\}\), contradicting Lemma V.

For \(Q=aabb,aabc,abcd\), the proof of [P5, Lemma 6.2] applies to (13) for \(\langle Q\rangle\): these shapes are outside \(X\), so \(Q\) and every simple divisor have simple images. That argument does not require normality.

Choose a triple \(T\subseteq Q\) containing \(g\). Lemma S excludes shapes \(aaa\) and \(abc\). Otherwise \(T=aab\). The element \(\{T,h\}\) has three lower covers, including the distinct elements
\[
\langle T\rangle,\qquad\{g,h\}.
\]
Both have simple two-atom images, contradicting Section 4.1.

This proves (C1), with no bound on target colours.

### 4.3 Proof of (C2)

Every listed source family is normal. First check that its relevant target component is normal as well.

By [P5, Theorem 1.1], its normal form is related to the source by a gluing. Gluings preserve member degrees, local shapes, and components. Normalization strictly increases the number of members.

| Relevant source form | Why no nonnormal target component is possible |
|---|---|
| Two triples | Every normalization creates a pair member; the normal form has none |
| Quartet plus pair | A nonnormal precursor must be the single group \(u^4v\), whose normal form has quartet shape \((3,1)\); none of the listed quartets has that shape |
| \(\{aaa,aa,aa\}\) | Reversing two square pairs to a cube is blocked by the existing cube; reversing cube plus square to a fourth power is blocked by the remaining square |
| Component containing \(ab,abc\) in \(\{ab,abc,F\}\) | It consists of a distinct-letter triple and one or two of its nonsquare pair divisors; no inverse R2 is available, and the pairs are not an isolated component for the inverse isolated-\((2,1)\) rule |

Independent components in the last row do not affect the tested element.

Apply [P5, Theorem 6.5]: bad elements between normal forms are crossed twins.

For \(\{ab,ab\}\), no simple twin exists, since \(ab\) is nonsquare. This handles every assertion in the second bullet of (C2), including \(\{abc,abd\}\).

For \(\{aa,aa\}\), crossing is possible only in the components of [P5, Proposition 6.6]:
\[
\langle a^5\rangle,\qquad
\{aaa,aa\},\qquad
\{aaa,aaa\}.
\]
None is the relevant component in the first bullet of (C2). In \(\{aab,aac\}\), \(\{aab,aab\}\), \(\{aa,aabb\}\), and \(\{aa,aabc\}\), the cube twin is absent. The components \(\{aaa,aab\}\) and \(\{aaaa,aa\}\) are not in the displayed list.

Finally, the non-simple twin \(\{aaa,aa\}\) would require the simple twin \(\langle aaaa\rangle\). No member in the third bullet of (C2) has degree four, so that twin is absent. Theorem 6.5 excludes the crossing.

This proves (C2).

### 4.4 The small [P5] maps needed for (C3)–(C4)

Put
\[
t_1=\{aa,aaab\}.
\]
By [P5, Lemma 6.4], its only partners are
\[
\{u^2,u^3v\},\qquad \langle u^4v\rangle,
\]
with one isomorphism to each, up to colour renaming. The relevant images, from the explicit R2 map in [P5, Theorem 5.2], are:

| Source element | Partner \(\{u^2,u^3v\}\) | Partner \(\langle u^4v\rangle\) |
|---|---|---|
| \(ab\) | \(uv\) | \(uv\) |
| \(\langle aaab\rangle\) | \(\langle u^3v\rangle\) | \(\{u^2,u^2v\}\) |
| \(\{aaa,aa\}\) | \(\{u^3,u^2\}\) | \(\langle u^4\rangle\) |

Consequently:

1. \(ab\) always has nonsquare image;
2. if \(\{aaa,aa\}\) becomes simple, \(\langle aaab\rangle\) becomes nonsimple.

Similarly, [P5, Theorem 4.1] gives only the partners
\[
\langle u^4v\rangle,\qquad\{u^2,u^3v\}
\]
for \(\langle a^4b\rangle\). Both maps send \(ab\) to a nonsquare atom; the map to the nonsimple partner sends \(\{aa,aa\}\) to a cube.

### 4.5 Proof of (C3)

For \(y=\{aa,ab,aab\}\), suppose both doubled pairs become simple. Their images are cubes \(u^3,v^3\), with \(u\ne v\), so \(aa,ab\) map to the distinct squares \(u^2,v^2\).

But the two distinct source rank-two elements
\[
\langle aab\rangle,\qquad\{aa,ab\}
\]
both lie above those atoms. There is only one rank-two element above two distinct square atoms, namely \(\{u^2,v^2\}\). Contradiction.

For \(y=\{aa,ab,aaab\}\), restrict to \(t_1<y\). Section 4.4 makes the image of \(ab\) nonsquare. Hence \(\{ab,ab\}\) cannot become a cube.

For \(y=\{aa,bb,aaabbb\}\), a simple image of \(\{aaa,aa\}\) would, by restriction to \(t_1\), make \(\langle aaab\rangle\) nonsimple. Restriction to \(\langle aaabbb\rangle\) makes it simple by [P5, Lemma 6.2], since shape \((3,3)\) is outside \(X\). Contradiction. Interchange \(a,b\) for the other assertion.

For \(y=\{ab,aaaab\}\), restrict to \(\langle aaaab\rangle\). Section 4.4 makes \(ab\) nonsquare, again excluding a simple image of its double.

### 4.6 Proof of (C4)

Suppose \(x=\{aaa,aa\}\) becomes simple in the proper part of \(\{aa,Q\}\).

In every case \(t_1=\{aa,aaab\}\) lies properly below the top. Section 4.4 therefore makes \(\langle aaab\rangle\) nonsimple.

For \(Q=aaabb\) or \(aaabc\), restriction to \(\langle Q\rangle\) makes that image simple by [P5, Lemma 6.2], using shapes \((3,2)\) and \((3,1,1)\). This is a contradiction.

For \(Q=aaaab\), the family
\[
\{aa,aa,aa\}
\]
lies properly below the top and has the single lower cover \(\{aa,aa\}\). Thus \(\{aa,aa\}\) cannot map to a cube: every rank-three upper cover of a cube has at least two lower covers. Explicitly the possibilities are
\[
\langle u^4\rangle,\qquad
\langle u^3v\rangle,\qquad
\{u^3,m\},
\]
with respectively \(2,3,2\) lower covers.

Section 4.4 now excludes a nonsimple image of \(\langle Q\rangle\). Its image is simple, and the unique shape-\((4,1)\) isomorphism sends \(\langle aaab\rangle\) to a simple element, contradicting the restriction to \(t_1\).

This completes (C4), and therefore R4.

## 5. R1: the exact remaining statement

**PROVED reduction.** Let \(\beta\) be a mark-preserving rank-four isomorphism. The hand rank-three models lift its restrictions to rank-three lower intervals. Uniqueness and gluing, Theorem 9.41, give
\[
\alpha^-:D^-\longrightarrow D'^-.
\]

Write
\[
\mathscr B(W,y)=\{\partial R:R\in\operatorname{Real}(y)\}.
\]
The remaining assertion is exactly
\[
\boxed{\quad
\alpha^-\bigl(\mathscr B(W,y)\bigr)=\mathscr B(W',y').
\quad}
\tag{14}
\]
By Theorem 9.41(3), (14) is equivalent to extension over the top.

**COMPUTER-ASSISTED remains.** I do not prove (14) here.

### 5.1 Why the existing induction does not fill the gap

The following restrictions are substantive:

- `lifting.md:9` assumes \(r\ge5\);
- its formal completion theorem assumes \(r\ge5\), `lifting.md:188`;
- Lemma N, used to exclude completed families outside the target diagram, assumes \(r\ge5\), `lifting.md:43`;
- the induction explicitly invokes Proposition 9.43 for ranks at most four, `lifting.md:297`.

Removing the last invocation therefore leaves two obligations: construct a formal completion of each image boundary, and prove that it belongs to the target diagram.

The branch-lifting induction has the same base issue: `branch.md:43–47` invokes the rank-four classification before its higher-rank argument begins.

### 5.2 A hand counterexample to extending the additivity argument unchanged

Let
\[
R=\{aaa,aaa\}.
\]
It is normal and has rank four. Its proper ideal consists of
\[
\varnothing,\quad aa,\quad
u=\langle aaa\rangle,\quad
v=\{aa,aa\},\quad
w=\{aaa,aa\}.
\]
There is an automorphism exchanging \(u,v\) and fixing the other elements.

The only partition of the two members separates the two cubes. The element \(v\) crosses that partition and maps to the simple element \(u\). Thus condition (A) of Lemma A fails for every partition. Theorem C does not extend unchanged to rank four.

The automorphism nevertheless extends by fixing \(R\). This is the permitted exceptional component \(\{u^3,u^3\}\) of [P5]. It occurs in the actual reduced sum-free presentation
\[
W=a^6,\qquad y=\{3a,3a\},
\]
which has no marks.

Thus this is not a counterexample to R1. It demonstrates why proving (C1)–(C4) and starting the existing induction at rank three do not themselves prove R1.

## 6. Remaining dependence of Theorem 9.84

The answer to the requested final question is:

\[
\boxed{\text{Theorem 9.84 has not yet been reduced to hand proofs plus [P5].}}
\]

After the reductions above and those of ANS-349, the remaining external computer-assisted input can be isolated as **R1 alone**, equivalently (14):

> For every mark-preserving isomorphism of reduced sum-free rank-four intervals, the unique lift over the proper part maps realization boundaries onto realization boundaries.

Its outstanding proof obligations are:

1. completion of each image boundary by a rank-four formal family;
2. membership of that family in the target diagram, with the corresponding assertion for the inverse.

These are obligations within one extension statement, not additional assumed theorems.

With R1 supplied, R2 gives the outside-\(C_i\) lifting assertion and the original protection interpretation; ANS-349 supplies the exceptional branch tables, structural consequences, and \(C_5\) statement; R3 and R4 remove the separate computations in `lifting.md`. The higher-rank arguments would then depend only on the retained hand proofs and [P5].

No counterexample to R1, and no additional conjectural premise, is asserted here.