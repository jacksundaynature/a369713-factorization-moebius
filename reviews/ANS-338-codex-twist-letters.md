# REQ-338: Letter lifts, doubled pairs, and the remaining twist obstruction

**PROVED:** A precise criterion determines when a branch lift comes from compatible, groupwise bijections of letter occurrences. Such bijections do not exist for every admissible side realization. I also prove doubled-pair rigidity for an unbounded family containing the 1,444-element rank-eight example of ANS-337.

**COMPUTER-ASSISTED:** The auxiliary letter lemmas pass the supplied rank-five catalogue, a specified rank-six sample, and the rank-eight example. All twelve matchings in the new sum calculation were checked by exact linear algebra.

**UNRESOLVED:** I do not prove doubled-pair rigidity for arbitrary side realizations, or (TW) for all four obstruction schemas. Consequently, this answer does not establish (A) or Conjecture 9.39 in every rank.

The principal advance is that the rank-eight example is no longer an unresolved instance: its artificial marks are excluded across **all** arithmetic presentations, using inverse BL.

## 1. Notation and dependencies

Write
\[
k=\langle cc\rangle,\qquad
m=\langle xe\rangle,\qquad
a=\langle cx\rangle,\qquad
b=\langle ce\rangle,
\]
where \(x+e=2c\), and let
\[
A=\{ccc,xe\},\qquad B=\{cc,cxe\}.
\]

As permitted, I assume BL, equivariance of \(E\), T′, and U1–U3.

The additional established results used below are from the companion paper on lower intervals:

- its normalization theorem;
- Theorem 1.2, describing isomorphisms between normal forms;
- Lemma 6.11: an isomorphism preserving simplicity in both directions is induced by a gluing;
- the description of a gluing on each block: a colour bijection in degree at least three, with the possible \(u^2\leftrightarrow uv\) exchange on \(u^2v\), and an arbitrary atom correspondence in degree two.

No new finite classification is assumed. No network or Lean process was used.

## 2. Letters: what is true and what fails

### 2.1 Two different meanings of “bijection of letters”

A **single bijection of value names** is generally impossible when the mark moves.

Indeed, on \(B=\{cc,cxe\}\), the pair \(cc\) maps to \(c'c'\). But if
\[
\beta(m)=\langle c'x'\rangle,
\]
the colour bijection on the triple \(cxe\) sends its letter \(c\), opposite \(xe\), to \(e'\). Thus occurrences of the same source value \(c\) in the two different members have different target values.

The useful interpretation is therefore **groupwise correspondence of letter occurrences**. It must induce the prescribed lift on every subfamily, independently of its packing. Arbitrary bijections between the two total occurrence sets do not suffice.

### 2.2 PROVED: Exact criterion

Let
\[
\gamma:\downarrow R\longrightarrow\downarrow R'
\]
be the BL lift of an admissible realization.

It admits a compatible groupwise letter model exactly when:

1. **Simplicity is preserved in both directions:**
   \[
   f\text{ is simple}\iff\gamma(f)\text{ is simple}
   \qquad(f\preceq R).
   \tag{1}
   \]
2. On every member of degree at least three, the resulting local gluing is induced by a colour bijection; in particular, it does not use the exceptional \(u^2\leftrightarrow uv\) exchange on a maximal \(u^2v\).

Degree-two members allow arbitrary atom correspondences. For example, an isolated pair \(uu\) can correspond to \(vw\): its principal poset contains only the empty family and that pair. If the pair also divides a larger member, the larger member’s correspondence already constrains it.

**Proof.** A compatible letter model preserves simple families and acts memberwise, so both conditions are necessary.

Conversely, (1) makes \(\gamma\) a good isomorphism. Lemma 6.11 supplies a gluing inducing it. Condition 2 supplies letter bijections on its larger members. The gluing conditions ensure agreement on common non-unit divisors and on all packings. These local bijections therefore induce \(\gamma\) on every family. ∎

Condition (1) is also equivalent to additivity on the whole branch:
\[
\gamma(\{g_1,\ldots,g_s\})
 =\{\gamma\langle g_1\rangle,\ldots,\gamma\langle g_s\rangle\}.
\tag{2}
\]
Here each image on the right is interpreted as its single member.

This is stronger than the additivity between \(B\) and \(F_0\) proved in ANS-335. That result does not assert that the residual lift itself has a letter model.

### 2.3 Exceptional shapes

The complete list of places requiring attention is:

| Source of exception | Shapes or components |
|---|---|
| Normalization can split a member | \(u^3,u^4,u^3v,u^4v\), with the stated restriction on fellow \(u\)-degrees; and isolated \(u^2v\) |
| A gluing can fail to be induced by letters inside a triple | \(u^2v\), through \(u^2\leftrightarrow uv\) |
| A pair does not determine its endpoint names | Every degree-two block |
| Additional automorphisms between normal forms | The nine components below |

The nine normal-form components are
\[
\begin{gathered}
\langle u^5\rangle,\quad
\langle u^3,u^2\rangle,\quad
\langle u^3,u^3\rangle,\quad
\langle u^4,u^2\rangle,\\
\langle u^2v,u^2\rangle,\quad
\langle u^2v,uv\rangle,\quad
\langle u^2v,uv^2\rangle,\quad
\langle u^2v,u^2w\rangle,\quad
\langle u^2v,u^2v\rangle .
\end{gathered}
\tag{3}
\]
These are possible loci of failure, not a declaration that every map involving one of them fails.

### 2.4 COMPUTER-ASSISTED counterexamples to unrestricted letter lifting

**Failure even on a large branch.** Consider
\[
P=[(1,3^3,5,100^3),(6,9,300)]
\]
and
\[
P'=[(1,3^3,5,100^4),(6,9,200,200)].
\]
Both intervals are \(\Delta\) times a three-element chain and have 33 elements. There are four mark-moving isomorphisms. On the admissible large realization, the residual member \(100^3\) becomes two members \(100^2,100^2\).

The source and target realizations have different numbers of letter occurrences. No requested letter bijection exists, although BL and additivity between the core and residual factor hold.

**Failure on a side realization.** Take
\[
W=(4,5,6^4,7^2,8),\qquad y=(11,12,14,18).
\]
For the unprotected core \((c,x,e)=(6,4,8)\), the realization
\[
R=\{477,56,66,68\}
\]
is a side realization. An interval automorphism has an admissible lift fixing \(R\) and exchanging
\[
\langle77\rangle\longleftrightarrow\langle47\rangle
\]
inside \(477\). The lift is additive but has no compatible letter model on that triple.

Thus side realizations cannot universally be handled by letter bijections.

### 2.5 Uniqueness

When the letter model exists, its local colour bijection on a member of degree at least three is determined by the prescribed action on its divisors. Remaining occurrence-level choices include:

- permutations of equal occurrences;
- matching identical member occurrences;
- endpoint choices on degree-two members not constrained by larger blocks.

A global bijection of value names additionally requires the local maps to agree on shared singleton colours and to give a bijection of the total supports. BL does not supply that requirement.

## 3. PROVED: Two useful letter-rigidity lemmas

Put
\[
\mathcal X=\{(2,1),(3),(4),(3,1),(4,1),(5)\}.
\]

### Lemma 3.1 — At most one pair

Suppose every member of \(R\) of degree at least three has shape outside \(\mathcal X\), and \(R\) has at most one pair member. Then every principal-poset isomorphism
\[
\gamma:\downarrow R\longrightarrow\downarrow R'
\]
is induced by compatible groupwise letters.

**Proof.** The source is normal and has none of the nine exceptional components.

By normalization and the classification theorem, \(R\) is related by a gluing to \(N(R')\). Such a gluing preserves member degrees, shapes in degree at least three, and the number of pair members.

If normalizing \(R'\) changes anything, the final normal form contains either a member of shape in \(\mathcal X\), or at least two pair members:

- splitting \(u^3\) produces two equal pairs;
- splitting \(u^4,u^3v,u^4v\) leaves an exceptional larger member;
- normalizing isolated \(u^2v\) produces two pairs.

Both alternatives are incompatible with \(R\). Hence \(R'\) is already normal.

Theorem 1.2 now makes the actual \(\gamma\) a gluing, since the source has no exceptional component. Its larger members have no \(u^2v\) exception. The criterion of Section 2 applies. ∎

### Lemma 3.2 — Two distinct pairs with a non-simple combined image

Suppose every larger member of \(R\) has shape outside \(\mathcal X\), and its pair members are exactly two distinct pairs \(g,h\). If
\[
\gamma(\{g,h\})\text{ is not simple},
\tag{4}
\]
then \(\gamma\) is induced by compatible groupwise letters.

**Proof.** Repeat the preceding normalization argument. The only additional possible normalization partners are:

- a \(u^3\) producing two equal pair members, excluded because \(g\ne h\);
- an isolated \(u^2v\) producing the two distinct pair members.

In the latter case, the composed isomorphism between normal forms is a gluing, and undoing normalization sends \(\{g,h\}\) to the simple \(u^2v\). This contradicts (4).

Thus both families are normal, and Theorem 1.2 again supplies the claimed letter model. ∎

## 4. Doubled pairs: universal facts and the remaining distinction

### 4.1 PROVED: Transport of a doubled outer pair

If
\[
F=\{xe,xe\}\in D,
\]
then BL gives
\[
\gamma(F)=\{p,p\},
\]
where \(p\) is the pair representing \(\beta(m)\).

Indeed, \(F\) is safe and its principal poset is a three-element chain. A rank-two target family over a distinct-entry pair atom is necessarily its doubled pair: the alternative simple triple with one lower atom is \(u^3\), whose atom is \(uu\).

Consequently, if the mark moves and names are chosen so that
\[
\beta(m)=\langle c'x'\rangle,
\]
then
\[
\{c'x',c'x'\}\in D'.
\tag{5}
\]

### 4.2 PROVED: The doubled marked pair obstructs a twist

As in ANS-337, let \(u=q(F)\). Then
\[
u\notin\operatorname{im}E,\qquad \mathrm{LC}(u)=\{m\}.
\tag{6}
\]

For completeness, its content \(x^2e^2\) permits only core coordinates \(0\) or \(m\). Either coordinate would require a residual \(xe\), forbidden by U3. Its representative is uniquely the doubled pair.

Every proposed twist fixes \(u\), so a twist moving \(m\) fails on
\[
m\prec u.
\tag{7}
\]

This does **not** yet prove presentation-independent rigidity. A doubled nonmark pair as in (5) can coexist with an unprotected target core. Section 6 gives an explicit example.

## 5. PROVED: Doubled-pair rigidity for square-free arms

### Theorem 5.1

Let \(U,V\) be sets of pairwise distinct values, disjoint from each other and from \(\{c,x,e\}\), with
\[
|U|,|V|\ge2.
\]
Suppose
\[
W=c^3x^2e^2\uplus U\uplus V
\]
has an unprotected core \(t\), and both
\[
R_B=\{cc,cxe,xU,eV\},
\qquad
S=\{cxe,xe,cU,cV\}
\tag{8}
\]
are realizations.

Then every isomorphism from this presentation to any reduced sum-free presentation preserves the mark of \(t\).

Additional realizations are allowed.

### Proof

Assume that \(\beta\) moves the mark. Write
\[
C=c',\quad X=x',\quad E=e',
\qquad X+E=2C,
\]
choosing the outer names so that
\[
\beta(m)=\langle CX\rangle.
\]

Both realizations in (8) are safe: none of their members contains a pure repeated triple. BL therefore lifts both.

Each realization has one pair member and square-free larger members. Lemma 3.1 makes both lifts groupwise letter-induced.

The common triple \(cxe\) maps to \(CXE\). Compatibility on the common non-unit groups \(U,V\) gives target groups \(U',V'\). Hence the two lifted realizations have forms
\[
R_B'=\{CC,CXE,PU',QV'\},
\]
\[
S'=\{CXE,CX,RU',SV'\},
\tag{9}
\]
where \(P,Q,R,S\) denote individual target values.

Put
\[
u=\sigma(U'),\qquad v=\sigma(V').
\]

**First compare total contents.** Cancelling common content in (9) gives
\[
\{C,P,Q\}=\{X,R,S\}.
\tag{10}
\]
Since \(C\ne X\), either \(P=X\) or \(Q=X\). Interchanging the two arms if necessary, take \(P=X\). Then
\[
\{R,S\}=\{C,Q\}.
\tag{11}
\]

**Next compare the multisets of group sums.** Cancel the common entry \(3C\).

If \(R=C,S=Q\), cancellation of \(Q+v\) leaves
\[
\{2C,X+u\}=\{C+X,C+u\}.
\]
The two matchings force either \(C=X\) or \(u=C\). Both are impossible: the former identifies distinct core values; the latter violates sum-freeness because \(U'\) is a non-unit subgroup and \(C\in W'\).

Therefore \(R=Q,S=C\), and
\[
\{2C,X+u,Q+v\}
 =\{C+X,Q+u,C+v\}.
\tag{12}
\]
The entry \(2C\) cannot match \(C+X\), since \(C\ne X\), or \(C+v\), since sum-freeness gives \(v\ne C\). Thus
\[
Q+u=2C.
\]
Of the remaining two matchings, one gives \(u=C\), again impossible. The only surviving possibility is
\[
Q+u=2C,\qquad
X+u=C+v,\qquad
Q+v=C+X.
\tag{13}
\]

These equations alone are consistent. The decisive step is an additional realization.

Define
\[
H'=\{CC,CX,XU',EQV'\}.
\tag{14}
\]
Its content equals that of \(R_B'\). By (13), its sums are
\[
\{2C,C+X,X+u,E+Q+v\}
 =\{2C,Q+v,X+u,3C\}=y'.
\]
Thus \(H'\) is a realization.

It is safe. The group \(XU'\) is square-free; \(QV'\) is square-free, so adjoining \(E\) creates multiplicity at most two. No member of \(H'\) contains a pure repeated triple.

Inverse BL therefore supplies a lift
\[
\delta:\downarrow H'\longrightarrow\downarrow H
\]
to a source realization \(H\).

Compatibility of principal lifts gives
\[
\delta(\langle CC\rangle)=\langle cc\rangle,\qquad
\delta(\langle CX\rangle)=\langle xe\rangle,
\]
and
\[
\delta(\{CC,CX\})=\{cc,xe\}.
\tag{15}
\]
For the last equality, the admissible source family \(\{cc,xe\}\) has the displayed target lift; uniqueness of BL makes the restrictions agree.

The larger members of \(H'\) have shapes outside \(\mathcal X\): one is square-free of degree at least three, and the other has degree at least four with at most one repeated value of multiplicity two. Its two pair members \(CC,CX\) are distinct. Equation (15) is non-simple, so Lemma 3.2 applies to \(\delta\).

Consequently \(H\) contains \(cc\) and \(xe\) as **literal members**. Its target sums therefore contain \(2c\) at least twice.

But (8) gives
\[
y=\{2c,3c,x+\sigma(U),e+\sigma(V)\},
\]
and \(2c\) occurs exactly once:

- \(3c\ne2c\);
- \(x+\sigma(U)=2c\) would give \(\sigma(U)=e\), violating sum-freeness;
- \(e+\sigma(V)=2c\) would give \(\sigma(V)=x\), likewise violating sum-freeness.

This contradiction proves the theorem. ∎

### Application to the requested rank-eight example

Take
\[
c=100,\quad x=90,\quad e=110,\quad
U=(39,44),\quad V=(17,23,33).
\]
These satisfy the theorem’s hypotheses. Therefore:

> **PROVED:** Every arithmetic presentation of the 1,444-element interval preserves this core’s mark under every isomorphism.

This strengthens ANS-337: its obstruction now excludes alternative global presentations, rather than only automorphisms of the displayed interval.

The theorem applies in unbounded rank,
\[
r=3+|U|+|V|.
\]
Its hypotheses have no rank-five or rank-six instances. Those ranks test the auxiliary letter lemmas, not the theorem’s premise.

## 6. Referee findings on `TWIST.md`, lines 18–28

| Location | Verdict |
|---|---|
| Lines 18–19: a lifted branch comes from letters “where available” | **CORRECT only with a criterion.** Section 2 supplies it; existence is not automatic. |
| Line 20: the two occurrences of \(c\) in the large core behave differently | **CORRECT**, interpreted groupwise. It rules out a single global colour substitution. |
| Line 21: compare contents and sums | **CORRECT**, after justifying the two branch models. |
| Lines 24–25: the displayed example gives content restrictions | **CORRECT** under the square-free-arm hypotheses. Equations (9)–(11) make this precise. |
| Lines 26–27: the sum comparison excludes the artificial mark | **GAP.** There is a surviving cyclic matching, namely (13). |
| Line 28: the global arithmetic excludes the artificial mark in the example | **CORRECT after repair.** The repair is the additional realization (14), followed by inverse BL. |

The cyclic matching is not merely formal. Set
\[
C=100,\quad X=90,\quad E=110,\quad Q=30,
\]
\[
U'=(81,89),\qquad V'=(34,58,68).
\]
Then \(u=170,v=160\), and all three equations (13) hold.

The two realizations
\[
\begin{aligned}
R_B'&=\{100^2,\ 90\,100\,110,\ 90\,81\,89,\ 30\,34\,58\,68\},\\
S'&=\{90\,100\,110,\ 90\,100,\ 30\,81\,89,\ 100\,34\,58\,68\}
\end{aligned}
\]
have equal content and equal sum multiset
\[
y'=(190,200,260,300).
\]
They admit the indicated local letter maps from the source branches, agreeing on their literal overlap.

**COMPUTER-ASSISTED:** This target presentation is reduced and sum-free, its displayed core is unprotected, and it has 2,741 interval elements and five realizations. In particular, U1–U3 do not alone exclude the cyclic equations.

The forced safe realization is
\[
\{100^2,\ 90\,100,\ 90\,81\,89,\ 110\,30\,34\,58\,68\}.
\]
Inverse BL excludes a global isomorphism to the source, exactly as in Theorem 5.1.

## 7. The four general obstruction schemas

### 7.1 PROVED: A rank-one fibre obstruction excludes the corresponding mark

Suppose a nonmark outer pair \(p\in\{cx,ce\}\) belongs to the residual diagram. Then no isomorphism \(\beta\) can send \(\langle p\rangle\) to the target mark.

Indeed,
\[
E(\langle p\rangle,0)=E(0,\langle p\rangle).
\]
Equivariance would turn an image equal to the target mark into
\[
E'(m',0)=E'(0,z')
\]
for a residual atom \(z'\). Content uniqueness forces that residual atom to be \(x'e'\), contrary to U3. ∎

This handles the simplest fibre constraint on a candidate target \(b\).

### 7.2 What remains

| Schema | Result obtained here |
|---|---|
| **F** | The rank-one residual-outer-pair constraint is handled. General higher-rank coincidences remain unresolved. |
| **II** | No general contradiction from letter comparison is proved. Additional internal-image covers must still be retained. |
| **IO** | The doubled-marked-pair cover is handled under Theorem 5.1’s hypotheses. The arbitrary case remains unresolved. |
| **OI** | No general reduction is proved. |

Equivariance transports the coincidence relation and the cover system and therefore conjugates the twist subgroups:
\[
H_{\beta t}(P')=\beta_\Delta H_t(P)\beta_\Delta^{-1}.
\]
As ANS-337 explains, this does not select which subgroup orbit contains the actual arithmetic mark. The missing assertion is still
\[
\beta_\Delta^{-1}(m')\in H_t(P)m.
\]

Groupwise letter descriptions do not remove that issue: different branches can split the same singleton colour differently, and the exceptions of Section 2 prevent a universal letter description in the first place.

## 8. Unbounded families for which (TW) is proved

### 8.1 The exchange family of Theorem 5.1

Every isomorphism preserves the mark, so a mark-moving \(\beta\) does not occur. This establishes (TW) for that core and resolves the requested rank-eight example.

### 8.2 A product family with all correcting twists

Assume
\[
\operatorname{supp}(W_0)\cap\{c,x,e\}=\varnothing
\tag{16}
\]
and there are **no side realizations**: every realization contains \(A\) or \(B\).

Then
\[
P\cong\Delta\times P_0
\]
through \(E\), and every \(\tau_\sigma\) is an automorphism.

**Proof.** U1–U2 make the core groups literal members of every realization containing them. Every realization is consequently \(A\uplus R_0\) or \(B\uplus R_0\). By (16), core and residual groups have disjoint alphabets. Families, packing relations, and content-and-sum equivalences therefore separate into their two factors. Hence \(E\) is a product order isomorphism. Every permutation of the outer atoms acts on its \(\Delta\) factor. ∎

I do **not** prove (TW) from (16) alone. Injectivity of \(E\) does not settle the cover obstructions.

For example, the separated presentation
\[
W=(2,3,4,6^3,7^2,8),\qquad y=(9,10,12,18),
\]
with core \((6,4,8)\), has an injective \(E\) of image size 44 inside an 88-element interval, but only the identity core permutation gives a twist automorphism. This is not a counterexample to (TW); it shows why injectivity alone is insufficient.

## 9. Smallest unresolved witness schema and an explicit example

The unresolved minimal cover witness remains
\[
m\prec q(\{xe,xe\}).
\]
Its upper endpoint has rank two. Thus it is already a single cover immediately above an outer atom. “Minimal” here refers to the witness, not to a proved minimum ambient rank or interval cardinality.

A concrete rank-eight case not covered by Theorem 5.1 is
\[
\begin{aligned}
W&=(7,13,24,29,83,90^2,100^3,110^2),\\
y&=(173,183,200,300),
\end{aligned}
\]
with
\[
(c,x,e)=(100,90,110),\qquad
U=(83),\quad V=(7,13,24,29).
\]
Its realizations are
\[
\{c^3,xe,xU,eV\},\quad
\{cc,cxe,xU,eV\},\quad
\{cxe,xe,cU,cV\}.
\]

**COMPUTER-ASSISTED:** It is reduced and sum-free; \(t\) is unprotected; it has 1,999 interval elements, 2,109 families, and 48 automorphisms. None moves the mark. Its only successful core twist is the identity.

The two copies of \(xe\) occur in the side realization. The new proof does not apply because \(U\) is a singleton: it supplies no common non-unit subgroup whose image can be cancelled between the two branches. The endpoint matching for that arm requires an additional argument.

I have not excluded an arbitrary second arithmetic presentation realizing an artificial mark for this example. Nor have I established a minimum ambient size for such unresolved comparisons. No counterexample to (TW) is asserted.

## 10. Verification record

All programs and outputs were kept in the assigned working folder. The checker reuses the independently written literal-family engine from REQ-335, not the supplied catalogue enumeration implementation.

**COMPUTER-ASSISTED:**

| Check | Rank five | Rank-six sample | Requested rank eight |
|---|---:|---:|---:|
| Presentations | 224 | 194 | 1 |
| Isomorphisms or automorphisms | 16,214 | 27,297 | 48 |
| Admissible realization instances | 29,277 | 88,882 | 144 |
| Instances admitting groupwise letters | 24,214 | 77,560 | 144 |
| Lemma 3.1 instances | 433 | 16 | 96 |
| Lemma 3.2 instances | 34 | 332 | 0 |
| Disagreements with proved criteria | 0 | 0 | 0 |

The rank-five run compares all ordered pairs in the supplied catalogue. The rank-six run takes every 97th unprotected catalogue row and checks all automorphisms of the resulting 194 presentations; it is not a complete rank-six cross-presentation search.

Further completed checks were:

- large-core/residual additivity: 9,440 rank-five and 13,437 rank-six instances;
- residual-outer mark exclusions: 133 rank-five and 37 rank-six instances;
- all twelve sum matchings in Section 5, using exact linear algebra;
- both numerical branch gluings in Section 6: 750 and 675 families, agreeing on their 50 common literal families;
- independent direct-merging reconstruction of the requested rank-eight interval;
- the rank-five normalization and side-triple counterexamples;
- the short-arm example of Section 9.

A rank-seven instance of Theorem 5.1, with \(U=(39,44)\), \(V=(31,42)\), also passed all 64 automorphisms of its 474-element interval.

Reproduction commands are:
```sh
python3 -B test338.py 5 1 cross > letters5.log
python3 -B test338.py 6 97 > letters6.log
python3 -B test338.py named > named.log
python3 -B certificate338.py > certificate.log
python3 -B extra338.py 5 1 cross > extra5.log
python3 -B extra338.py 6 97 > extra6.log
python3 -B extra338.py examples > extra_examples.log
python3 -B verify338.py
```
The consolidated verification returned `PASS`.

No external literature search was performed, as requested. No novelty claim is made.

**Final status:** The letter-lifting exceptions are identified, and the doubled-pair rigidity argument is complete for Theorem 5.1’s unbounded family, including the original rank-eight example. General doubled-pair rigidity and (TW) remain unresolved.