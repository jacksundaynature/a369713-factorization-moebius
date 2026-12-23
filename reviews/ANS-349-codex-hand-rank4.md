# REQ-349: hand analysis of the rank-four inputs

## Result and limitation

**PROVED.** The finite table in `branch.md`, Section 2, and the additional statement about \(C_5\) in Section 8 admit hand proofs. These proofs also handle arbitrary presentations of the six exceptional intervals; they do not require the list of 8,144 enriched types.

**PROVED.** There is a hand characterization of (U1)–(U3) using the five explicit interval templates \(C_1,\ldots,C_5\). It gives the literal-member property, frozen outputs, the residual upper interval, and the other consequences of Proposition 9.60 used subsequently.

There is an important qualification concerning the definition of protection. Theorem 9.51(b) identifies two conditions:

1. every automorphism of a rank-four lower interval lifts;
2. that interval is outside \(C_1,\ldots,C_5\).

The characterization below is independent of enumeration when condition 2 is used. Identifying it with condition 1 still uses Proposition 9.43. I do not supply an independent hand proof of that identification for all relevant rank-four intervals.

**COMPUTER-ASSISTED INPUT REMAINS.** Consequently, this work does **not** yet make Theorem 9.84 depend only on hand proofs and [P5]. The global rank-four lifting assertions, the finite part of Theorem 4.1, and the four finite assertions in `lifting.md` remain.

No network access was used.

## 1. Notation and the precise structural statement

Write
\[
A=\{ccc,xe\},\qquad B=\{cc,cxe\},\qquad x+e=2c,
\]
where \(c,x,e\) are distinct, and let
\[
t=q(A)=q(B),\qquad W_0=W-c^3xe.
\]

Use the following notation for formal groups:
\[
k=cc,\quad u=ccc,\quad m=xe,\quad b=cx,\quad a=ce,\quad g=cxe.
\]
Thus \(m\) represents the mark, and \(a,b,m\) represent the three outer atoms. Braces are suppressed when adding members to families.

Define the following purely order-theoretic condition:
\[
\begin{split}
(\mathcal E)\qquad&
c^2xe\notin M,\quad\text{and}\\
&\text{for every cover }t\lessdot z,\ 
[\hat0,z]\text{ is one of }C_1,\ldots,C_5.
\end{split}
\]

The first clause also has the order-theoretic formulation in Theorem 9.51(a).

**PROVED — structural characterization.**
\[
\boxed{\quad
(\mathcal E)\iff (\mathrm{U1})\land(\mathrm{U2})\land(\mathrm{U3}).
\quad}
\tag{1}
\]

The proof uses the hand classification in rank three and the explicit models below. It does not use the rank-four census.

Before proving (1), I describe the small models and derive their necessary invariants.

## 2. A hand classification of a residual-pair cover

**PROVED.** Suppose a reduced sum-free rank-four presentation has
\[
W=c^3xe\uplus pq,\qquad
y=\{2c,3c,s\},\qquad s=p+q.
\tag{2}
\]
Its realizations are exactly
\[
R_A=\{u,m,pq\},\qquad R_B=\{k,g,pq\},
\tag{3}
\]
together with the following realizations when their stated equalities hold:
\[
\begin{array}{c|c}
s&\text{additional realization}\\ \hline
2c&\{cpq,k,m\}\\
c+e&\{xpq,k,a\}\\
c+x&\{epq,k,b\}.
\end{array}
\tag{4}
\]
Repeated entries in this list denote the same realization.

### Proof

Every realization has three classes and seven entries. Reducedness and sum-freeness exclude singleton classes, so its class sizes are \(3,2,2\).

The core groups \(cc,cx,ce\) belong to \(M\). Hence none of
\[
2c,\quad c+x,\quad c+e
\]
is a value of \(W\).

A pair of sum \(3c\) containing a core entry would require its other entry to be respectively \(2c,c+e,c+x\). This is impossible. Therefore the only possible pair of sum \(3c\) is the residual pair \(pq\), and this occurs only when \(s=3c\).

It follows that every realization has a triple of sum \(3c\). If \(s=3c\) and \(pq\) is a pair of that sum, the remaining triple still has sum \(3c\).

Consider such a triple.

- With no residual occurrence, it is \(ccc\) or \(cxe\).
- With one residual occurrence and two core occurrences, comparison of sums again makes it \(ccc\) or \(cxe\).
- With both residual occurrences, it is \(vpq\), where \(v=c,x,e\). Its sum is \(3c\) precisely in the three cases of (4).

Once the triple is chosen, the remaining four entries must be divided into pairs with prescribed sums. The rank-two uniqueness argument of Theorem 9.27 makes that division unique as a family of value-multisets. This gives exactly (3)–(4). ∎

This argument is valid for vector values: it uses cancellation, positivity of nonempty sums, and sum-freeness.

## 3. Explicit models for the five exceptional intervals

Let \(r=pq\). In the case \(s=c+e\), put \(h=xpq\). Interchanging \(x,e\) handles \(s=c+x\).

The following models describe the complete diagrams.

| Class | Realizations | Formal down-set description |
|---|---|---|
| \(C_1\) | \(u+m+r,\ k+g+r\) | \(r\) is an independent pair |
| \(C_2\) | \(u+m+r,\ k+g+r,\ k+a+h\) | \(h\) has three distinct entries; \(r\subset h\) |
| \(C_3\) | \(u+m+r,\ k+g+r,\ k+a+h\) | \(h\) has shape \((2,1)\); \(r\subset h\) |
| \(C_4\) | \(u+m+a,\ k+g+a\) | the residual pair is \(a\subset g\) |
| \(C_5\) | \(u+m+k,\ k+k+g\) | the residual pair is \(k\) |

For \(C_2\), the entries of \(r\) are distinct and outside \(\{c,x,e\}\).

For \(C_3\), either \(r=pp\) with a new value \(p\), or \(r=xv\) with a new value \(v\). In both cases \(\downarrow h\) is a Boolean square with a distinguished atom \(r\). The two resulting diagrams are therefore isomorphic, preserving that distinguished atom and all the displayed identifications.

The numerical presentations of Proposition 9.43 realize these models:

- \(C_1\): \(c=3,x=1,e=5,r=11\);
- \(C_2\): \(c=5,x=2,e=8,r=\{1,12\}\);
- \(C_3\): \(c=3,x=1,e=5,r=\{1,7\}\);
- \(C_4\): \(c=3,x=5,e=1,r=13=a\);
- \(C_5\): \(c=3,x=1,e=5,r=33=k\).

### 3.1 Exhaustion of the models

**PROVED.** In (2), the following alternatives exhaust the cases needed for (1).

- If \(s\notin\{2c,c+x,c+e\}\), there are only the first two realizations. The pair \(r\) is not a subpair of any core member, so the diagram is the \(C_1\) model.
- If \(s=c+e\), then \(r=a\), or \(r\) is disjoint from the core, or \(r\) contains \(x\) and one new value. These give \(C_4,C_2,C_3\), with a square residual pair also giving \(C_3\).
- The case \(s=c+x\) is symmetric.
- If \(s=2c\) and \(r=cc\), the model is \(C_5\).

For the second assertion, a residual occurrence equal to \(c\) forces its partner to be \(e\), and one equal to \(e\) forces its partner to be \(c\). The only remaining possible core value is \(x\). Thus the list is exhaustive.

### 3.2 Family counts and quotient identifications

Let \(\mathsf M_3\) denote the five-element rank-two lattice with three atoms. Then
\[
\downarrow g\cong\mathsf M_3,\qquad
\downarrow u\cong C_3.
\]

The family counts follow from products and unions of the displayed realization ideals.

For \(C_1\),
\[
|\downarrow(k+g+r)|=2\cdot5\cdot2=20.
\]
The ideal of \(u+m+r\) adds exactly
\[
u,\quad u+m,\quad u+r,\quad u+m+r,
\tag{5}
\]
so \(|D|=24\).

For \(C_2\), the ideals of \(k+g+r\) and \(k+a+h\) each have \(20\) elements. Their intersection is the Boolean ideal of \(k+a+r\), with eight elements. Adding (5) gives
\[
|D|=20+20-8+4=36.
\]

For \(C_3\), the second of these ideals has \(16\) elements, giving
\[
|D|=20+16-8+4=32.
\]

For \(C_4\), \(\downarrow(g+a)\) has nine elements: one bottom, three atoms, four elements of rank two, and its top. The independent member \(k\) doubles this to \(18\). Adding (5), with \(r=a\), gives \(|D|=22\).

For \(C_5\),
\[
|\downarrow(k+k+g)|=3\cdot5=15.
\]
The other realization adds \(u,u+m,u+k,u+k+m\), giving \(|D|=19\).

The nontrivial fibres are also explicit:

- in \(C_1,C_4,C_5\), the fibre \(u+m\approx k+g\) and the fibre of the two realizations;
- in \(C_2,C_3\), those fibres together with
  \[
  g+r\approx a+h,
  \tag{6}
  \]
  while the top has three representatives.

There are no further fibres. In rank at most two this is Theorem 9.27. In rank three, list the lower covers of the displayed realizations and compare content; the only distinct same-content candidates are precisely those just displayed. Their sums agree by \(x+e=2c\) and, for (6), \(p+q=c+e\).

Consequently:
\[
\begin{array}{c|rrrrrr}
&\Delta&C_1&C_2&C_3&C_4&C_5\\ \hline
|D|&12&24&36&32&22&19\\
|P|&11&22&32&28&20&17.
\end{array}
\tag{7}
\]

These are hand counts.

### 3.3 Rank-three coatom types

Use the following names for rank-three interval types from Theorem 9.27:

- \(H=C_3\times B_1\);
- \(F=B_3\);
- \(J=\mathsf M_3\times B_1\);
- \(L=\downarrow\{abc,ab\}\), with three distinct letters;
- \(V=\downarrow\{aaa,aa\}\);
- \(T_A\): type A of Theorem 9.13;
- \(T_{BC}\): the common interval type B/C.

Splitting members of the displayed realizations, and making the identifications above, gives the complete coatom table:
\[
\begin{array}{c|l}
C_1&\Delta,\ H,\ 3F,\ J\\
C_2&\Delta,\ H,\ 5F,\ T_A,\ J\\
C_3&\Delta,\ H,\ 5F,\ T_{BC}\\
C_4&\Delta,\ 2H,\ 2F,\ L\\
C_5&\Delta,\ 3H,\ V.
\end{array}
\tag{8}
\]

For example, the rank-three families in \(C_2\) are obtained from
\[
\begin{gathered}
k+g,\ r+g,\ k+r+p\quad(p\in\{a,b,m\}),\\
k+h,\ a+h,\ k+a+q\quad(q\text{ a subpair of }h),\\
u+m,\ u+r,
\end{gathered}
\]
with the common family \(k+a+r\) counted once and with the two identifications \(u+m\approx k+g\) and \(r+g\approx a+h\). This yields its row of (8); the other rows follow by the same splitting rule.

In particular:

1. every \(C_i\) has exactly one \(\Delta\) coatom;
2. none has a coatom of the simple four-entry types \(aabc\) or \(abcd\);
3. none has a type-E coatom;
4. the only \(C_i\) with a \(T_{BC}\) coatom is \(C_3\), and it has exactly one \(H\) coatom.

All distinctions here are distinctions in the hand rank-three classification.

## 4. Attachments cannot give one of the five templates

**PROVED.** A cover obtained by attaching a residual value to a class of \(A\) or \(B\) has a lower interval outside \(C_1,\ldots,C_5\).

There are two cases.

### 4.1 Attachment to an output of sum \(3c\)

The reduced cover presentation is
\[
W=c^3xe\uplus h,\qquad y=\{2c,3c+h\}.
\]
It has the realization
\[
\{cc,cxeh\}.
\]
Therefore it has the simple rank-three coatom \(\langle cxeh\rangle\).

Its group has at least three distinct values, so its lower interval is of type \(aabc\) or \(abcd\). Neither occurs in (8).

### 4.2 Attachment to an output of sum \(2c\)

Here
\[
W=c^3xe\uplus h,\qquad y=\{2c+h,3c\},
\]
with realizations
\[
\{ccc,xeh\},\qquad \{cch,cxe\}.
\tag{9}
\]

If \(h=c\), the only realization is \(\{ccc,cxe\}\). Indeed, there is no pair of sum \(3c\), so both classes must be triples, necessarily \(ccc,cxe\). Its formal family ideal has \(3\cdot5=15\) elements, with just the \(\Delta\) identification among proper families. Thus the interval has \(14\) elements, unlike every \(C_i\).

If \(h=x\) or \(h=e\), the coatom
\[
q(\{cc,xeh\})=q(\{xe,cch\})
\]
has type E of Theorem 9.13. This is excluded by (8).

Suppose finally that \(h\notin\{c,x,e\}\). That same coatom has type C, hence type \(T_{BC}\). In addition,
\[
q(\{ccc,xh\}),\qquad q(\{ccc,eh\})
\tag{10}
\]
are distinct \(H\) coatoms.

To see that each has just one representative, use Theorem 9.13. A second representative for a family consisting of \(ccc\) and a pair would require that pair to have sum \(2c\). In (10), this would force \(h=e\) or \(h=x\), respectively. Both are excluded.

Thus this cover has a \(T_{BC}\) coatom and at least two \(H\) coatoms. No row of (8) has that combination. ∎

## 5. Proof of the structural characterization

### 5.1 Necessity: \((\mathcal E)\Rightarrow\mathrm{U1}\)–\(\mathrm{U3}\)

**PROVED.**

(U1) is the first clause of \((\mathcal E)\).

If (U2) fails, attach the offending residual value to the corresponding class of a representative of \(t\). This produces a cover of \(t\). Section 4 shows that its lower interval is outside the five templates, contradicting \((\mathcal E)\).

For (U3), suppose a residual pair \(pq\ne cc\) of sum \(2c\) can be merged alongside \(t\). Its cover has presentation
\[
(c^3xe\uplus pq,\ \{2c,2c,3c\}).
\tag{11}
\]

Because \(p+q=2c\), a pair different from \(cc\) cannot contain \(c\). If it contains \(x\) or \(e\), it is \(xe\). Otherwise its two entries are new and distinct.

If \(pq\ne xe\), (11) has two distinct \(\Delta\) coatoms, with contents
\[
c^3xe,\qquad c^3pq.
\]
They are distinct by comparison of content. This contradicts the uniqueness of the \(\Delta\) coatom in (8).

If \(pq=xe\), its only realizations are
\[
\{ccc,xe,xe\},\qquad \{cc,cxe,xe\}.
\]
Their ideals have \(9\) and \(18\) elements, with intersection of size \(6\). Hence \(|D|=21\). The proper \(\Delta\) fibre and the top fibre each identify two representatives, so the interval has \(19\) elements. By (7), it is not a \(C_i\).

This proves (U3).

### 5.2 Sufficiency: \(\mathrm{U1}\)–\(\mathrm{U3}\Rightarrow(\mathcal E)\)

**PROVED.**

Take any cover of \(t\). By Lemma 1.1, it is obtained by one further merge from a prescribed representative of \(t\).

- Merging the two core outputs would put the core \(c^3xe\) into one class, contradicting (U1).
- Merging a core output with a residual value contradicts (U2).
- Therefore the merge is between two residual values \(p,q\).

Its reduced lower presentation is exactly (2). If \(p+q=2c\), (U3) makes \(pq=cc\), giving \(C_5\). Otherwise Sections 2–3 give \(C_1,C_2,C_3\), or \(C_4\), according to the stated sum and overlap cases.

Every cover therefore belongs to the five templates. ∎

### 5.3 Relation to the original definition of protection

There are two conclusions to distinguish.

**PROVED without the rank-four census:** equation (1), using the five-template formulation of Theorem 9.51(b).

**PROVED without the census:** (U1)–(U3) imply unprotectedness even when condition (b) is phrased as “every automorphism lifts.” Section 7 below constructs a nonlifting automorphism of each \(C_i\), so none of the covers supplied by (U1)–(U3) satisfies that version of (b).

**COMPUTER-ASSISTED in the current argument:** for the reverse implication with that latter formulation, one still needs to know that a cover outside the five templates has all automorphisms lifting. Proposition 9.43 supplies this. Merely proving that an attachment interval is outside the five templates does not independently prove that all its automorphisms lift.

That last distinction prevents an unconditional claim that the full original dependence on Proposition 9.43 has disappeared.

## 6. Consequences actually used in Theorems 9.63–9.84

The direction used is
\[
\text{unprotected}\ \Longrightarrow\ \mathrm{U1},\mathrm{U2},\mathrm{U3}.
\tag{12}
\]
The converse is not needed for the subsequent all-rank proof.

The following consequences have direct hand proofs from (U1)–(U3).

### 6.1 Literal members: (F1)

**PROVED.** If \(A\) or \(B\) packs into \(F\in D\), its two groups are whole members of \(F\).

Extend a packing into \(F\) to a packing into a realization \(R\). The two groups cannot lie in one class of \(R\), because that class would contain \(c^2xe\), contrary to (U1).

If either class were larger than the corresponding core group, its excess would contain a residual value attached to that group, contrary to (U2). Thus the two classes are exactly the core groups. The members of \(F\) containing them must consequently be those groups themselves.

In particular, every realization not beside \(t\) is
\[
A\uplus R_0\quad\text{or}\quad B\uplus R_0.
\tag{13}
\]

### 6.2 Frozen outputs and the residual upper interval

**PROVED.** The outputs \(2c,3c\) cannot participate in a further merge above \(t\).

A merge between those outputs contradicts (U1); a merge with any residual value contradicts (U2). An attempted larger merge would have such a first step.

Hence
\[
2c,3c\in y,\qquad y_0=y-\{2c,3c\},
\]
and cancellation of these fixed outputs gives
\[
[t,\hat1]\cong[W_0,y_0].
\tag{14}
\]

The residual pair is reduced and sum-free: its groups occur globally by adjoining \(A\), and its realization classes cannot be singletons because their sums are entries of \(y\), which are not values of \(W\).

For rank \(r\ge4\), its positive rank is \(r-3\). Reducedness gives
\[
r-2\le |W_0|\le2(r-3),
\]
and therefore
\[
r+3\le |W|\le2r-1.
\]

### 6.3 Frozen residual groups

**PROVED.** Let a member of a residual realization contain \(J\uplus U\), where \(U\ne\varnothing\) and
\[
\sigma(J)\in\{2c,3c\}.
\]
In \(B\uplus R_0\), exchange \(J\) with the core member having the same sum. The resulting realization attaches \(U\) to \(cc\) or \(cxe\), contradicting (U2).

Thus a residual subgroup of sum \(2c\) or \(3c\) is a whole member whenever it occurs in a residual realization. Consequently:

- \(cc\) always packs onto a whole residual member;
- no residual group contains \(ccc\);
- no residual group contains \(xe\), by (U3).

This proves the properties used in `branch.md:130–140` and Lemma 9.76 without an enumeration.

### 6.4 Normalization

**PROVED.** When a moved \(s\) satisfies the hypotheses above, replacing literal members
\[
A_s=\{ddd,uv\}
\quad\text{by}\quad
B_s=\{dd,duv\}
\]
preserves content and sums. It decreases the number of cube members by one. This is the termination argument in `branch.md:134–140` and in the normalization step of Theorem 9.68.

The additional assertion that the replacement preserves being beside \(t\) is the direct argument already written in `paper.md:699–701`; it uses the same literal-member property and the arithmetic uniqueness of the centre. No new finite input is required there.

### 6.5 Dependency distinction within `branch.md`

The proof of branch lifting itself, `branch.md`, Sections 1–6, does not use (U1)–(U3) in its induction. Their substantive use starts in Section 7, for the coordinate theorem.

Thus replacing Proposition 9.60 does not by itself replace the base of Theorem 9.63 or the separate inputs to its induction.

## 7. Hand proof of the six-class branch table

### 7.1 The admissible subposets

**PROVED.** In \(\Delta\), the only family containing \(A=u+m\) is \(A\) itself.

In each \(C_i\), the only such families are
\[
A,\qquad R_A=A+r.
\tag{15}
\]
This follows directly from the realization models in Section 3.

Delete these families and call the resulting down-set \(D_{\mathrm{adm}}\). Its sizes are immediately
\[
11,\ 22,\ 34,\ 30,\ 20,\ 17
\tag{16}
\]
for \(\Delta,C_1,\ldots,C_5\).

### 7.2 Automorphisms and their principal lifts

The following constructions give all interval automorphisms and lift their actions on \(D_{\mathrm{adm}}\).

**For \(\Delta\).**  
The ideal \(\downarrow B\) is \(B_1\times\mathsf M_3\). Arbitrarily permute the three outer atoms in \(\mathsf M_3\), and fix \(u\). This is an automorphism of \(D_{\mathrm{adm}}\) and descends to the corresponding permutation of the outer atoms in \(\Delta\).

The coatom \(u\), its atom \(k\), and the rank-two element \(g\) are fixed by every interval automorphism. The remaining action is precisely the permutation of the three outer atoms. Hence the group is \(S_3\).

**For \(C_1\).**  
Take the preceding construction times the independent residual pair \(r\). Fix \(u,u+r\). Again the group is \(S_3\).

**For \(C_2\).**  
The ideals
\[
D_B=\downarrow(k+g+r),\qquad
D_H=\downarrow(k+a+h)
\]
meet in \(\downarrow(k+a+r)\).

On \(D_B\), exchange \(m,b\) in the \(\mathsf M_3\) factor and fix \(a,k,r\). On \(D_H\), act identically. These actions agree on their intersection. Fix \(u,u+r\). The resulting automorphism of \(D_{\mathrm{adm}}\) preserves the quotient identifications, including (6), and moves the mark.

There is an independent involution exchanging the two subpairs \(xp,xq\) of \(h\), fixing \(r\), and acting identically on \(D_B\). This one extends to all of \(D\).

These involutions commute. They give \(C_2\times C_2\).

To see exhaustion, the unique \(\Delta\) coatom fixes \(k\) and preserves the three core outer atoms. The unique \(H\) coatom fixes \(r\). The remaining two atoms can only be exchanged. In the unique \(T_A\) coatom, \(a\) is distinguished among the core outer atoms by its rank-two incidences with those two remaining atoms. Thus only \(m,b\) can be exchanged.

**For \(C_3\).**  
Use the same construction exchanging \(m,b\) on \(D_B\) and fixing \(D_H,u,u+r\). Here \(\downarrow h\) is a Boolean square. Its distinguished atom \(r\) is fixed by the unique \(H\) coatom, so its other atom is fixed too. The rank-two incidence with that other atom distinguishes \(a\). The only possible nonidentity action is therefore the displayed exchange of \(m,b\).

**For \(C_4\).**  
The ideal \(\downarrow(k+g+a)\) is
\[
B_1\times\downarrow(g+a).
\]
Within \(\downarrow(g+a)\), exchange \(m,b\) and fix \(a\). This preserves its nine-element packing order. Fix \(u,u+a\).

The outer atom \(a\) is distinguished by the family \(a+a\); the atom \(k\) is distinguished by the unique \(\Delta\) coatom. Therefore only \(m,b\) can be exchanged.

**For \(C_5\).**  
The ideal \(\downarrow(k+k+g)\) is
\[
C_3\times\mathsf M_3.
\]
Permute the three outer atoms arbitrarily and fix \(u,u+k\).

The unique \(\Delta\) coatom distinguishes \(u\) from \(k+k\), although both rank-two families have only atom \(k\). The remaining possible action is exactly the outer \(S_3\).

In all six cases, the described atom action determines the remaining action. The lower-cover descriptions above distinguish any elements that have the same atom set.

### 7.3 Why these are principal lifts

Each constructed map is an order automorphism of the down-closed set \(D_{\mathrm{adm}}\) and commutes with the interval automorphism under \(q\). Restricting it to \(\downarrow f\) therefore gives a principal lift of every admissible \(f\).

An outer permutation fixing \(m\) extends over the deleted families (15), fixing \(A,R_A\). Thus the mark stabilizer lifts to the whole diagram.

Conversely, if the mark moves and \(A\preceq f\), a principal lift of \(f\) would restrict to one of \(A\). But \(A\) has six families below it, whereas \(B\) has ten. Its image must therefore be the small representative \(A'\) of the image \(\Delta\) element. Since \(k\) is fixed intrinsically, this forces mark to mark, a contradiction.

This proves the exact table:
\[
\begin{array}{c|r|r|r|r|r}
&|D|&|\operatorname{Aut}P|&
\text{mark-moving automorphisms}&
\text{admissible families per mover}&
|\operatorname{Aut}\mathcal Q|\\ \hline
\Delta&12&6&4&11&2\\
C_1&24&6&4&22&2\\
C_2&36&4&2&34&2\\
C_3&32&2&1&30&1\\
C_4&22&2&1&20&1\\
C_5&19&6&4&17&2
\end{array}
\tag{17}
\]

The entries of `branch.md:49–56` are therefore **PROVED by hand**.

### 7.4 Arbitrary presentations of the six intervals

The preceding proof is not restricted to their numerical representatives.

**PROVED.** Every reduced sum-free presentation of an interval isomorphic to one of the \(C_i\) has the corresponding diagram model of Section 3, with its actual mark.

Choose its unique \(\Delta\) coatom \(t\). Since the whole interval has rank four, its top is obtained by one merge above \(t\). Reducedness leaves just three possibilities:

1. merge the two core outputs: five entries;
2. attach one residual value: six entries;
3. merge a residual pair: seven entries.

Case 1 contains \(c^2xe\) and hence has an \(aabc\) coatom, excluded by (8). Case 2 is excluded by Section 4.

In case 3, Section 2 applies. A non-\(cc\) residual pair of sum \(2c\) gives either two \(\Delta\) coatoms or the nineteen-element interval of Section 5.1. Those are excluded. All remaining cases give exactly the five models of Section 3.

Their interval cardinalities \(22,32,28,20,17\) distinguish them. The product descriptions give a diagram isomorphism to the corresponding standard model, preserving the mark.

The rank-three case \(\Delta\) is covered by Theorem 9.27.

Thus an isomorphism between **arbitrary presentations** of any of the six classes reduces to the hand automorphism calculation above. For this part of the base proof, the appeal in `branch.md:43–45` to Theorem 9.30 and Proposition 9.32 can be removed.

What is not established here is that these six classes exhaust all possible obstructions among arbitrary rank-four intervals. That is the remaining global use of Proposition 9.43.

## 8. The \(C_5\) statement used in the coordinate theorem

**PROVED.** In \(C_5\), exactly one rank-three element has only one atom below it, and it is
\[
q(\{ccc,cc\}).
\tag{18}
\]

Indeed, the complete rank-three list is
\[
q(u+k),\qquad
q(k+k+p)\quad(p\in\{a,b,m\}),\qquad
t=q(k+g)=q(u+m).
\]
The first has only atom \(k\). Each of the next three has atoms \(k,p\), and \(t\) has all four core atoms.

Its sums are \(\{3c,2c\}\).

This replaces the finite check quoted in `branch.md:156`. Together with the cover classification, it also proves that a \(C_5\) cover at an element satisfying (U1)–(U3) is precisely the cover supplied by the residual pair \(cc\).

## 9. What remains computer-assisted

The changes justified above remove the need for:

- a computer check of the six-class table in `branch.md`, Section 2;
- its separate \(C_5\) check in Section 8;
- the rank-four list for the five-template structural equivalence (1);
- the rank-four list for the literal-member, frozen-output, residual-interval, and frozen-group consequences derived from (U1)–(U3);
- the catalogue-based transfer to a fixed presentation **within the six exceptional classes**.

They do not remove the following inputs.

| Remaining input | Where it is needed | Status after this work |
|---|---|---|
| Global rank-four isomorphism/lifting assertions of Proposition 9.43 | The rank-four base outside the six explicit models; Theorem 9.49; the mark-preservation conclusion of Theorem 9.51(b) for arbitrary presentations | **COMPUTER-ASSISTED** |
| Equivalence between “outside the five templates” and “all automorphisms lift,” for the original protection definition | The semantic reading of Proposition 9.60 and Theorem 9.51(b) | **COMPUTER-ASSISTED** |
| Finite part of Theorem 4.1, for \(n=4,5,6\) | Used in `lifting.md` and hence the higher-rank lifting arguments | **COMPUTER-ASSISTED** |
| Assertions (C1)–(C4) in `lifting.md:239–245` | Construction of formal images in the higher-rank lifting proof | **COMPUTER-ASSISTED** |
| Results imported from [P5] | Normalization, formal packing reconstruction, isomorphisms of normal forms | Retained as the permitted companion-paper input |

The first row can be isolated into two qualitative replacement targets:

1. an isomorphism between rank-four intervals outside the exceptional classes preserves the actual marks;
2. every mark-preserving isomorphism of reduced sum-free rank-four intervals lifts.

The 163-class count itself is unnecessary for these statements, but the current proofs of them still come from the classification.

The four assertions (C1)–(C4) are computations on explicit formal families, rather than on the 8,144-type census. They remain computational input nevertheless.

The rank-five, rank-six, and rank-seven enumerations are not needed for Theorem 9.84, as already stated in `paper.md:931`.

Therefore the answer to the final dependency question is:

\[
\boxed{\text{No: Theorem 9.84 is not yet reduced to hand proofs plus [P5].}}
\]

The remaining obstruction is broader than Proposition 9.60 and the two explicit finite checks in `branch.md`.

## 10. Independent finite verification

**NUMERICAL — corroboration only.** Two programs were written from multiset partitions and packing, without importing the existing enumeration or base-case programs.

`audit.py --verify` reconstructed all six numerical presentations and checked every pair consisting of an interval automorphism and a family. It verified the principal-lift criterion directly, including order preservation and the whole target principal ideal. The counts agree with (17); there were no disagreements.

The numbers of principal lifts verified were respectively
\[
68,\ 136,\ 140,\ 62,\ 42,\ 106.
\]

`local_check.py` checked:

- 170 reduced sum-free attachment presentations;
- 479 reduced sum-free residual-pair presentations;

in the range
\[
1\le c\le6,\qquad 1\le x<c,\qquad e=2c-x,
\]
\[
1\le h,p,q\le12,\qquad p\le q.
\]
It found no exception to the realization list or attachment obstructions.

These finite checks support the hand arguments; they are not their justification. No Lean process was run, and no claim of external novelty is made.