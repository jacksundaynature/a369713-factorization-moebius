# REQ-325: Aligning the marks

**General statement (A) remains unresolved. No counterexample to (A) was found.**

The results below establish (A) for explicit classes of unbounded rank:

- **PROVED:** intervals in which every marked element has the four-atom witness described in Section 2.
- **COMPUTER-ASSISTED:** intervals in which every marked element has a rank-four upper element outside the five exceptional classes of Proposition 9.43.
- **PROVED:** every interval isomorphic to
  \[
  F_{k_1}\times\cdots\times F_{k_s}\times Q,
  \]
  where
  \[
  F_k=\bigl[\{1,3^{\,2k+3},5\},\{6^{\,k+1},9\}\bigr],
  \]
  and \(Q\) has no lower interval of type \(\Delta\). The other presentation of the interval is arbitrary.

The first unsuccessful step in a broader argument is already false for an interval of rank four with fourteen elements: **absence of the four-atom witness does not imply that the mark can be moved.** This example and its complete verification appear in Section 6.

No argument below assumes (S).

## 1. The local structure of a marked element

Write
\[
\mathcal T(P)=\{t\in P:\operatorname{rk}(t)=3,\ [\hat0,t]\cong\Delta\}.
\]
This set is intrinsic to the poset. The mark \(m(t)\), however, initially depends on its arithmetic presentation.

**PROVED — Local normal form.** In any reduced sum-free presentation, a lower interval of type \(\Delta\) has, after removing unmerged blocks, the form
\[
W_0=c^3xe,\qquad y_0=\{2c,3c\},\qquad x+e=2c,
\]
where \(c,x,e\) are distinct. Its two realizations are
\[
\{ccc,xe\},\qquad \{cc,cxe\},
\]
and its mark is \(\langle xe\rangle\).

This follows from the rank-three classification: type D in Theorem 9.13 and the distinguishing table in Theorem 9.27. Proposition 9.40 applies this classification to lower intervals in arbitrary rank. The relevant source locations are paper 6, lines 308, 415 and 530.

Here is a useful presentation-independent notation for this eleven-element poset. Its atoms are
\[
a,\quad b_1,b_2,b_3.
\]
Its five rank-two elements are \(h,v,k_1,k_2,k_3\), with lower covers
\[
\begin{array}{c|c}
z&\mathrm{LC}(z)\\ \hline
h&\{a\}\\
k_i&\{a,b_i\}\\
v&\{b_1,b_2,b_3\}.
\end{array}
\]
The top \(t\) covers all five.

In the arithmetic normal form, take
\[
a=\langle cc\rangle,\qquad
(b_1,b_2,b_3)=(\langle cx\rangle,\langle ce\rangle,\langle xe\rangle).
\]
Then
\[
h=\langle ccc\rangle,\quad v=\langle cxe\rangle,\quad
k_i=[\{cc,b_i\}],
\]
where the last expression means the family containing \(cc\) and the pair representing \(b_i\). The mark is \(b_3\).

The atom \(a\) is intrinsically distinguished. Every permutation of the other three atoms, accompanied by the same permutation of the \(k_i\), is an automorphism. Thus
\[
\operatorname{Aut}(\Delta)\cong S_3.
\]

Notice that the \(k_i\) in this description are families of two pairs; they need not be simple elements.

## 2. A witness that determines the mark intrinsically

Let
\[
\Xi=V_{(2,1,1)}.
\]
Its rank sizes are \(1,4,5,1\), and the numbers of lower covers of its five coatoms are
\[
2,2,2,2,3.
\]
These distinguish it from \(\Delta\), whose corresponding numbers are \(1,2,2,2,3\).

**PROVED — Four-atom witness theorem.** Suppose \(t\in\mathcal T(P)\). If there is an element \(s\) such that
\[
[\hat0,s]\cong\Xi
\quad\text{and}\quad
\operatorname{At}(s)=\operatorname{At}(t),
\]
then the mark of \(t\) is determined by the abstract poset. Specifically, it is the unique atom below exactly two coatoms of \([\hat0,s]\).

In a presentation of the normal form from Section 1, such an \(s\) exists **if and only if**
\[
c^2xe\in M.
\]

**Proof.** The rank-three classification shows that a lower interval of type \(\Xi\) must be represented by one group of shape \((2,1,1)\). Write that group as \(d^2uv\).

The atoms below \(t\), as pairs of values, are
\[
cc,\ cx,\ ce,\ xe.
\]
The atoms below \(s\) are
\[
dd,\ du,\ dv,\ uv.
\]
Atoms correspond injectively to pairs by sum-freeness and Lemma 2.5. Equality of these two atom sets forces \(d=c\): each set has exactly one pair with equal entries. It then forces \(\{u,v\}=\{x,e\}\). Consequently \(s=\langle c^2xe\rangle\).

Conversely, if \(c^2xe\in M\), its lower interval is \(V_{(2,1,1)}\). There are no identifications in ranks at most two, and a simple top has only one representative.

The five coatoms below \(\langle c^2xe\rangle\) are
\[
\langle ccx\rangle,\quad
\langle cce\rangle,\quad
\langle cxe\rangle,\quad
[\{cc,xe\}],\quad
[\{cx,ce\}].
\]
The atoms \(cc,cx,ce\) each lie below three of these coatoms. The atom \(xe\) lies below exactly two. By Section 1, this last atom is the mark. The characterization is intrinsic, so every interval isomorphism preserves it. ∎

**PROVED — Consequence for (A).** If every \(t\in\mathcal T(P)\) has such a witness, every isomorphism from \(P\) to another reduced sum-free interval preserves all marks.

This applies to arbitrary rank and arbitrary presentations of the target.

## 3. A second protection criterion using rank four

Let \(C_1,\ldots,C_5\) denote the five exceptional rank-four interval classes in Proposition 9.43, paper 6, lines 536–547.

**COMPUTER-ASSISTED — Rank-four witness criterion.** Suppose \(t\in\mathcal T(P)\) lies below a rank-four element \(z\), and
\[
[\hat0,z]\not\cong C_i\qquad(1\le i\le5).
\]
Then every interval isomorphism preserves the mark at \(t\).

**Proof, with the finite dependencies explicit.** The lower interval below \(z\) is a reduced sum-free interval after removing unmerged blocks, by Proposition 9.40. It is not value-injective, because it contains the two representatives of \(t\).

The rank-four classification and Proposition 9.32 provide a local gluing between any two presentations of this lower interval. Hence there is at least one mark-preserving isomorphism between them. Every other isomorphism differs from it by an automorphism. Outside \(C_1,\ldots,C_5\), every automorphism lifts, and therefore preserves marks, by Proposition 9.43. Restricting the original isomorphism to \([\hat0,z]\) proves the claim. ∎

The dependence on the finite rank-four classification is why this is labelled COMPUTER-ASSISTED rather than PROVED.

In particular, **(A) holds in every rank whenever every \(\Delta\) element has at least one rank-four upper element outside these five classes.**

## 4. An explicit family with a movable mark

The following gives an unbounded-rank class in which the mark is not intrinsically fixed, but can always be aligned.

**PROVED — Family theorem.** For every \(k\ge0\), let
\[
F_k=\bigl[\{1,3^{\,2k+3},5\},\{6^{\,k+1},9\}\bigr].
\]
Then:

1. \(F_k\) has rank \(k+3\) and \(6k+11\) elements.
2. It has exactly one element whose lower interval is \(\Delta\).
3. There is an \(S_3\) action fixing that element and acting transitively on its three possible marked atoms.
4. Consequently, (A) holds between **any two reduced sum-free presentations of the abstract poset \(F_k\)**.

The family occurs in Theorem 9.5. Here is a direct proof of the structure needed for alignment.

### 4.1. Realizations and elements

Put \(c=3,x=1,e=5\), and set
\[
b_1=cx,\qquad b_2=ce,\qquad b_3=xe.
\]

A class of sum \(6\) is \(cc\) or \(xe\); a class of sum \(9\) is \(ccc\) or \(cxe\). Since \(x,e\) occur once each, the only realizations are
\[
R_A=\{ccc,xe,(cc)^k\},\qquad
R_B=\{cxe,(cc)^{k+1}\}.
\]
All classes have size at least two. The possible group sums are \(4,6,8,9\), none of which is a value of \(W\), so the pair is reduced and sum-free.

The distinct interval elements are
\[
\begin{array}{c|c|c}
\text{notation}&\text{representative}&\text{range}\\ \hline
A_j&(cc)^j&0\le j\le k+1\\
H_j&ccc+(cc)^j&0\le j\le k\\
B_{i,j}&b_i+(cc)^j&1\le i\le3,\ 0\le j\le k+1\\
V_j&cxe+(cc)^j&0\le j\le k+1.
\end{array}
\]
Brackets denoting evaluation are understood in this table.

The additional families \(ccc+xe+(cc)^j\), for \(0\le j\le k\), evaluate to \(V_{j+1}\), because \(x+e=2c\).

These are all identifications. Indeed:

- If neither \(x\) nor \(e\) is merged, the family is an \(A_j\) or \(H_j\).
- If exactly one is merged, its merged sum is \(4\) or \(8\), distinguishing the two corresponding \(B\) columns.
- If both are merged, the possibilities are \(xe+(cc)^j\), \(cxe+(cc)^j\), and \(ccc+xe+(cc)^j\). Their contents and sum multisets give precisely the displayed identifications.

Thus the number of elements is
\[
(k+2)+(k+1)+3(k+2)+(k+2)=6k+11.
\]

### 4.2. Complete cover description

The lower covers are
\[
\begin{array}{c|l}
\text{element}&\text{lower covers}\\ \hline
A_j&A_{j-1}\quad(j>0)\\
H_j&A_{j+1},\quad H_{j-1}\ (j>0)\\
B_{i,j}&A_j,\quad B_{i,j-1}\ (j>0)\\
V_j&B_{1,j},B_{2,j},B_{3,j},\quad
V_{j-1},H_{j-1}\ (j>0).
\end{array}
\]
Here \(A_0\) has no lower cover, and terms with negative subscripts are omitted.

These lists follow by splitting one group in each representative. For \(V_j\), \(j>0\), its second representative supplies the additional lower cover \(H_{j-1}\). The top is \(V_{k+1}\), of rank \(k+3\).

Every permutation \(\sigma\in S_3\) therefore gives an automorphism
\[
B_{i,j}\longmapsto B_{\sigma(i),j},
\]
fixing all \(A_j,H_j,V_j\).

The element \(V_1\) has lower interval \(\Delta\). Every other rank-three element has at most two atoms below it, so \(V_1\) is the only such element. Its mark is \(B_{3,0}\), and its three possible marked atoms form one \(S_3\) orbit.

Given an isomorphism \(\beta:F_k\to P'\), pull the target mark back through \(\beta\). It is one of these three atoms. Choose an automorphism \(g\) carrying \(B_{3,0}\) to that atom. Then \(\beta g\) preserves the mark. This proves (A), without any assumption about the presentation of \(P'\). ∎

A transposition of two columns moves exactly
\[
2(k+2)
\]
elements. Thus the correction need not have rank-independent bounded support.

### 4.3. Several marks: a product theorem

**PROVED — Product alignment theorem.** Suppose
\[
P\cong F_{k_1}\times\cdots\times F_{k_s}\times Q,
\]
where \(Q\) is a finite bounded graded poset with no lower interval of type \(\Delta\). If \(P\) and \(P'\) are reduced sum-free intervals and \(P\cong P'\), some isomorphism \(P\to P'\) preserves every mark.

**Proof.** First, \(\Delta\) is directly indecomposable. A nontrivial product of bounded graded posets of total rank three has a rank-one factor and a rank-two factor. If the rank-two factor has \(d\) middle elements, the product has \(d+1\) atoms and \(d+1\) coatoms. But \(\Delta\) has four atoms and five coatoms.

A lower interval in a product is the product of the coordinate lower intervals. Consequently, a \(\Delta\) lower interval can have only one nonzero coordinate. By the family theorem, the \(\Delta\) elements of \(P\) are exactly the \(s\) coordinate copies of \(V_1\).

Start with any isomorphism \(\beta:P\to P'\). At each of these elements, the pulled-back target mark is one of the three outer atoms in that coordinate. Choose the required column permutation in each \(F_{k_i}\). These coordinate automorphisms commute and fix all the \(\Delta\) elements. Their product \(g\) therefore makes \(\beta g\) preserve every mark. ∎

This gives arbitrarily many marks in arbitrarily high rank. Arithmetic examples are obtained by placing the factors in disjoint coordinate sets of nonnegative vectors; realizations and evaluation then decompose coordinatewise.

## 5. Exact criteria for extending a proposed swap

### 5.1. A swap supported inside one \(\Delta\) ideal

Let \(I=[\hat0,t]\cong\Delta\), with notation from Section 1. For \(z\in I\), define its exterior upper set by
\[
U_I(z)=\{w\in P\setminus I:z<w\}.
\]

**PROVED — Four-point extension criterion.** The permutation
\[
b_i\leftrightarrow b_j,\qquad k_i\leftrightarrow k_j,
\]
fixing every other element of \(P\), is an automorphism if and only if
\[
U_I(b_i)=U_I(b_j)
\quad\text{and}\quad
U_I(k_i)=U_I(k_j).
\]

**Proof.** Inside \(I\), the permutation is an automorphism. Outside \(I\), it is the identity. Since \(I\) is an order ideal, no exterior element lies below an element of \(I\). Thus the only remaining comparisons to check are those from the four moved elements to exterior elements. Their preservation is exactly the two stated equalities. ∎

Corrections satisfying this criterion commute whenever their supports are disjoint. The criterion does **not** assert that such corrections always exist.

### 5.2. Propagation through higher ranks

For a set \(L\) of rank-\((r-1)\) elements, put
\[
C_r(L)=\{z:\operatorname{rk}(z)=r,\ \mathrm{LC}(z)=L\}.
\]

**PROVED — Extension by lower-cover classes.** Suppose an isomorphism has already been defined on ranks below \(r\). It extends through rank \(r\) if and only if
\[
|C_r(L)|=|C_r'(f(L))|
\]
for every \(L\). When the cardinalities agree, an arbitrary bijection between each corresponding pair of classes gives such an extension.

**Proof.** Every extension must map precisely the elements with lower-cover set \(L\) to those with lower-cover set \(f(L)\), proving necessity. Conversely, the chosen bijections preserve every cover ending in rank \(r\), and therefore preserve the order on the truncated posets. ∎

For sum-free intervals, Theorem 3.5 implies
\[
|C_r(L)|\le2\qquad(r\ge2):
\]
there is at most one simple and at most one non-simple element with a given lower-cover set. Therefore, after choosing the atom permutation, extension is a finite search with forced steps and binary choices at twin pairs.

A failed branch has an exact certificate: the first rank \(r\) and lower-cover set \(L\) for which the cardinalities differ. This is the obstruction used below.

## 6. The first failed generalization

Consider the attempted assertion:

> If \(t\) has no \(\Xi\) witness, all three possible marked atoms at \(t\) lie in one automorphism orbit.

**PROVED — This assertion is false, already in rank four.**

Take
\[
P_{14}=\bigl[\{1,3^4,5\},\{9,9\}\bigr].
\]
Its unique realization is
\[
\{333,135\}.
\]
Indeed, a class of sum \(9\) must be \(333\) or \(135\), and the unique entries \(1,5\) force one class of each kind.

Use
\[
a=\langle33\rangle,\quad b=\langle13\rangle,\quad
d=\langle35\rangle,\quad m=\langle15\rangle,
\]
and
\[
h=\langle333\rangle,\quad v=\langle135\rangle,\quad
k_i=[\{33,i\}]\quad(i=b,d,m).
\]

The families below the realization form \(C_3\times M_3\), with fifteen elements. Exactly two are identified:
\[
[\{333,15\}]=[\{33,135\}]=t.
\]
There are no identifications in ranks at most two; these are the only two equivalent rank-three families; and the top has its unique realization. Hence \(P_{14}\) has rank sizes
\[
1,\ 4,\ 5,\ 3,\ 1.
\]

The lower interval of \(t\) is \(\Delta\), with mark \(m\). The other two rank-three elements are
\[
u_b=[\{333,13\}],\qquad u_d=[\{333,35\}],
\]
and
\[
\mathrm{LC}(u_b)=\{h,k_b\},\qquad
\mathrm{LC}(u_d)=\{h,k_d\}.
\]

Thus \(m\) is the unique outer atom below neither \(u_b\) nor \(u_d\). Every automorphism fixes it. The only possible nontrivial automorphism exchanges \(b,d\), together with their corresponding elements, and this exchange exists. Therefore
\[
|\operatorname{Aut}(P_{14})|=2,
\]
and the mark orbit has size one.

There is no \(\Xi\) witness: every group lies inside \(333\) or \(135\), so \(3315\notin M\).

The first propagation failure is explicit. Trying to exchange \(m\) and \(b\) forces \(k_m\leftrightarrow k_b\). At rank three, \(u_b\) would need an image with lower-cover set
\[
\{h,k_m\}.
\]
No such element exists: \(t\) has five lower covers, not these two. The same argument excludes exchanging \(m,d\).

This is rank-minimal: below rank three there are no marks, and a rank-three interval containing a \(\Delta\) element is \(\Delta\) itself, where all three candidates are interchangeable. The regenerated rank-four catalogue also makes fourteen the smallest size of an unshielded rigid example in rank four.

The simple-group incidence information does not detect this obstruction. Both \(\Delta\) and \(P_{14}\) have exactly
\[
M=\{33,333,13,35,15,135\}.
\]
Each of \(13,35,15\) is contained only in itself and \(135\). The distinction comes from families that can be packed together.

This is **not a counterexample to (A)**. It refutes the proposed free-swap step.

There is a separate failure of the “fix everything outside \(\Delta\)” strategy even when full correction is possible. In \(F_1\), a mark-changing column transposition must exchange all three pairs
\[
B_{i,0}\leftrightarrow B_{j,0},\quad
B_{i,1}\leftrightarrow B_{j,1},\quad
B_{i,2}\leftrightarrow B_{j,2}.
\]
Restricting it to the first four elements breaks the covers of \(B_{i,2}\). The correct extension moves six elements.

## 7. Computational verification

**COMPUTER-ASSISTED, conditional on the published catalogue completeness argument.** I regenerated the rank-five types using the supplied enumerator and type converter, copied into the working directory:

| \(|W|\) | Types regenerated |
|---:|---:|
| 6 | 1,216 |
| 7 | 2,499 |
| 8 | 3,968 |
| 9 | 5,913 |
| 10 | 2,330 |
| **Total** | **15,926** |

The subsequent interval construction was independent of `diag.py`: families were generated by repeated group splitting, quotient covers were reconstructed from the listed fibres, and isomorphisms were searched by matching lower-cover sets.

| Check | Result |
|---|---:|
| Types containing a \(\Delta\) element | 520 |
| \(\Delta\)-element occurrences across those types | 568 |
| Interval classes containing \(\Delta\) | 342 |
| Four-atom witness occurrences | 69 |
| Four-point extension tests | 1,704 |
| Successful four-point swaps moving the actual mark | 0 |
| Automorphisms enumerated across the 520 types | 2,370 |
| Automorphisms not preserving all marks | 746 |
| Mark-preserving comparisons connecting presentations within their classes | 178 |
| Classes with a mark-moving automorphism | 50 |

Every comparison between two presentations assigned to the same marked interval class found a mark-preserving isomorphism. Thus (A) was checked directly on the regenerated list, without using (S).

Additional checks were:

- All **1,421,885** lower-cover classes in ranks two through five of the 15,926 types had multiplicity at most two.
- The rank-four witness criterion was tested on **1,195** lower intervals. It protected **333** of the 568 marked-element occurrences; all marks were protected in **296** of the 520 marked types. There was no disagreement on **1,271** cross-presentation isomorphisms.
- The complete cover formulas for \(F_k\) were checked numerically for \(0\le k\le6\), covering ranks three through nine.
- All five rank-five product classes covered by Section 4 were matched to the catalogue: their sizes are \(23,33,34,44,55\).
- A rank-six copy of \(F_0\times F_0\) had 121 elements, 72 automorphisms, and an orbit containing all nine choices of its two marks.

### Several marked elements

Among the 342 marked rank-five interval classes:

| Number of \(\Delta\) elements | Classes |
|---:|---:|
| 1 | 305 |
| 2 | 36 |
| 3 | 1 |

For the 37 classes with several \(\Delta\) elements, I examined the subgroup fixing those elements individually. In 36 classes it fixed every mark. In the remaining class, one mark was fixed and the other had an orbit of size two.

Consequently, **rank five supplies no example with two simultaneously movable marks under this subgroup**. Its lack of an observed interaction obstruction is therefore a limited test of simultaneous correction.

The number 50, together with the support range \(8\)–\(20\), matches **rank five alone**. There are additionally the one mark-moving class in rank three and five in rank four.

### Reproducible scratch files

The working directory contains:

- `audit.py`: independent quotient construction, automorphisms, witnesses and four-point tests;
- `examples.py`: numeric realizations and the complete \(F_k\) cover checks;
- `propagation.py`: lower-cover multiplicities and the fourteen-element obstruction;
- `protected.py`: rank-four witness tests;
- `product_checks.py` and `interactions.py`: product and simultaneous-orbit checks;
- JSON results in `out/`.

The enumeration was reused, not independently rewritten. These computations therefore do not constitute a second independent proof of catalogue completeness.

## 8. The exact remaining obstruction

For rank at least four, define the intrinsic subset
\[
\mathcal U(P)\subseteq\mathcal T(P)
\]
by putting \(t\in\mathcal U(P)\) exactly when:

1. no \(\Xi\) element has the same atom set as \(t\); and
2. every rank-four \(z\ge t\) has lower interval belonging to \(C_1,\ldots,C_5\).

**PROVED / COMPUTER-ASSISTED reduction.** Every interval isomorphism already preserves the marks outside \(\mathcal U(P)\), by Sections 2 and 3. Thus only the marks on this explicitly described subset require correction.

Fix an initial isomorphism \(\beta:P\to P'\), and pull the target marking back to \(P\):
\[
n(t)=\beta^{-1}\bigl(m'(\beta(t))\bigr).
\]
The unresolved task is to find an automorphism \(g\) such that
\[
g(m(t))=n(g(t))\qquad(t\in\mathcal U(P)).
\]
The lower-cover extension criterion gives an exact finite search for such a \(g\), with binary choices after the atom permutation has been selected. What is missing is a proof that the search must succeed for two markings arising from arithmetic presentations.

The following stronger steps remain unproved:

- **CONJECTURE:** arithmetic realizability excludes two markings on different automorphism orbits, even with just one unprotected \(\Delta\) element.
- **CONJECTURE:** individually possible corrections can always be made simultaneously when several unprotected elements occur.
- **Unproved:** the atom-transposition behavior observed in rank five persists in higher rank.
- **Unproved:** correction can always be arranged while fixing every \(\Delta\) element individually.

In particular, this report does **not** reduce the general problem solely to interactions between several marks. The general one-mark case remains open outside the established classes.

## 9. What to try next

1. **Target rank-six intervals with two movable marks and no relevant product decomposition.** Rank five barely tests simultaneous motion. For the subgroup fixing the \(\Delta\) elements, compare the orbit of the complete mark tuple with the product of its individual coordinate orbits. A discrepancy isolates a concrete compatibility obstruction, although two realizable markings are still needed to refute (A).

2. **Enumerate alternative presentations against failed propagation certificates.** For a proposed change of mark, retain the first missing lower-cover class. Ask whether another arithmetic presentation of the same abstract interval can select that mark. A proof that it cannot would repair the argument; a realizable selection would produce a counterexample.

3. **Exploit the five-class restriction above an unprotected element.** Every rank-four extension above it must be exceptional. Classifying how these extensions overlap is a more constrained next problem than comparing arbitrary groups in \(M\).

No network or prohibited folders were accessed, no Lean process was run, and no novelty claim is made. The local verification date was 2026-12-22 JST.

The sandbox rejected the requested priority change with `nice: setpriority: Operation not permitted`; no privilege escalation was attempted. One premature conversion attempt read unfinished enumeration output and failed; it was discarded and rerun after enumeration ended. That overlap did not strictly maintain the requested process cap when wrapper and worker processes are counted. The accepted computational stages completed successfully under per-job time limits of 590 seconds.
