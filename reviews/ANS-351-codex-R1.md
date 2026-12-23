# REQ-351: mark-preserving rank-four isomorphisms lift

**PROVED, using the retained results of [P5] and the hand reductions in ANS-349 and ANS-350.** R1 holds: the lift over the proper part maps realization boundaries onto realization boundaries.

The proof below replaces the rank-four census by a small boundary calculation. Its cases and their exhaustion are given explicitly. Computation was used to check that calculation independently; it is not an additional premise of the proof.

Consequently, **Theorem 9.84 reduces to hand arguments plus the retained results of [P5]**. This does not remove computations internal to [P5], or constitute a Lean formalization of Theorem 9.84.

No network access was used.

## 1. Statement and notation

Write \(U\) for the poset of formal families. A group is a multiset of at least two colours, and a family is a multiset of groups, ordered by packing. Put
\[
C(F)=\biguplus_{G\in F}G,\qquad
\operatorname{rk}F=\sum_{G\in F}(|G|-1).
\]
Write \(\partial F\) for the **set** of lower covers of \(F\).

In this answer, \([G_1,\ldots,G_s]\) denotes a formal family. Thus \([aaa]\), \([aa,aa]\), and \([aaa,aa]\) are three different families.

Let
\[
\beta:P=[W,y]\longrightarrow P'=[W',y']
\]
be a mark-preserving isomorphism between reduced sum-free intervals of rank four. The hand rank-three classification and uniqueness and gluing of lifts give
\[
\alpha^-:D^-\longrightarrow D'^-,
\qquad q'\alpha^-=\beta q.
\tag{1}
\]
This is the reduction already established in ANS-350, Section 5.

We prove
\[
\boxed{\quad
\alpha^-\{\partial R:R\in\operatorname{Real}(y)\}
=
\{\partial R':R'\in\operatorname{Real}(y')\}.
\quad}
\tag{2}
\]
Theorem 9.41(3) then extends \(\alpha^-\) over the top.

The retained inputs are:

- the hand rank-three classification and its marked \(\Delta\) model;
- Theorem 9.41;
- Theorem 4.1 with the hand replacement supplied by ANS-350;
- normalization, classification of principal ideals, and twins from [P5];
- Lemma A and the rank-three lemmas M, T, D, V, S of `lifting.md`;
- the hand proof of (C1) in ANS-350, Section 4.2.

We do **not** use Proposition 9.43, the rank-four census, Theorem 9.84, or invariance of the realization count.

## 2. Preliminary cases

### 2.1 An endpoint with one output

**PROVED.** If \(|y|=1\) or \(|y'|=1\), then \(\beta\) lifts.

Suppose \(|y|=1\). The source has the unique realization \([W]\), with \(|W|=5\).

If \(|y'|=1\), the target also has one realization. Their boundaries are respectively all of \(D_3\) and \(D'_3\), so (1) maps one boundary onto the other.

If \(|y'|\ge2\), Theorem 4.1 permits only
\[
W=a^4b,\qquad R'=[uu,uuuv].
\]
That target presentation has a unique realization: its output \(2u\) can only be realized by \(uu\). A different group of that sum either forces equality of distinct values or makes a nontrivial subgroup sum to a value of \(W'\), contrary to sum-freeness.

Again, both boundaries are their entire rank-three layers. Apply the same argument to \(\beta^{-1}\) for the other direction.

Henceforth assume \(|y|,|y'|\ge2\).

### 2.2 A realization with one atom below it

**PROVED.** If either interval has a realization \(R\) whose principal ideal has one atom, then \(\beta\) lifts.

If a member of \(R\) has at least three entries, its pairs must all equal one square \(aa\). Every member of \(R\) is consequently a power of \(a\), and \(W\) is monochromatic. Such a presentation has a unique realization and is value-injective.

Otherwise \(R=g^4\), for one pair \(g\). If \(g=ab\), \(a\ne b\), a class of sum \(a+b\) different from \(ab\) would have to be a pure power, say \(a^k\). Then
\[
b=(k-1)a.
\]
For \(k=2\) this identifies \(a,b\); for \(k\ge3\), a subgroup of \(a^k\) sums to \(b\in W\), violating sum-freeness. Thus the realization is unique and the interval has one atom.

Conversely, in any reduced sum-free presentation with one interval atom, all pairs in all realizations are that same formal pair, by Lemma 2.5. The preceding argument shows that its realization is unique and its diagram is value-injective.

An isomorphic target also has one atom, so both diagrams are the intervals themselves. This proves the assertion.

These cases include the potentially troublesome normal families
\[
[aaaa,aa],\qquad [aaa,aaa],\qquad [aaa,aa,aa].
\tag{3}
\]

## 3. Seven small families

The following are the only other normal rank-four families needed for the exceptional boundary calculation:
\[
\begin{array}{c|l}
T_1 &[aa,aaab]\\
T_2 &[aa,aabb]\\
T_3 &[aa,aabc]\\
T_4 &[aaa,aab]\\
T_5 &[aab,aab]\\
T_6 &[aab,aac]\\
T_7 &[aab,abb].
\end{array}
\tag{4}
\]
Different letters denote different colours.

### 3.1 Which presentations have additional realizations?

**PROVED.** If a realization is one of (4), it is the only realization, except that \(T_3\) has exactly one additional realization when
\[
b+c=2a.
\]
In that case
\[
W=a^4bc,\qquad y=\{2a,4a\},
\qquad
\operatorname{Real}(y)=\{[aa,aabc],[aaaa,bc]\}.
\tag{5}
\]

Here are the checks.

- For \(T_1\), a class of sum \(2a\) is necessarily \(aa\).
- For \(T_2\), the same conclusion holds. The only additional possibility in the comparison is \(a=2b\), excluded because \(bb\in M\).
- For \(T_3\), a class of sum \(2a\) can only be \(aa\), or \(bc\) with \(b+c=2a\). A class \(abc\) of that sum would give \(b+c=a\), forbidden because \(bc\in M\). Larger classes are excluded by positivity or the same sum-free condition. This gives precisely (5).
- For \(T_4\), the class not containing \(b\) is \(a^k\), \(2\le k\le4\). Either \(k=3\), giving the displayed realization, or
  \[
  b=(k-2)a,
  \]
  which is impossible or violates sum-freeness.
- For \(T_5\), a class \(a^u b^v\) of sum \(2a+b\) satisfies
  \[
  (u-2)a=(1-v)b,\qquad 0\le v\le2.
  \]
  For \(v=1\), \(u=2\). For \(v=0,2\), the alternatives force equality of colours or \(b=2a\), excluded by \(aa\in M\).
- For \(T_6\), the class sizes are \(4+2\) or \(3+3\). A different division forces one of
  \[
  b=a,\quad c=a,\quad b=2a,\quad c=2a,\quad b=a+c,\quad c=a+b.
  \]
  These are excluded by distinctness and sum-freeness, using \(aa,ab,ac\in M\).
- For \(T_7\), comparing a class \(a^u b^v\) with \(2a+b\), where \(u,v\le3\), leaves only \(aab\). The alternatives force \(a=b\), \(a=2b\), or \(b=2a\), and \(aa,bb\in M\) exclude the latter two.

All comparisons are valid for vector values: they use cancellation and positivity of nonempty sums.

### 3.2 The complete small boundary table

Let
\[
\gamma:\downarrow T_i\setminus\{T_i\}\longrightarrow J\subset U
\]
be an order isomorphism onto a down-set, and put
\[
B=\gamma(\partial T_i).
\]
Up to renaming target colours, the following table gives all possibilities for \(B\).

The last column lists **all** rank-four families \(F\) satisfying \(\partial F\subseteq B\). An asterisk means \(\partial F=B\).

| Source | Row | \(B\) | Rank-four candidates |
|---|---:|---|---|
| \(T_1\) | 1 | \([aa,aa,ab], [aa,aaa], [aa,aab], [aaab]\) | \([aa,aaab]^*, [aaa,aaa]\) |
| \(T_1\) | 2 | \([aa,aa,ab], [aa,aab], [aaaa], [aaab]\) | none |
| \(T_1\) | 3 | \([aa,aaa], [aa,aab], [aaa,ab], [aaab]\) | \([aaa,aaa], [aaa,aab]\) |
| \(T_1\) | 4 | \([aa,aab], [aaa,ab], [aaaa], [aaab]\) | \([aaaab]^*\) |
| \(T_2\) | 1 | \([aa,aa,bb], [aa,aab], [aa,ab,ab], [aa,abb], [aabb]\) | \([aa,aabb]^*\) |
| \(T_2\) | 2 | \([aa,ab,ab], [aa,abb], [aaa,bb], [aaab], [aabb]\) | none |
| \(T_3\) | 1 | \([aa,aa,bc], [aa,aab], [aa,aac], [aa,ab,ac], [aa,abc], [aabc]\) | \([aa,aabc]^*\) |
| \(T_3\) | 2 | \([aa,ab,ac], [aa,abc], [aaa,bc], [aaab], [aaac], [aabc]\) | none |
| \(T_4\) | 1 | \([aa,aa,ab], [aa,aaa], [aaab]\) | \([aaa,aaa]\) |
| \(T_4\) | 2 | \([aa,aa,ab], [aaaa], [aaab]\) | none |
| \(T_4\) | 3 | \([aa,aaa], [aa,aab], [aaa,ab]\) | \([aaa,aaa], [aaa,aab]^*\) |
| \(T_4\) | 4 | \([aa,aab], [aaa,ab], [aaaa]\) | none |
| \(T_5\) | 1 | \([aa,aab], [aab,ab]\) | \([aab,aab]^*\) |
| \(T_5\) | 2 | \([aaab], [aab,ab]\) | none |
| Each of \(T_6,T_7\) | 1 | \([aa,aab], [aa,aac], [aab,ac], [aac,ab]\) | \([aab,aac]^*\) |
| Each of \(T_6,T_7\) | 2 | \([aa,abb], [aab,ab], [aab,bb], [ab,abb]\) | \([aab,abb]^*\) |
| Each of \(T_6,T_7\) | 3 | \([aaab], [aaac], [aab,ac], [aac,ab]\) | none |

There are twenty source-row cases: the last three rows apply to each of two sources.

#### Hand exhaustion of the table

The table follows from the twin classification and the cover rule, as follows.

**For \(T_2,T_3\).** Restrict \(\gamma\) to the proper element \([aabb]\) or \([aabc]\). By [P5, Lemma 6.2], its image and all its simple divisors have simple images, induced by a colour bijection. Rename target colours so that these images are unchanged.

Every rank-two element is then fixed except possibly
\[
[aa,aa]\longmapsto[aaa].
\]
For example, \([aa,ab]\) cannot map to \([aab]\), because the latter is already the image of the distinct source element \([aab]\). The two choices for \([aa,aa]\) determine exactly the two displayed rows, by their lower-cover sets.

**For \(T_1,T_4\).** Their proper ideals contain both twin pairs
\[
[aaa],\ [aa,aa],
\qquad
[aab],\ [aa,ab].
\tag{6}
\]
The first forces the atom \(aa\) to map to a square. The second forces the other atom to be the corresponding nonsquare \(ab\). Thus target colours can be named as in (6).

The element \([aa,ab]\) cannot map to \([aab]\). Indeed, there is a rank-three source element with exactly two lower covers, one of which is \([aa,ab]\):

- use \([aa,aa,ab]\) for \(T_1\);
- use \([aaa,ab]\) for \(T_4\).

Every upper cover of a simple \(aab\) has at least three lower covers. This excludes that image.

There remain precisely two independent choices:

1. whether \([aaa]\) and \([aa,aa]\) are exchanged;
2. whether the element with lower covers \(\{[aaa],[aa,aa]\}\) maps to \([aaaa]\) or \([aaa,aa]\).

The four choices give the four rows displayed for each source. All other rank-three images are determined by their lower-cover sets.

**For \(T_5\).** The two distinct rank-two elements \([aab]\) and \([aa,ab]\) are twins. Their images therefore force the two atoms to be a square and its associated nonsquare. Interchanging these two rank-two twins does not change either coatom's lower-cover set.

The doubled nonsquare cannot become a cube. The doubled square can remain doubled or become a cube. These are exactly the two rows.

**For \(T_6,T_7\).** Their proper ideals have the same abstract incidence description. Name the three atoms \(p,q,r\), with twin pairs above \(\{p,q\}\) and \(\{p,r\}\), and a doubled element above \(p\).

Two pairs admit a simple rank-two twin exactly when they are a square and its associated nonsquare. There are therefore just two target atom arrangements:
\[
(p,q,r)=(aa,ab,ac)
\quad\text{or}\quad
(p,q,r)=(ab,aa,bb).
\tag{7}
\]
In the first, the doubled \(p\) may become a cube or remain doubled; in the second it remains doubled. These give the three rows.

For completeness, exchanging only one of the two rank-two twin pairs is impossible. One rank-three image would then have two different simple rank-two lower covers of shape \((2,1)\) and exactly three lower covers. No rank-three family has that combination: the simple three-cover shape \((3,1)\) has a cube among its simple lower covers, and a nonsimple triple-plus-pair has only one simple rank-two lower cover. Exchanging both twin pairs leaves the displayed boundary set unchanged.

**Checking the candidate column.** For each row, take an upper cover of a member of \(B\), using exactly the three permitted operations:
\[
\text{add a pair},\qquad
\text{add one colour to a member},\qquad
\text{merge two members}.
\tag{8}
\]
Retain it exactly when all its lower covers lie in \(B\). These operations give the last column.

This is a bounded hand calculation: every colour of a candidate \(F\) occurs in an atom below some member of \(\partial F\), so no unlisted colour can enter the calculation. The displayed boundaries use at most three colours. Formula (8), together with the split rule for lower covers, exhausts the candidates.

### 3.3 Consequence when the realization is unique

**PROVED.** If a source presentation has a unique realization \(T_i\), then \(\beta\) lifts.

Here
\[
D_3=\partial T_i,\qquad D'_3=B.
\]
Every target realization is one of the candidates in its table row, and its boundary must contribute to covering all of \(B\).

Every row without an asterisk is impossible:

- most have no candidate;
- in row \(T_1\)-3, no candidate has \([aaab]\) below it;
- in row \(T_4\)-1, the sole candidate misses two members of \(B\).

In each remaining row there is one full candidate. The only possible additional candidate is \([aaa,aaa]\), in rows \(T_1\)-1 and \(T_4\)-3. Its content is \(a^6\), whereas the full candidate has content \(a^5b\). They cannot both be realizations of the same presentation, since \(a\ne b\).

Thus the target has exactly the full candidate as its realization, and its boundary is \(B\).

### 3.4 The marked \(T_3\) presentation

It remains to consider (5). Its proper diagram contains the marked \(\Delta\) fibre
\[
[aaa,bc]\approx[aa,abc].
\tag{9}
\]
The mark is \(bc\).

Restrict \(\alpha^-\) to \(\downarrow T_3\setminus\{T_3\}\). After a target colour renaming, the restriction to \([aabc]\) is the identity, as in the table proof. The only possible nonstandard choice is
\[
[aa,aa]\longmapsto[aaa].
\tag{10}
\]

But the marked rank-three lift of (9) maps its cube \([aaa]\) to the cube on the image of the centre \(aa\). That is exactly the family on the right of (10). Since the source families \([aaa]\) and \([aa,aa]\) are distinct and both lie in \(D^-\), injectivity excludes (10).

Consequently, the image boundary is row \(T_3\)-1, and it has the formal completion \([aa,aabc]\).

This proves formal completion for the only nonunique presentation among the seven small sources.

## 4. All other normal families admit an additive completion

**PROVED.** Apart from cases already settled in Sections 2–3, every realization has a formal boundary completion.

Normalize a realization \(R\), obtaining \(N(R)\), and compose its canonical principal-ideal isomorphism with \(\alpha^-\). Write the resulting proper-ideal isomorphism as \(\gamma\).

Normalization does not decrease the number of members. Since \(|y|\ge2\), the normal family has at least two members.

Use the bad-element graph \(\Gamma\) from Lemma A′ of `lifting.md`. Its vertices are the members of \(N(R)\). Its edges come from bad crossing elements of the forms
\[
[g,h]\ (g\ne h),\qquad
[g,g],\qquad
[aaa,aa].
\tag{11}
\]
If \(\Gamma\) is disconnected, Lemma A gives a formal family \(F\) with
\[
\partial F=\alpha^-(\partial R).
\tag{12}
\]

All lemmas M, T, D, V, S used below involve rank at most three, so their proofs apply unchanged at rank four.

The nonsimple rank-four member-size patterns are
\[
4+2,\qquad3+3,\qquad3+2+2,\qquad2+2+2+2.
\]

### Four pairs

Lemmas M, T and D imply that no pair member has two neighbours in \(\Gamma\). Thus \(\Gamma\) is a matching on four vertices and is disconnected.

### A triple and two pairs

The same lemmas show that each pair vertex has at most one neighbour. A connected graph would therefore have to join the triple to both pairs.

- For a distinct-letter triple \(abc\), Lemma S excludes the first form in (11). Its atoms have nonsquare images, excluding the doubled-pair form. The third form is unavailable.
- For \(aaa\), two neighbours force both pairs to be \(aa\), giving the one-atom family \([aaa,aa,aa]\), already settled.
- For \(aab\), the rank-three proof of Lemma W applies: an edge of the first form makes its other endpoint the only member adjacent to \(aab\), and excludes a second neighbour. Without such an edge, two neighbours must be the pair members \(aa,ab\), with both doubles becoming cubes.

That last alternative is impossible directly. The two distinct rank-two elements
\[
[aab],\qquad[aa,ab]
\]
would both map above two distinct square atoms. There is only one rank-two family above two distinct squares, namely their two-member family.

Hence \(\Gamma\) is disconnected outside the settled one-atom case.

### A quartet and a pair

The hand-proved (C1) excludes the first form in (11).

For a quartet of shape \(aabb,aabc,abcd\), [P5, Lemma 6.2] preserves its simple divisors through a colour bijection. A doubled pair can become a cube only when that pair is square. This leaves
\[
[aa,aabb],\qquad[aa,aabc].
\]
For quartets \(aaaa,aaab\), normality requires the other member to be \(aa\); otherwise normalization would split the quartet. The possibilities are
\[
[aa,aaaa],\qquad[aa,aaab].
\]
The third form in (11) gives no further cases.

These are the one-atom case or \(T_1,T_2,T_3\).

### Two triples

A member \(abc\) has no edge: use Lemma S and the fact that its three atoms have nonsquare images.

If neither triple has three distinct colours, normality and a possible edge leave exactly
\[
[aaa,aaa],\quad
[aaa,aab],\quad
[aab,aab],\quad
[aab,aac],\quad
[aab,abb].
\]
These are the one-atom case and \(T_4,T_5,T_6,T_7\).

This exhausts the possibilities.

Finally, if \(N(R)=T_i\) but \(R\ne N(R)\), then \(R\) has one member: every normalization step increases the member count. In rank four the only such possibility here is
\[
R=[aaaab],\qquad N(R)=T_1,
\]
already covered by Section 2.1.

Thus (12) holds for every realization unless the entire lifting problem has already been settled by Sections 2–3. The same argument applies to the inverse.

## 5. The rank-four obstruction lemma

Formal completion alone does not guarantee membership in \(D'\). The following is the rank-four specialization of the **proof** of Lemma N in ANS-323, Section 3.

**PROVED.** Let \((V,s)\) be reduced and sum-free of rank four. Let \(F\) be nonsimple of rank four, with
\[
\partial F\subset D(V,s),\qquad F\notin D(V,s).
\]
Then one of the following holds.

| Case | Necessary form |
|---|---|
| I | \(\downarrow F\) has one atom |
| II | \(F=[aab,aab]\) |
| III | \(F=g_1^p g_2^q\), where \(p+q=4\), \(g_1\ne g_2\) are pairs with common colour \(c\), and \(V=C(F)-c\) |
| IV | \(F=[ccc,cx,cx]\), \(x\ne c\), and \(V=C(F)-c\) or \(V=C(F)-c+e\), where \(x+e=2c\) and \(c,x,e\) are distinct |

In Case III, \(s\) has the realization
\[
F-g_1-g_2+[g_1+g_2-c].
\tag{13}
\]
In Case IV with \(V=C(F)-c\), it has the realization
\[
[cccx,cx].
\tag{14}
\]
In Case IV with the extra \(e\), it has both realizations
\[
[ccc,cx,xe],\qquad[cc,cxe,cx].
\tag{15}
\]

### Why the proof applies at rank four

This is not an invocation of the statement restricted to \(r\ge5\). The following is its specialization.

For each \(H\in\partial F\), the element \([H]\) is a coatom, so exactly one merge completes it to \(s\). In particular, at most two entries remain unmerged; if two remain, they must merge with each other.

Put \(C=C(F)\).

**If \(C=V\):** deleting a pair member would force that pair to be restored, making \(F\) a realization. Hence there is no pair member. Rank four and nonsimplicity leave two triples. Comparing the one-merge completions after removing each entry of either triple gives the constant-triple case \([ccc,ccc]\), which is Case I.

**If \(C\subsetneq V\):** there is again no pair member, and removing an entry from a triple forces
\[
V=C+e.
\]
For a triple \(E\), of sum \(t\), removing \(w\in E\) gives the fixed comparison
\[
s-\Sigma(F)=\{t-w,w+e\}-\{t\}.
\tag{16}
\]
Here \(\Sigma(F)\) is the multiset of member sums. Comparing distinct entries of \(E\) shows that \(E\) is constant or has form \(e^2z\). The two triples are then identical; constant and nonconstant triples cannot mix in (16). This gives Case I or II.

**If \(C\not\subseteq V\):** choose an excessive colour \(c\). Every lower-cover operation must reduce its multiplicity. Thus no member has size four; every triple is \(ccc\), and every pair contains \(c\). Two excessive colours give a repeated pair, hence Case I.

Otherwise
\[
V=C-c+E,\qquad c\notin E.
\tag{17}
\]
If a pair occurs, deleting it gives \(|E|\le1\).

- For \(E=\{e\}\), comparisons after deleting two different pair types force \(e=c\). Thus all pairs have one type. Apart from the one-atom case, comparison with a split cube gives precisely \(cx\) and \(x+e=2c\), giving (15).
- For \(E=\varnothing\), deleting \(cv\) gives
  \[
  s-\Sigma(F)=\{q+v\}-\{c+v,q\},
  \tag{18}
  \]
  where \(q\) is the sum joined by the unmerged \(v\). Its fixed negative part permits at most two pair types. Two types together with a cube are excluded by the cube-split comparison: it forces a nontrivial subgroup to sum to a value in \(V\). With only pairs this gives (13). With a cube and one nonsquare pair type, the completion joins \(x\) to a cube, giving (14).

At rank four, a cube mixed with pairs is necessarily \([ccc,cx,cx]\); two cubes and no pairs are Case I. These are exactly Cases III–IV.

These comparisons are the Cases I–III of ANS-323, Section 3, with the rank equation imposed. No step requires rank at least five.

## 6. Every formal completion is a realization

Fix a realization \(R\), and let \(F\) be its formal completion from Section 4. The boundary equality extends the restricted map to an isomorphism
\[
\gamma:\downarrow R\longrightarrow\downarrow F.
\tag{19}
\]

If \(F\) were simple, [P5, Theorem 4.1] would force
\[
F=[aaaab],\qquad R=[uu,uuuv],
\]
a case already settled by Section 3. Hence assume \(F\) nonsimple.

Suppose \(F\notin D'\). Apply Section 5.

### Cases I and II

Case I forces \(\downarrow R\) to have one atom, already settled in Section 2.2.

In Case II, \(F=[aab,aab]\) is normal. Classification of principal ideals makes \(N(R)\) two identical triples of shape \((2,1)\). Normalization could not have occurred, since it creates pair members. Thus \(R\) itself has that shape, namely \(T_5\), already settled in Section 3.

### Case III and Case IV without \(e\)

In these cases
\[
\downarrow F\cong C_{n_1+1}\times C_{n_2+1},
\qquad
(n_1,n_2)=(1,3)\ \text{or}\ (2,2).
\tag{20}
\]
For Case IV the two factor lengths are \(2,2\).

By [P5] and normalization, the source realization consists of the corresponding repeated pairs, with an optional replacement of a length-two square-pair factor by a cube. Thus:

- for lengths \(1,3\), \(R=g_1g_2^3\);
- for lengths \(2,2\), each factor is \(g_i^2\) or a cube \(u_i^3\), the latter with \(g_i=u_i^2\).

There is no inverse isolated-\((2,1)\) normalization: it would have a companion containing one of its pairs. A cube can replace exactly a length-two factor; a remaining copy of its square would block its normalization.

From (13) or (14), choose a target rank-three family \(H'\) containing the newly merged member, deleting a remaining pair if necessary. Then
\[
H'\notin\downarrow F,
\]
but two of its lower covers lie in \(\downarrow F\). Put \(H=(\alpha^-)^{-1}H'\).

For lengths \(1,3\), their source preimages are
\[
[g_1,g_2],\qquad[g_2,g_2].
\]
The first has four unused source entries. A rank-three family in \(D\) covering it must add a pair; covering the second forces that pair to be \(g_2\). Hence \(H\le R\), contradicting \(H'\notin\downarrow F\).

For lengths \(2,2\), the two preimages are
\[
A,\qquad[g_1,g_2],
\tag{21}
\]
where \(A\) is the full first factor.

If the unused content of \(A\) has size four, \(H\) again adds a pair, necessarily \(g_2\), giving \(H\le R\).

If it has size three, the second factor is a cube \(u^3\), and \(H\) can additionally arise by adjoining one value to a member of \(A\).

- If \(A=[p^3]\), the resulting simple quartet has \([p^2,u^2]\) as a lower cover only if \(u^2=pv\), impossible for distinct factor atoms.
- If \(A=[g_1,g_1]\), comparison with (21) leaves only
  \[
  g_1=ux,\qquad H=[ux,u^2x],\qquad x\ne u.
  \]
  Here
  \[
  W=u^5x^2,\qquad y=\{u+x,u+x,3u\}.
  \]
  The content missing from \(H\) is \(u^2\). The coatom completion rule would therefore make
  \[
  [ux,u^2x,u^2]
  \]
  a realization. Its sums are
  \[
  \{u+x,2u+x,2u\},
  \]
  which contain only one occurrence of \(u+x\), whereas \(y\) contains at least two. This is impossible.

Thus these obstruction cases cannot occur.

### Case IV with \(e\)

Here
\[
F=[ccc,cx,cx],\qquad
W'=C(F)-c+e,\qquad x+e=2c.
\]
The realizations (15) supply the marked target \(\Delta\) fibre
\[
[ccc,xe]\approx[cc,cxe].
\tag{22}
\]

The principal ideal of \(F\) is the product of two length-two chains. Thus \(R\) consists of two repeated-pair factors, with zero, one, or two cube replacements.

Because \(\beta^{-1}\) preserves marks, its rank-three lift on (22) sends the cube \([ccc]\) to a genuine cube \([ppp]\), and the outer atom \(cx\) to an outer pair \(pv\) or \(pw\) of that source \(\Delta\), where
\[
v+w=2p,\qquad p,v,w\ \text{are distinct}.
\]

Consequently the factor corresponding to \(ccc\) must be a cube, and the other factor cannot be a cube, whose atom would be square. After interchanging \(v,w\),
\[
R=[ppp,pv,pv],
\qquad W=p^5v^2.
\]
But the source \(\Delta\) has the atom \(vw\), so \(w\) must occur in \(W\). It does not. This contradiction excludes the final case.

Therefore \(F\in D'\). Since it has rank four, it is a realization.

The marked \(T_3\) completion from Section 3.4 is covered as well: it contains a quartet and hence is in none of the obstruction forms.

## 7. Completion of R1

For every source realization \(R\), we have proved that its image boundary is the boundary of a target realization:
\[
\alpha^-(\partial R)=\partial R'.
\]
The same proof for \((\alpha^-)^{-1}\) proves the reverse inclusion of boundary collections. Thus (2) holds.

By Theorem 9.41(3), \(\alpha^-\) extends to the unique lift
\[
\alpha:D\longrightarrow D',
\qquad q'\alpha=\beta q.
\]

Hence:

> **PROVED — R1.** Every mark-preserving isomorphism between reduced sum-free rank-four intervals lifts to their diagrams.

No finite cases remain unresolved in this argument.

## 8. Computational cross-checks

**NUMERICAL — corroboration, not a proof premise.**

Two scratch programs were written in the designated working folder:

- `boundaries.py` enumerates proper-ideal embeddings from the seven families, allowing new target colours at every atom.
- `audit.py` checks the boundary table and independently computes lower covers by direct packing.

The exhaustive embedding counts, before identifying images by target colour renaming, were:

| Source | Embeddings | Boundary rows |
|---|---:|---:|
| \(T_1\) | 4 | 4 |
| \(T_2\) | 2 | 2 |
| \(T_3\) | 2 | 2 |
| \(T_4\) | 4 | 4 |
| \(T_5\) | 12 | 2 |
| \(T_6\) | 8 | 3 |
| \(T_7\) | 10 | 3 |
| **Total** | **42** | **20** |

The direct-packing check covered all **502 rank-four families on three colours**, comparing their lower covers against all **131 rank-three families on those colours**. Every lower-cover set agreed, and every candidate column of the table agreed.

No Lean process was run. No answer file was written.

## 9. Final dependency status of Theorem 9.84

| Input | Status after this answer |
|---|---|
| R1: mark-preserving rank-four isomorphisms lift | **PROVED**, Sections 1–7 above |
| R2: mark preservation outside \(C_1,\ldots,C_5\) | **PROVED**, ANS-350 |
| R3: finite part of Theorem 4.1 | **PROVED using [P5]**, ANS-350 |
| R4: (C1)–(C4) of `lifting.md` | **PROVED using [P5]**, ANS-350 |
| Exceptional branch tables and structural consequences | **PROVED**, ANS-349 |
| Additional conjectural premise | **None** |

Therefore
\[
\boxed{\text{Theorem 9.84 now follows from hand arguments and the retained results of [P5].}}
\]

The independent computer-assisted rank-four classification is no longer required for this dependency chain. Computations and formal verification internal to the retained [P5] results retain their existing status; Theorem 9.84 itself remains unformalized.