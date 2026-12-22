# Referee report: the all-ranks lifting theorem

**Verdict:** Theorems 1 and 2 survive. Their submitted proofs contain gaps that can be repaired using the cited results. Lemma N also survives, but its reference to “the table in Section 3” needs an explicit replacement: the one-kind cases are not stated precisely enough there.

The proofs below apply to nonzero vectors in \(\mathbb N^d\), not only to positive integers. They remain conditional on the cited computer-assisted results of paper 6, especially Theorem 4.1 and Proposition 9.43.

No counterexample to these three statements was found.

## 1. Statement and proof verdicts

Line numbers below refer to `DIAGTHEORY/notes.md`. References to papers 5 and 6 use their theorem numbers.

| Statement or step | Verdict | Finding |
|---|---|---|
| Theorem 1, lines 10–13 | **CORRECT** | A complete repaired proof is given below. |
| Theorem 2, lines 15–17 | **CORRECT** | It follows from Theorem 1 and the rank-three classification. |
| Lemma N, line 19 | **GAP** | “The table in Section 3” is not an explicit classification of \((R',W')\). The precise replacement in Section 3 below is correct. |
| Converse, line 26: “印は図式で定義されるので保たれる” | **CORRECT** | A local gluing induces a diagram isomorphism. The mark is preserved by such an isomorphism. |
| Induction, line 27: “単純元と印は下の区間に制限される” | **GAP, repaired** | Explain why reduction in Proposition 9.40 preserves simplicity and the marked lower diagrams. See Section 5. |
| Gluing proper lifts, line 28 | **CORRECT** | Theorem 9.41(3) applies after the preceding restriction argument. |
| Lemma 6.11 application, line 29 | **GAP, repaired** | Apply it to each genuine principal ideal \(\mathcal F(f)\), not directly to \(D^-\). This also handles multiplicities. See Section 4. |
| Line 29: “ψ は … 値の全単射” | **GAP of wording** | The color bijection is local to a group. A global bijection of values has not been established and is unnecessary. |
| Line 30: conditions (a), (b), (c) are “言い換え” | **GAP, repaired** | Condition (a) quantifies over families that need not already belong to \(D\). The principal-ideal argument below supplies this quantifier. |
| One-class top, lines 33–34 | **CORRECT** | Under hypothesis (i), simplicity of the top is already preserved. The unique top representative then extends the proper lift. |
| Formal image, lines 35–36 | **GAP, repaired** | One must first establish the memberwise action on every \(\mathcal F(C_i)\). Then every split, including splits with repeated classes, corresponds in both directions. |
| Lemma N preliminary observation, lines 39–40 | **CORRECT** | Every boundary family lies immediately below the top; all unmerged entries must disappear in one merge. |
| Case I, lines 41–45 | **GAP, repaired** | The two-piece split argument is too compressed. A minimum-size argument gives a short complete replacement. |
| Case II, lines 46–48 | **GAP, repaired** | “型の混在は … 消える” needs proof. The proof below excludes every mixture. |
| Case III, lines 49–50 | **CORRECT**, with explanation needed | Two excess values force a repeated pair. With one excess value, the stated class shapes follow from every split reducing its multiplicity. |
| Line 51: “類が 1 種類 … 表にそのまま入れる” | **GAP, repaired** | In particular, \((c^3)^i\) can have \(W'=C(R')-c+V\) with \(|V|=2\). This must be included explicitly. |
| Mixed cases, lines 53–57 | **GAP, repaired** | The possible merge values and the uses of sum-freeness need to be enumerated. See Section 3. |
| One-value eliminations, lines 60–61 | **GAP, repaired** | One atom alone does not force one value: a repeated mixed pair also has one atom. Here the presence of a group of size at least three supplies the missing argument. |
| Repeated \(aab\), lines 62–63 | **GAP, repaired** | The unique-realization assertion requires sum-freeness of the whole pair, including alternative realizations. |
| Repeated pair, line 64 | **GAP, repaired** | Its unique realization also needs proof. |
| Two pair-type eliminations, lines 65–66 | **CORRECT**, after making membership explicit | The inverse boundary family has three unmerged entries. Identifying its individual colors is unnecessary. |
| \( (c^3)^i(cx)^\ell\), \(V=\varnothing\), lines 67–68 | **CORRECT**, with local compatibility explained below | The degree-four group fixes the common repeated color. Both \(\ell\ge2\) and \(\ell=1\) give contradictions. |
| Exceptional row, lines 69–70 | **GAP, repaired** | The missing pairwise distinctness follows because \(T=\psi^{-1}(cxe)\) has three distinct values and \(T=a+h\). |
| Theorem 2 proof, lines 22–23 | **CORRECT**, with a more precise citation | The rank-three classification identifies every \(\Delta\) presentation as type D, hence supplies an \(aaa\) group. Merely citing existence of some moves would be insufficient. |

### Required changes

1. Replace the implicit table for Lemma N by the explicit table below.
2. Insert the principal-ideal argument establishing the memberwise action of a good lift, including multiplicities.
3. Explain preservation of simplicity and marks under Proposition 9.40.
4. Derive the formal-image boundary equality from the local memberwise isomorphisms.
5. Replace the compressed arguments in Cases I–III of Lemma N by a complete classification argument.
6. Prove the unique-realization assertions for repeated pairs and repeated \(aab\).
7. Explain why the one-atom argument forces one value in the power rows.
8. In the exceptional row, state that \(c,x,e\), and consequently the three values of \(T\), are pairwise distinct.
9. In Theorem 2, use the type-D part of the rank-three classification to exclude \(\Delta\).
10. Distinguish the bounded computations reported here from the author’s larger, unreproduced computations.

## 2. Notation and preliminary observations

A class is a multiset of at least two values. A family is a multiset of classes. Thus
\[
(c^3)^i(cx)^\ell
\]
means \(i\) copies of the class \(ccc\) and \(\ell\) copies of the class \(cx\).

Write
\[
C(F)=\biguplus_{G\in F}G,\qquad
S(F)=\{\sigma(G):G\in F\},
\qquad
\operatorname{rk}F=\sum_{G\in F}(|G|-1).
\]
All unions, differences and repetitions of classes or values retain multiplicities. Lower covers form a **set**.

Use the positive functional
\[
L(v)=v_1+\cdots+v_d.
\]
In particular, a proper nonempty part of a multiset has strictly smaller sum in \(L\).

Two observations will be used repeatedly.

**Boundary observation.** Suppose \((W,y)\) is reduced and sum-free of rank \(r\), and \(f\in D\) has rank \(r-1\). Put
\[
U=W-C(f).
\]
Every entry of \(y\) is a merged value and hence is not a value of \(W\). Since \([f]\) reaches \(y\) by one merge,
\[
|U|\le2.
\]
If \(|U|=2\), those two entries must merge with each other. If \(|U|=1\), that entry must join one merged entry. If \(|U|=0\), two merged entries must merge.

**Class observation.** If a formal family \(F\) has at least two classes and \(\partial F\subset D\), every class of \(F\) belongs to \(M\): split another class and retain the chosen class. Consequently every such class is a submultiset of \(W\), and every nontrivial submultiset of it has sum outside the values of \(W\).

These observations hold with repeated classes and repeated values.

## 3. Corrected Lemma N and complete proof

### Precise statement

Let \((W,y)\) be reduced and sum-free of rank \(r\ge5\). Let \(F\) be a formal family of rank \(r\), with at least two classes, satisfying
\[
\partial F\subset D(W,y),\qquad F\notin D(W,y).
\]
Put \(C=C(F)\).

Then \((F,W)\) belongs to one of the following rows.

| Row | Formal family \(F\) | \(W\) and restrictions |
|---|---|---|
| N1 | \((c^3)^k\) | \(C\) |
| N2 | \((c^3)^k\) | \(C+e\), \(e\ne c\) |
| N3 | \((c^m)^k\), \(m\ge3\) | \(C+c\) |
| N4 | \((e^2z)^k\), \(z\ne e\) | \(C+e\) |
| N5 | \(g^k\), \(|g|=2\) | \((k-1)g+U\), \(|U|\le2\) |
| N6 | \((c^3)^i(c^2)^j\), \(i\ge1\) | \(C-c+V\), \(c\notin V\); if \(j=0\), \(|V|\le2\); if \(j>0\), \(V=\varnothing\) |
| N7 | \((cx)^p(cz)^s\) | \(C-c\), with \(c,x,z\) pairwise distinct |
| N8 | \((cx)^\ell(c^2)^j\) | \(C-c\), \(x\ne c\), \(\ell,j\ge1\) |
| N9 | \((c^3)^i(cx)^\ell\) | \(C-c\), \(x\ne c\), \(i,\ell\ge1\) |
| N10 | \((c^3)^i(cx)^\ell\) | \(C-c+e\), \(x+e=2c\), with \(c,x,e\) pairwise distinct |

All displayed class multiplicities are positive unless explicitly allowed to be zero; the original rank and class-count assumptions remain in force. This is a list of **necessary forms**, not a claim that every parameter choice satisfies the hypotheses.

The allowance \(|V|=2\) in N6 is essential.

### Proof

Write \(S=S(F)\). Differences between multisets of summed values below are taken in the free abelian group on the values.

If \(F=g^k\) for a pair \(g\), its only lower cover is \(g^{k-1}\). The boundary observation gives
\[
W=(k-1)g+U,\qquad |U|\le2.
\]
This is N5. Henceforth assume that this repeated-pair case does not occur.

#### Case I: \(C=W\)

If \(F\) contains a pair \(uv\), deleting it leaves exactly the two unmerged values \(u,v\). They must merge with each other, giving \(y=S\). Then \(F\) is a realization, a contradiction.

Thus every class has at least three entries.

Let \(E\) be a class of sum \(s\), and split off \(w\in E\). The unmerged value \(w\) must join a merged entry \(t\). Joining the remaining part of \(E\) would restore \(S\), which is impossible. Thus \(t\) is the sum of another class, and
\[
N:=y-S=\{s-w,t+w\}-\{s,t\}. \tag{3.1}
\]
There is no cancellation in this nonzero difference. A cross-cancellation would require \(t=s-w\), which also restores \(S\).

Therefore the negative part of \(N\) is the same two-entry multiset \(\{s,t\}\) for every choice of \(E,w\).

Suppose first that these two values are distinct. Both occur as class sums. For classes \(E,F_0\) of sums \(s,t\), and entries \(w\in E,v\in F_0\), comparison gives
\[
\{s-w,t+w\}=\{t-v,s+v\}.
\]
The matching \(s-w=s+v\) is impossible by positivity. Hence
\[
s-w=t-v,\qquad t+w=s+v.
\]
Since this holds for every \(w,v\), all classes of sum \(s\) are powers \(w^m\), all classes of sum \(t\) are powers \(v^n\), and
\[
s-w=t-v=:d.
\]

If \(n\ge4\), split \(v^n\) into \(v^2\) and \(v^{n-2}\). Both resulting sums have \(L\)-size strictly below \(L(d)\). Every entry of \(y\) has size at least \(L(d)\). Thus neither split piece can remain after the one final merge. They must merge with each other, restoring \(S\), again impossible. Therefore \(n=3\), and symmetrically \(m=3\). But \(2w=2v\) then gives \(w=v\) and \(s=t\), a contradiction.

The negative part is therefore \(\{s,s\}\). Every class has sum \(s\), and
\[
N^+=\{s-w,s+w\}.
\]
The smaller entry under \(L\) is \(s-w\), so this unordered pair determines \(w\). Every entry of every class equals one value \(c\), and all classes have the same size \(m\). If \(m\ge4\), the preceding two-piece split argument again applies. Hence \(m=3\), giving N1.

#### Case II: \(C\subsetneq W\)

Put \(V=W-C\ne\varnothing\).

A pair class would, upon deletion, leave at least three unmerged entries. Thus every class has at least three entries. Splitting off one entry leaves \(V\) together with that entry, so the boundary observation forces
\[
V=\{e\}.
\]
For every class \(E\), of sum \(s\), and every \(w\in E\),
\[
N:=y-S=\{s-w,w+e\}-\{s\}. \tag{3.2}
\]
There is no cancellation: \(w+e=s\) would make the nontrivial group \(E-w\) sum to the value \(e\in W\), contrary to sum-freeness.

Thus every class has the same sum \(s\), and the positive pair in (3.2) is fixed.

If a class \(E\) has distinct entries \(u,v\), comparison gives
\[
s-u=v+e,\qquad s-v=u+e,
\]
so
\[
\sigma(E-u-v)=e.
\]
Sum-freeness forces \(E-u-v\) to have one entry. Thus \(E=euv\). Applying the same comparison to its other distinct entries shows that one of \(u,v\) is \(e\). Hence
\[
E=e^2z,\qquad z\ne e.
\]
Every nonconstant class has this same form, because its sum is \(s=2e+z\).

Now suppose a constant class \(c^m\) occurs.

If \(m\ge4\), split it into \(c^2,c^{m-2}\). There is one unmerged entry \(e\), which can join only one merged entry. At least one of the two split pieces therefore remains in \(y\). Its sum is \(hc\), with \(2\le h\le m-2\). Comparing with
\[
y=S-\{mc\}+\{(m-1)c,c+e\}
\]
forces \(hc=c+e\). Consequently
\[
e=(h-1)c.
\]
If \(h-1\ge2\), a group of copies of \(c\) sums to \(e\in W\), violating sum-freeness. Hence \(h=2\) and \(e=c\).

In this situation the fixed positive pair is
\[
\{(m-1)e,2e\}.
\]
An entry \(v\) of any other class must be \(e\) or \((m-2)e\). The latter, when different from \(e\), is the sum of a nontrivial subgroup of the constant class and cannot be a value in \(W\). Thus every class is \(e^m\). This gives N3.

Otherwise every constant class is \(c^3\). Constant triples have the same value \(c\). They cannot mix with a nonconstant class \(e^2z\): comparison of
\[
\{2c,c+e\}=\{2e,e+z\}
\]
forces \(c=e\) and then \(z=e\), contrary to nonconstancy.

Thus all classes are constant triples, giving N2 or N3, or all are \(e^2z\), giving N4.

#### Case III: \(C\not\subseteq W\)

Let \(c\) be a value whose multiplicity in \(C\) exceeds its multiplicity in \(W\).

Every lower-cover operation must reduce that multiplicity. A class of size at least four has a split into two nontrivial classes, which does not reduce content, so no such class occurs. A triple must be \(c^3\): otherwise splitting off a different value leaves the multiplicity of \(c\) unchanged. Every pair must contain \(c\).

If two values are excessive, every class must therefore be the pair consisting of those two values. This is the already treated N5. Three excessive values are impossible.

Assume that \(c\) is the unique excessive value. Outside the repeated-pair case, some class is \(c^3\) or \(cx\), \(x\ne c\), and its relevant split reduces the multiplicity of \(c\) by exactly one. Therefore
\[
W=C-c+V,\qquad c\notin V. \tag{3.3}
\]

If all classes are \(c^3\), splitting one gives unmerged multiset \(V\), so \(|V|\le2\). This is N6 with \(j=0\).

Otherwise a pair occurs. Deleting a pair leaves its other entry together with \(V\), so \(|V|\le1\).

##### Subcase IIIa: \(V=\{e\}\)

Deleting a pair \(cv\) gives
\[
y=S-\{c+v\}+\{v+e\}. \tag{3.4}
\]
If distinct pair types \(cv,cw\) occur, comparison yields
\[
\{c+v,w+e\}=\{c+w,v+e\}.
\]
Since \(v\ne w\), this forces \(e=c\), contrary to (3.3). Thus all pairs have one type.

If that type is \(c^2\), a triple must also occur. Splitting a triple gives a class \(c^2\) and an unmerged \(e\), which joins a merged entry of value \(q=2c\) or \(q=3c\). Neither choice agrees with (3.4): \(q=2c\) would force \(e=c\), and \(q=3c\) has an uncancelled negative multiplicity at \(3c\).

The pair type is consequently \(cx\), with \(x\ne c\), and a triple occurs. After splitting a triple, the possible merge values are
\[
q=2c,\quad 3c,\quad c+x.
\]
Equating its completion with (3.4) gives
\[
\{3c,q,x+e\}=\{c+x,2c,q+e\}. \tag{3.5}
\]
For \(q=2c\), cancellation would require \(x=2c\) or \(e=c\). The first violates sum-freeness because \(c^2\in M\); the second contradicts (3.3). For \(q=3c\), (3.5) is likewise impossible. For \(q=c+x\), it reduces to
\[
x+e=2c.
\]
This is N10. The values \(c,x,e\) are pairwise distinct: \(x=c\) is excluded; \(e=c\) would imply \(x=c\); and \(e=x\) would imply \(x=c\) by torsion-freeness.

##### Subcase IIIb: \(V=\varnothing\)

Deleting \(cv\) leaves the unmerged entry \(v\), which must join a merged entry \(q\). Thus
\[
N:=y-S=\{q+v\}-\{c+v,q\}. \tag{3.6}
\]
There is no cancellation: \(q+v=c+v\) would give \(q=c\), forbidden by sum-freeness, and \(q+v=q\) is impossible.

If two distinct pair types \(cv,cw\) occur, the fixed negative part of (3.6) must be
\[
\{c+v,c+w\},
\]
and
\[
N=\{c+v+w\}-\{c+v,c+w\}. \tag{3.7}
\]
There can be at most two pair types.

Suppose also that a triple occurs.

* If \(v,w\ne c\), split a triple into \(c^2\) and a singleton \(c\), the latter becoming unmerged? In family notation this lower cover retains \(c^2\), and its content is \(C-c=W\); thus there are no unmerged entries. The new merged value \(2c\) either remains or participates in the final merge. If it remains, comparison with (3.7) forces \(2c=c+v+w\), hence \(c=v+w\). But completing the deleted \(cv\) produces a group \(cvw\), so \(vw\in M\), contradicting sum-freeness. If \(2c\) participates, the change is
  \[
  \{2c+q\}-\{3c,q\}.
  \]
  Its negative entry \(3c\) cannot cancel: cancellation would require \(q=c\). Nor can \(3c\) equal either \(c+v\) or \(c+w\), since that would make \(v\) or \(w\) equal \(2c\). Again sum-freeness excludes this.

* If the pair types are \(c^2,cx\), the target change is
  \[
  \{2c+x\}-\{2c,c+x\}.
  \]
  Splitting a triple removes \(3c\) and adds \(2c\). The final merge must therefore have sum \(3c\). The possible merged entries have values \(2c,3c,c+x\). The only positive possibility is
  \[
  2(c+x)=3c,\qquad c=2x.
  \]
  That completion merges two \(cx\) groups and contains \(xx\), contradicting sum-freeness.

Thus triples cannot accompany two distinct pair types. Without triples, (3.7) gives N7 or N8.

It remains to consider triples together with one pair type. For the type \(c^2\), this is N6 with \(V=\varnothing\). For the type \(cx\), \(x\ne c\), the value \(q\) in (3.6) is either \(3c\) or \(c+x\).

The second choice has negative part \(\{c+x,c+x\}\). Applying the preceding triple-split comparison again forces \(c=2x\) and a group containing \(xx\), impossible. Hence \(q=3c\). This gives N9, with a completion containing \(c^3x\).

All cases have been exhausted. \(\square\)

## 4. Good lifts act memberwise

This supplies the precise use of paper 5, Lemma 6.11.

Let \(\alpha\) be a lift of a good interval isomorphism, either on the whole diagram or on its proper part. Whenever a simple family \(\{g\}\) belongs to its domain, define
\[
\alpha(\{g\})=\{\psi(g)\}.
\]
Lemma 2.5 and goodness in both directions make \(\psi\) a bijection between the groups occurring in that domain.

Fix a family \(f\) in the domain. Since \(D\) is a down-set in the universal family poset,
\[
\downarrow_D f=\mathcal F(f),
\]
the universal principal ideal of families packing into \(f\). The restriction of \(\alpha\) is an isomorphism
\[
\mathcal F(f)\longrightarrow\mathcal F(\alpha f).
\]
It is good in the sense of paper 5: singleton families correspond exactly to simple quotient elements, on both sides.

Lemma 6.11 therefore says that this restriction is induced by a gluing. Its action on singleton families is already prescribed by \(\psi\), so
\[
\boxed{\alpha(f)=\{\psi(g):g\in f\}}
\tag{4.1}
\]
with multiplicities.

This argument uses an actual principal ideal, not the whole nonprincipal down-set \(D^-\). It applies equally to general intervals, coincident sums, and repeated classes.

For a group \(g\) of size at least three, Proposition 3.7 describes the restriction to \(\mathcal F(\{g\})\): it comes from a local bijection of values, with the additional pair exchange on \(aab\). These local bijections need not combine into a global bijection of values.

If \(\alpha\) is defined on all of \(D\), its induced \(\psi\) is a local gluing:

* **Condition (a).** If \(\sum D_i\subseteq T\), all \(D_i\) lie in the principal ideal below \(\{T\}\), where (4.1) is a gluing. The converse follows from the inverse restriction. This covers arbitrary finite families, including repeated members and families not initially assumed to lie in \(D\).
* **Condition (b).** Maximal families are precisely realizations, and \(\alpha\) maps them bijectively.
* **Condition (c).** The commuting diagram gives
  \[
  q(A)=q(B)
  \iff q'(\alpha A)=q'(\alpha B).
  \]

Thus a good full lift is induced by a local gluing.

## 5. Corrected proof of Theorem 1

Let
\[
\beta:[W,y]\longrightarrow[W',y']
\]
be an isomorphism of reduced sum-free intervals.

### A local gluing implies condition (i)

A local gluing \(\psi\) acts memberwise on families. Definition 1.2 gives an order isomorphism
\[
\alpha:D\longrightarrow D'
\]
commuting with the induced interval isomorphism.

Singleton families map to singleton families in both directions. Hence the induced interval isomorphism is good.

The mark of a \(\Delta\) lower interval is defined from its diagram: take its smaller branch and the atom lying below exactly one coatom of that branch. Diagram isomorphisms preserve this construction. Therefore marks are preserved.

This proves \((ii)\Rightarrow(i)\).

### Induction for the converse

Assume (i), and induct on the rank \(r\). Rank zero is immediate.

For \(r\le4\), Proposition 9.43 gives a lift because marks are preserved. Section 4 turns this good lift into a local gluing.

Now let \(r\ge5\).

For each coatom \(x\), Proposition 9.40 identifies the diagram above \([W,x]\) with that of a reduced sum-free pair obtained by removing the unmerged entries.

This reduction preserves simplicity: by Lemma 2.5, it removes only unmerged entries, leaving the number of merged groups unchanged. It also preserves the diagrams below every rank-three element \(t\le x\), hence their marks. Consequently the restriction
\[
\beta:[W,x]\longrightarrow[W',\beta x]
\]
satisfies the inductive hypotheses.

These lower-interval restrictions lift. Theorem 9.41(3) gives a common lift
\[
\alpha^-:D^-\longrightarrow D'^-.
\]
It is good, and Section 4 applies to every family in its domain.

If the top is simple on one side, it is simple on both sides by goodness. Each top then has one representative. Its boundary is the whole rank-\((r-1)\) layer of the corresponding diagram. Hence \(\alpha^-\) extends by mapping the unique top representative to the unique top representative. Section 4 finishes the proof.

Assume henceforth that both tops are non-simple.

### Constructing the formal image

Every group occurs as a proper singleton family, so \(\alpha^-\) defines a bijection
\[
\psi:M\longrightarrow M'.
\]

Take a realization
\[
R=\{C_1,\ldots,C_k\},\qquad k\ge2,
\]
and form
\[
F=\{\psi(C_1),\ldots,\psi(C_k)\}.
\]
The rank of each singleton family is preserved, so \(|\psi(C_i)|=|C_i|\), and \(\operatorname{rk}F=r\).

For each \(C_i\), the restriction to \(\mathcal F(\{C_i\})\) is memberwise and is an order isomorphism. Thus its one-class splitting operations correspond exactly to those of \(\psi(C_i)\). Replacing one occurrence of a class gives the lower covers of a family, so
\[
\boxed{\partial F=\psi(\partial R)=\alpha^-(\partial R)\subset D'.}
\tag{5.1}
\]
Repeated classes cause no difficulty: replacements retain their multiplicities, while duplicate resulting lower covers are simply identified in the cover set.

If \(F\in D'\), its rank makes it a realization. Suppose instead that \(F\notin D'\). Lemma N applies. We eliminate its ten rows.

### Elimination of N1, N2, N3 and N6

The corresponding source realization is a family of powers of one value:
\[
(a^m)^k
\quad\text{or}\quad
(a^3)^i(a^2)^j.
\]
For the mixed triple/pair case, compatibility follows from the common atom \(c^2\). Thus \(W=C(R)\) contains only the value \(a\), and the source interval has one atom.

The target has one atom as well. Its group \(c^m\), \(m\ge3\), supplies the atom \(c^2\). Every value of \(W'\) belongs to a nontrivial class of a realization. If a value different from \(c\) occurred, a pair in such a class would give an atom different from \(c^2\). Therefore \(W'\) contains only \(c\).

A one-value pair has a unique realization: each summed value determines the size of its class. Let \(Q\) be the target realization. Likewise \(R\) is the unique source realization. Hence
\[
D_{r-1}=\partial R,\qquad D'_{r-1}=\partial Q.
\]
Equation (5.1) gives \(\partial F=\partial Q\). Both families are non-simple, so paper 5, Lemma 3.2 gives \(F=Q\), a contradiction.

This also eliminates the cases in N2 or N6 where \(W'\) visibly has additional values.

### Elimination of N4

Here
\[
F=(e^2z)^k,\qquad W'=C(F)+e,\qquad z\ne e.
\]
The source realization is
\[
R=(a^2b)^k,\qquad a\ne b.
\]

We first prove that \(R\) is the unique realization of its top. Any class in another realization is \(a^u b^v\) and satisfies
\[
ua+vb=2a+b.
\]
If \(u>2\), positivity forces \(v=0\), giving \(b=(u-2)a\). This either identifies \(a=b\) or violates sum-freeness through a subgroup of that alternative class. If \(u=1\), then \(a=(v-1)b\), giving the same contradiction. Thus \(u\) is \(0\) or \(2\).

There are \(k\) classes and \(2k\) occurrences of \(a\), so every class has \(u=2\), and then \(v=1\). This proves uniqueness.

Consequently (5.1) says that every target family of rank \(r-1\) belongs to \(\partial F\).

The boundary observation in Case II gives
\[
y'=\{2e+z\}^{k-1}\uplus\{2e,e+z\}.
\]
Thus
\[
Q=(e^2z)^{k-1}(e^2)(ez)
\]
is a realization. Since \(r=2k\ge5\), \(k\ge3\). Splitting another \(e^2z\) class by removing \(z\) gives
\[
H=(e^2z)^{k-2}(e^2)^2(ez)\in D'_{r-1}.
\]
It has \(k+1\) classes, whereas every lower cover of \(F\) has \(k\) classes. Hence \(H\notin\partial F\), a contradiction.

### Elimination of N5

The source realization is \(R=h^r\), where \(h\) is a pair.

It is unique. For a mixed pair \(h=ab\), a class of sum \(a+b\) containing both values must be exactly \(ab\). A pure class \(a^u\) would imply
\[
b=(u-1)a,
\]
which either identifies \(a=b\) or contradicts sum-freeness through a proper subgroup; similarly for a pure class of \(b\). The case \(h=aa\) is immediate.

Thus \(D\) is a chain, and \(D'_{r-1}\) has one family. Every target realization \(Q\) is non-simple and has that singleton as its boundary. The same is true of \(F\). Lemma 3.2 gives \(F=Q\), a contradiction.

### Elimination of N7 and N8

In these rows \(R\) consists of \(r\) pairs, so
\[
|W|=2r.
\]

The completion described in Lemma N produces a target realization with one triple and \(r-2\) pairs: respectively the triple \(cxz\) or \(c^2x\). Delete one of its remaining pairs. This gives
\[
H'\in D'_{r-1}
\]
with one triple and \(r-3\) pairs.

By the memberwise action of \((\alpha^-)^{-1}\), its inverse \(H\) has the same class sizes. Therefore
\[
|C(H)|=3+2(r-3)=2r-3.
\]
It leaves three unmerged entries in \(W\), contradicting the boundary observation.

This argument also covers the exceptional pair exchange inside an \(aab\) group: only class sizes are used.

### Elimination of N9

Write
\[
F=(c^3)^i(cx)^\ell,\qquad W'=C(F)-c.
\]
Lemma N supplies a group \(c^3x\).

The good local map on this degree-four group is a color bijection. Compatibility with its subgroup \(c^3\) therefore gives
\[
R=(a^3)^i(ab)^\ell,\qquad a\ne b,
\]
and \(\psi^{-1}(c^3x)=a^3b\).

The target realization
\[
Q=(c^3)^{i-1}(cx)^{\ell-1}(c^3x)
\]
exists.

If \(\ell\ge2\), delete a \(cx\) class from \(Q\). The inverse coatom family is
\[
(a^3)^{i-1}(ab)^{\ell-2}(a^3b),
\]
whose content has three fewer entries than \(W\). This contradicts the boundary observation.

If \(\ell=1\), then \(2i+1=r\ge5\), so \(i\ge2\). Split a triple in \(Q\) to obtain a coatom whose inverse is
\[
H=(a^3)^{i-2}(a^2)(a^3b).
\]
The unmerged entries are \(aa\), so they must merge with each other. Comparing the resulting summed values with the source top, and cancelling \(i-2\) copies of \(3a\), gives
\[
\{2a,2a,3a+b\}=\{3a,3a,a+b\}.
\]
This is impossible: \(L(3a+b)\) exceeds the size of every entry on the right.

### Elimination of N10 and the missing distinctness argument

Here
\[
F=(c^3)^i(cx)^\ell,\qquad
W'=C(F)-c+e,\qquad x+e=2c,
\]
with \(c,x,e\) pairwise distinct.

The two relevant completions contain respectively
\[
\{c^3,xe\},\qquad \{c^2,cxe\}.
\]
These families have the same content and the same sums:
\[
c^3+x+e,\qquad \{3c,2c\}.
\]
They represent the rank-three \(\Delta\) element \(t'\). Its mark is \(\langle xe\rangle\).

Put
\[
\psi^{-1}(c^3)=a^3,\qquad
h=\psi^{-1}(xe),\qquad
T=\psi^{-1}(cxe).
\]
The inverse of \(c^2\) is \(a^2\). Since the two families above have the same quotient value, their inverse families do as well. Lemma 2.5 gives equality of contents:
\[
a^3+h=a^2+T,\qquad\text{hence}\qquad T=a+h.
\]

Now \(cxe\) has three distinct values. Its good local isomorphism is a color bijection, so \(T\) also has three distinct values. Writing \(h=bd\), we conclude that
\[
\boxed{a,b,d\text{ are pairwise distinct}.}
\]
This is the missing argument in line 70.

The atom \(\psi^{-1}(cx)\) is one of the two atoms of \(T\) other than \(h\). After renaming \(b,d\), it is \(ab\). Thus
\[
R=(a^3)^i(ab)^\ell,
\qquad
W=a^{3i+\ell}b^\ell,
\]
which contains no \(d\).

But the inverse of \(\{c^3,xe\}\) is \(\{a^3,bd\}\in D\), whose content contains \(d\). This is impossible.

The marks hypothesis enters through the induction establishing the proper lift, in particular its restriction over \(t'\). Once that lift exists, no second use of the marks hypothesis is needed here.

### Extension and conclusion

All possible failures \(F\notin D'\) have been eliminated. Thus \(\psi\) maps every source realization to a target realization and carries its boundary to the target boundary. The symmetric argument for \(\beta^{-1}\) gives the reverse correspondence.

Theorem 9.41(3) extends \(\alpha^-\) to a full lift. Section 4 then shows that this lift, and hence \(\beta\), is induced by a local gluing. This proves \((i)\Rightarrow(ii)\). \(\square\)

## 6. Corrected proof of Theorem 2

Assume neither \(M\) nor \(M'\) contains a group of shape
\[
aab,\quad aaa,\quad aaaa,\quad aaab,\quad aaaab.
\]

For any \(g\in M\) of size at least three, paper 6, Theorem 4.1 implies that an isomorphism cannot send \(\langle g\rangle\) to a non-simple element: these are precisely the five possible source shapes. Groups of size two correspond to atoms. Applying the same argument to the inverse shows that every interval isomorphism is good.

No rank-three lower interval can be of type \(\Delta\). Indeed, reduce it using Proposition 9.40. The rank-three classification, specifically type D of Theorem 9.13 within Theorem 9.27, gives a realization containing an \(aaa\) group. This would be a group of the original pair, contradicting the hypothesis.

The marks condition is therefore vacuous. Theorem 1 applies to every isomorphism.

Conversely, a local gluing induces an interval isomorphism by Theorem 2.3. Thus, within this family, interval isomorphism is equivalent to existence of a local gluing, and every isomorphism lifts. \(\square\)

## 7. Independent numerical checks

**Numerical evidence only.** These computations do not prove exhaustiveness over all integer values or all relation types.

The programs were written from the definitions, without reading or importing the author’s scripts:

- `referee323.py`
- `light_cases.py`

They construct realizations as multiset partitions, generate \(D\) by elementary splits, form the quotient using
\[
[f]=(W-C(f))\uplus S(f),
\]
and enumerate Hasse-diagram isomorphisms by color refinement and backtracking.

For a good isomorphism, its action on simple elements forces \(\psi\). The program checks:

1. all principal family ideals below groups, including repeated members;
2. the realization correspondence;
3. compatibility with the prescribed quotient isomorphism on every family.

Marks are recovered from rank-three fibers with branch sizes \(6\) and \(10\), using the defining incidence condition in the smaller branch.

### Theorem 1

The initial targeted run used 14 presentations. A further rank-six check used
\[
W=\{1,3^3,5,20^6\},\qquad y=\{6,9,40^3\},
\]
its doubled presentation, their automorphisms, and isomorphisms between them.

| Rank | Isomorphisms checked | Good and mark-preserving | Good, not mark-preserving | Not good |
|---|---:|---:|---:|---:|
| 3 | 82 | 76 | 4 | 2 |
| 4 | 96 | 80 | 16 | 0 |
| 5 | 90 | 76 | 8 | 6 |
| 6 | 22 | 10 | 12 | 0 |
| **Total** | **290** | **242** | **40** | **8** |

In all 290 tests, the prescribed isomorphism came from a local gluing exactly when it was good and preserved marks.

No enumeration cap was reached in these comparisons.

### Theorem 2

There were **157** checked isomorphisms for which both presentations satisfied the no-\(X\) hypothesis:

| Rank | Checks |
|---|---:|
| 3 | 75 |
| 4 | 75 |
| 5 | 3 |
| 6 | 4 |

Every one came from a local gluing.

The added repeated-value tests included, for every \(3\le r\le6\),
\[
(\{3^{2r}\},\{6^r\}),\qquad
(\{3^r,5^r\},\{8^r\}),
\]
including isomorphisms between these two presentations.

### Lemma N

For a fixed pair, candidates were generated by all three universal upper-cover operations on its rank-\((r-1)\) families:

- add a pair;
- add one value to a class;
- merge two classes.

A candidate was retained only if it had at least two classes, was outside \(D\), and all its lower covers belonged to \(D\). The class observation ensures that restricting candidate classes to \(M\) loses none.

Sixteen targeted witnesses were supplied, including every row of the corrected table, repeated classes, the two-excess-value repeated-pair case, and
\[
F=(3^4)^2,\qquad W=\{3^9\},
\]
which tests \(k=2\).

The complete candidate search for these supplied pairs found:

| Row | Occurrences |
|---|---:|
| N1 | 2 |
| N2 | 1 |
| N3 | 3 |
| N4 | 1 |
| N5 | 3 |
| N6 | 7 |
| N7 | 3 |
| N8 | 1 |
| N9 | 1 |
| N10 | 2 |
| **Total** | **24** |

There were **7** occurrences of rank five and **17** of rank six, with no unclassified occurrence.

One explicitly tested N6 case was
\[
F=(3^3)^3,\qquad
W=\{3^8,5^2\},\qquad
y=\{6,9,9,10\}.
\]
Here \(V=\{5,5\}\) has two entries. Thus the allowance \(|V|=2\) is supported by an actual example, not merely by the proof’s bookkeeping.

The completed logs are:

- `target.json`
- `light.json`

Both report completion and no failures.

## 8. Limits and blocked operations

- The cited finite classifications in paper 6 were accepted as prerequisites. Their underlying computations were not reproduced.
- No exhaustive census of ranks five or six was performed. The scripts contain broader enumeration modes, but those modes were not run.
- The numerical checks concern positive integers. The proof above covers the stated vector-valued setting.
- The initial `nice -n 15` command reported `Operation not permitted` for the priority change, but nevertheless executed its child, which produced a completed log. I did not retry or bypass the priority-change operation. Subsequent targeted checks were lightweight and subject to a five-second limit.
- A separate byte-compilation attempt was blocked because Python tried to write to a cache directory outside the permitted workspace. That operation was not worked around. Both scripts subsequently executed successfully.
- No Lean process was run.
- No network access or literature search was performed, and no novelty claim is made.
- The excluded `RESUME.md`, `R5DIAG`, `RANK6`, and REQ-322 material were not read.
- The author’s larger numerical claims in Sections 4–5 of the notes were not independently verified.

**Final mathematical status:** Theorem 1 and Theorem 2 are **CORRECT**, subject to their cited prerequisites. Lemma N has a **GAP in its submitted formulation and exposition**, repaired by the explicit classification and proof above.