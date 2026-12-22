> Note added on publication (2026-12-23): `marksA_en.md` is an unpublished working note of Anthropic Claude on the local approach to statement (A); the results used from this report are Proposition 9.60 of the paper.

# REQ-332: Covers and structure at unprotected Δ elements

**General statement (A) remains unresolved. No counterexample to (A) was found.**

The following results were obtained:

- **COMPUTER-ASSISTED:** an exact classification of all rank-four covers of an unprotected Δ element, including all value coincidences.
- **PROVED, using that classification:** the two outputs \(2c,3c\) are frozen above \(t\), and
  \[
  [t,1]\cong[W_0,y-\{2c,3c\}].
  \]
  There are additional restrictions on every realization of the residual pair.
- **PROVED:** an explicit finite combinatorial reduction of (A) in each rank, with the sharper bound
  \[
  r+3\le |W|\le 2r-1
  \]
  whenever \(r\ge4\) and an unprotected Δ element exists.
- **COMPUTER-ASSISTED, bounded evidence:** exhaustive tests of all unprotected Δ elements in rank five with input values at most \(12\), and targeted tests in ranks six and seven.

The suggested restriction that every admissible pair sum belong to a short list is false. The actual restriction is that **a pair summing to \(2c\) must be \(cc\)**. Pair sums outside \(\{2c,c+x,c+e\}\) give \(C_1\).

## 1. Exact cover classification

Write
\[
K=c^3xe,\qquad x+e=2c,\qquad W=W_0\uplus K,
\]
where \(c,x,e\) are distinct. The element \(t\) has representatives
\[
\{ccc,xe\},\qquad \{cc,cxe\},
\]
and mark \(\langle xe\rangle\). Thus, as a multiset of values,
\[
t=W_0\uplus\{2c,3c\}.
\]

Here \(C_i\) denotes the interval class in Proposition 9.43, rather than a particular numerical presentation of that class.

### 1.1. PROVED — The possible covers

Every cover of \(t\) comes from exactly one of the following kinds of merge:

1. **A residual pair:** merge two entries \(u,v\) of \(W_0\).
2. **An attachment:** merge \(b\in\{2c,3c\}\) with an entry \(u\) of \(W_0\).
3. **The joint merge:** merge \(2c\) with \(3c\).

Only candidates that lie below \(y\) are included.

For a residual pair, put \(s=u+v\). Its lower interval, after removing unmerged entries, is
\[
P_{u,v}=
\left[c^3xeuv,\{2c,3c,s\}\right].
\tag{1}
\]

For an attachment, the reduced lower interval has six input entries: its content is \(K\uplus\{u\}\). For the joint merge, the merged group is \(K\), which contains \(c^2xe\).

These statements follow directly from merging two entries of the multiset \(t\), together with the content uniqueness of Lemma 2.5.

### 1.2. PROVED — Realizations of a residual-pair cover

Assume (1) is reduced and sum-free. Its realizations are
\[
R_1=\{ccc,xe,uv\},\qquad
R_2=\{cc,cxe,uv\},
\tag{2}
\]
and, where applicable, the following additional realization:
\[
\begin{array}{c|c}
s&\text{additional realization}\\ \hline
2c&\{cc,xe,cuv\}\\
c+x&\{cc,cx,euv\}\\
c+e&\{cc,ce,xuv\}.
\end{array}
\tag{3}
\]
Duplicates in this list are counted only once.

**Proof.** Every realization has three classes, all of size at least two. Consequently its class sizes are \(3,2,2\).

Distinguish the two external occurrences \(u,v\), and name the classes by their sums \(2c,3c,s\).

If the \(s\)-class contains exactly one external occurrence, say \(u\), its remaining entries sum to \(v\). Sum-freeness forces those remaining entries to consist of one occurrence of value \(v\). Relabel that occurrence as the distinguished external \(v\). Thus this case reduces to one in which the external occurrences are together.

If \(u,v\) are together:

- In the \(s\)-class, that class is \(uv\), giving (2).
- In the \(2c\)-class, either that class is \(uv\), giving (2), or it is a triple. The latter would require a pair from \(K\) summing to \(3c\), which is impossible.
- In the \(3c\)-class, a pair \(uv\) again gives (2). A triple \(auv\), with \(a=c,x,e\), gives precisely the three rows of (3).

It remains to consider \(u,v\) in separate classes of sums \(2c,3c\). Let the core portions of these classes have sizes \(i,j\). The possibilities are
\[
(i,j)=(1,1),(2,1),(1,2).
\]
If \(j=1\), write its core entry as \(b\). Then
\[
v=3c-b\in\{2c,c+e,c+x\}.
\]
Each value on the right is the sum of a group already below \(t\), contradicting sum-freeness because \(v\in W\).

If \((i,j)=(1,2)\), write the core entry in the \(2c\)-class as \(a\). Then
\[
u=2c-a\in\{c,e,x\}.
\]
There is another occurrence of this same value outside that class. Relabel it as the distinguished \(u\). The external occurrences are now either together or one lies in the \(s\)-class, both cases already covered. ∎

### 1.3. COMPUTER-ASSISTED — Complete arithmetic table

Under the reduced and sum-free hypotheses of (1), the following table is exhaustive.

In the last four rows, \(a\in\{x,e\}\), and \(b\) is the other member of \(\{x,e\}\).

| Sum condition | Pair condition | Lower interval | Elements | Realizations |
|---|---|---:|---:|---:|
| \(s\notin\{2c,c+x,c+e\}\) | Any admissible pair | \(C_1\) | 22 | 2 |
| \(s=2c\) | \(uv=cc\) | \(C_5\) | 17 | 2 |
| \(s=2c\) | \(uv=xe\) | Nonexceptional | 19 | 2 |
| \(s=2c\) | Otherwise: two distinct values outside \(\{c,x,e\}\) | Nonexceptional | 31 | 3 |
| \(s=c+a\) | \(uv=ca\) | \(C_4\) | 20 | 2 |
| \(s=c+a\) | \(u=v\) | \(C_3\) | 28 | 3 |
| \(s=c+a\) | The pair contains \(b\) | \(C_3\) | 28 | 3 |
| \(s=c+a\) | Otherwise: two distinct values outside \(\{c,x,e\}\) | \(C_2\) | 32 | 3 |

The two \(C_3\) conditions do not overlap in an admissible presentation.

**Exact finite verification.** The program `symbolic.py` verifies this table without a bound on the values:

1. It enumerates the eleven possible equality patterns of the unordered pair \(uv\) relative to the three distinct values \(c,x,e\).
2. It separates the four sum conditions
   \[
   s=2c,\quad s=c+x,\quad s=c+e,\quad
   s\notin\{2c,c+x,c+e\}.
   \]
3. It imposes \(x+e=2c\), positivity, distinctness of the designated different values, and sum-freeness.
4. It checks every possible additional realization and every possible additional identification of families.
5. It constructs the quotient cover graph and compares it by complete isomorphism search with the five exceptional examples.

All linear algebra is rational. Strict positivity is decided by exact Fourier–Motzkin elimination. A finite list of required nonzero linear forms can be avoided whenever none vanishes identically on the positive solution space.

There are **18 feasible cases**. The program excluded **1,737 candidate additional-realization systems** and **4 candidate additional-fibre systems**. Every check passed.

This also covers vector-valued presentations: a generic positive linear functional preserves all relevant equalities and non-equalities among the finitely many subset sums.

### 1.4. COMPUTER-ASSISTED — Exact criterion for being unprotected

An element \(t\) is unprotected if and only if all three conditions hold:

1. \(c^2xe\notin M\).
2. No attachment candidate lies in \([W,y]\).
3. Every residual-pair cover with \(u+v=2c\) has \(uv=cc\).

**Proof.** The joint merge is excluded by condition 1.

An attachment has a reduced lower presentation with six inputs. It cannot belong to \(C_1,\ldots,C_5\): those have seven inputs, and the number of inputs is constant among presentations of a non-value-injective rank-four interval, by the rank-four classification and Proposition 9.32.

All remaining covers are residual-pair covers. The table shows that precisely the two non-\(cc\) cases with sum \(2c\) lie outside the exceptional classes. ∎

Thus, for an unprotected \(t\), **all covers are residual-pair covers**, classified by the table.

### 1.5. PROVED — There is no short list of possible pair sums

For every integer \(U\ge10\), consider
\[
W=\{1,3^3,5,U,U\},\qquad y=\{6,9,2U\}.
\]
Take \(c=3,x=1,e=5\). The only realizations are
\[
\{333,15,UU\},\qquad \{33,135,UU\}.
\]
The interval is \(\Delta\times B_1\), hence \(C_1\); \(t\) is unprotected.

Its residual pair has sum \(2U\), which is unbounded and is outside
\[
\{2c,3c,c+x,c+e\}=\{6,9,4,8\}.
\]

The useful restriction is therefore the prohibition on non-\(cc\) pairs of sum \(2c\), rather than confinement of all pair sums to a short list.

## 2. Structure near \(t\)

The proofs in this section use the no-attachment conclusion above. That conclusion has the stated finite rank-four dependency.

### 2.1. PROVED — Frozen outputs and the upper interval

Let
\[
y_0=y-\{2c,3c\}.
\]
Then \(y_0\) exists, \((W_0,y_0)\) is reduced and sum-free, and
\[
\boxed{\quad
[W_0,y_0]\longrightarrow[t,1],\qquad
Z_0\longmapsto Z_0\uplus\{2c,3c\}
\quad}
\tag{4}
\]
is an order isomorphism.

**Proof.** Start with a prescribed representative of \(t\), and distinguish its two output blocks of values \(2c,3c\).

Suppose a subsequent merge joins one of these blocks to a residual group \(G\). Refine the construction of \(G\), and first attach one entry \(u\in G\) to the distinguished block. This gives an attachment cover of \(t\) below \(y\), a contradiction. Joining the two distinguished blocks is also excluded.

Consequently both blocks remain separate along every merge path from \(t\) to \(y\). This proves that \(y\) contains \(2c,3c\), and that every element above \(t\) has the form in (4).

Multiset cancellation makes (4) injective. It preserves order by performing residual merges. Conversely, any merge path between two of its images must leave the distinguished blocks frozen, so its residual part is a merge path between their preimages.

Every realization of \(y_0\) combines with either core realization to realize \(y\). Sum-freeness is therefore inherited. Reducedness follows because no entry of \(y\) is an input value of the original reduced sum-free pair. ∎

### 2.2. PROVED — Terminal subset sums in residual classes

Let \(R_0\) be any realization of \(y_0\), and \(H\) one of its classes. If
\[
\varnothing\ne G\subsetneq H,
\]
then
\[
\boxed{\sigma(G)\notin\{2c,3c\}.}
\tag{5}
\]

**Proof.** Suppose \(\sigma(G)=b\in\{2c,3c\}\), and write \(H=G\uplus L\), with \(L\ne\varnothing\).

Use the core realization \(\{ccc,xe\}\), and let \(E\) be its class of sum \(b\). In the full realization, replace the classes \(E,H\) by
\[
G,\qquad E\uplus L.
\]
Their sums are unchanged. The resulting realization allows the core block \(E\) to absorb an entry of \(L\), producing an attachment cover of \(t\). This contradicts Section 1.4. ∎

Two further consequences are:

\[
\boxed{cc\subseteq H\ \Longrightarrow\ H=cc,}
\tag{6}
\]
and
\[
\boxed{xe\not\subseteq H.}
\tag{7}
\]

For (6), apply (5) to \(G=cc\). For (7), a pair \(xe\) inside a residual class would give a residual-pair cover of sum \(2c\), prohibited by Section 1.4.

Thus every residual class contains at most one \(c\), unless it is exactly \(cc\), and it cannot contain both \(x\) and \(e\).

A larger group summing to \(2c\) is still possible, provided it is an entire residual class. The known class \(444\), with \(c=6\), illustrates this distinction.

### 2.3. PROVED — Bounds on the number of inputs

Let the rank of \(P=[W,y]\) be \(r\ge4\). By (4), the residual pair has rank \(r-3\). Put \(n_0=|W_0|\).

Since the residual pair is reduced,
\[
r-2\le n_0\le2(r-3).
\]
Therefore
\[
\boxed{r+3\le |W|\le2r-1.}
\tag{8}
\]

In particular:

| Rank | Possible \(|W|\) with an unprotected Δ element |
|---:|---|
| 4 | 7 |
| 5 | 8, 9 |
| 6 | 9, 10, 11 |
| 7 | 10, 11, 12, 13 |

This explains why a complete rank-five search for the present question needs only the two residual class-size patterns \(3\) and \(2+2\).

### 2.4. PROVED — The part supplied by \(t\)-realizations

Set \(P_0=[W_0,y_0]\). There is an order-preserving map
\[
E:\Delta\times P_0\longrightarrow P,\qquad
(Z_\Delta,Z_0)\longmapsto Z_\Delta\uplus Z_0.
\tag{9}
\]
Its image \(I_t\) is precisely the set of evaluations of families below \(t\)-realizations.

We have
\[
\downarrow t\subseteq I_t,\qquad
\uparrow t=E(\{t_\Delta\}\times P_0)\subseteq I_t.
\]
Consequently,
\[
P\setminus I_t
\]
consists entirely of elements incomparable with \(t\). The incomparable elements within \(I_t\) are exactly
\[
I_t\setminus(\downarrow t\cup\uparrow t).
\tag{10}
\]

The map \(E\) need not be injective, and \(I_t\) need not be an order ideal. Thus (4) does **not** extend automatically to a product description of the whole interval.

For example, in \(C_5\),
\[
|\Delta\times P_0|=22,\qquad |I_t|=|P|=17.
\]

The frozen-output result also does not classify all non-\(t\)-realizations. Those realizations can supply the incomparable elements that obstruct a local permutation of the outer atoms.

**COMPUTER-ASSISTED example.** For
\[
W=4^3\,5\,6^3\,7,\qquad y=\{12,12,18\},
\]
with \((c,x,e)=(6,5,7)\), the independent computation gives
\[
|P|=46,\qquad |P_0|=3,\qquad |I_t|=33.
\]
There are 13 elements outside \(I_t\), and the mark orbit under automorphisms fixing \(t\) has size one.

Besides the two \(t\)-realizations, there is
\[
\{66,57,6444\}.
\]
This realization does not pack either core representative of \(t\). It demonstrates why a frozen upper interval does not imply a movable mark.

### 2.5. PROVED — A sufficient condition for correcting one mark

Suppose every realization is a \(t\)-realization and the map \(E\) in (9) is injective. Then
\[
P\cong\Delta\times P_0.
\]
The product assertion follows from Proposition 2.6: the realizations split into the prescribed contents, and injectivity supplies its cardinality condition.

The \(S_3\) action on the \(\Delta\) factor acts transitively on the three possible marks and fixes \(t\). Hence, for any isomorphism \(\beta:P\to P'\), some automorphism \(\alpha\) fixing \(t\) makes \(\beta\alpha\) preserve its mark.

This correction leaves every other Δ element and its atoms fixed. Indeed, \(\Delta\) is directly indecomposable—it has eleven elements—so other Δ lower intervals in the product lie in the \(P_0\) factor.

This is a sufficient condition, not a characterization of unprotected elements.

## 3. A precise finite combinatorial reduction of (A)

**PROVED — For each fixed rank, (A) reduces to the finite assertion below.**  
**CONJECTURAL — The assertion is not established here in ranks seven and higher.**

This reduction is effective and removes unbounded numerical values. It does not supply a bounded-size local criterion or resolve compatibility of coatom corrections.

### 3.1. Finite input data

Fix \(r\ge4\). It is enough to enumerate
\[
r+3\le N\le2r-1.
\]

For each \(N\), choose positive multiplicities
\[
m=(m_1,\ldots,m_q),\qquad \sum_i m_i=N,
\]
representing \(q\) distinct input values. Define
\[
B_m=\{g\in\mathbb Z^q:0\le g_i\le m_i\},
\qquad
D_m=B_m-B_m.
\]

Enumerate the rational subspaces
\[
L=\operatorname{span}_{\mathbb Q}(S),\qquad S\subseteq D_m,
\]
subject to:

1. \(L^\perp\) contains a strictly positive vector;
2. \(e_i-e_j\notin L\) for \(i\ne j\).

The equality mask is
\[
g\equiv_L h\quad\Longleftrightarrow\quad g-h\in L.
\tag{11}
\]

There are finitely many such masks. In particular,
\[
|D_m|=\prod_i(2m_i+1),
\]
so enumerating its subsets gives an explicit finite, though very large, procedure.

**Every retained mask has an integer witness.** The positive cone in \(L^\perp\) is relatively open. For each \(d\in D_m\setminus L\), the equation \(d\cdot v=0\) cuts out a proper hyperplane. Choose a positive rational vector outside these finitely many hyperplanes and scale it to positive integers. Its subset-sum equalities are exactly (11).

Conversely, every numerical presentation determines one of these masks by taking the span of its subset-sum equalities.

Vector-valued presentations give the same finite data after a generic positive scalar projection.

### 3.2. Constructing the finite marked structures

For each mask:

1. Choose a seed partition of content \(m\) into \(N-r\) classes, each of size at least two.
2. Regard its class sums, modulo (11), as the target multiset.
3. Enumerate all partitions with that same multiset of class sums. These are the realizations.
4. Reject the data unless the pair is reduced and sum-free.
5. Enumerate families below the realizations.
6. Identify families exactly when their contents agree and their multisets of group sums agree under (11).
7. Obtain covers by splitting one group of a representative.
8. Record every Δ element and its mark.
9. Retain the structures having an unprotected Δ element, using Section 1’s criterion.

All these operations involve finite multisets, integer vectors, rational subspaces and finite graphs.

Let \(G\) be the directed cover graph with ranks recorded. Let \(G^\mathrm{mark}\) additionally record the binary relation
\[
(t,a)\in R_\mathrm{mark}
\quad\Longleftrightarrow\quad
a\text{ is the mark of the Δ element }t.
\]

### 3.3. The remaining finite assertion

Define \(\mathsf F_r\) as follows:

> Among the retained structures, every isomorphism class of the unmarked graph \(G\) contains exactly one isomorphism class of the marked structure \(G^\mathrm{mark}\).

Then
\[
\boxed{\text{Statement (A) in rank }r
\quad\Longleftrightarrow\quad
\mathsf F_r.}
\tag{12}
\]

**Proof.** Every retained structure has an integer witness, so (A) implies \(\mathsf F_r\).

Conversely, suppose two rank-\(r\) intervals are isomorphic. If every Δ element is protected, Theorem 9.51 makes every isomorphism mark-preserving. Otherwise an unprotected Δ element exists on both sides: protection is intrinsic by its witness characterizations. Bound (8) applies, and both presentations occur in the finite construction. Assertion \(\mathsf F_r\) therefore supplies a mark-preserving isomorphism. ∎

For a **single prescribed Δ element**, use pointed structures \((G,t)\) and add only the mark relation at that point. The corresponding finite assertion says that pointed isomorphic presentations admit an isomorphism carrying the specified mark to the specified mark.

The simultaneous assertion \(\mathsf F_r\) records all marks together. It therefore includes the compatibility requirement that is absent from separate one-point corrections.

## 4. Independent computations

All programs were written in the designated working folder from the definitions. They import no project enumeration code or catalogue. Graph isomorphisms use refinement followed by complete backtracking; refinement alone is never accepted as an isomorphism proof.

### 4.1. COMPUTER-ASSISTED — Local and construction checks

With
\[
1\le c,x,e,u,v\le12,\qquad x<c<e,\qquad x+e=2c,\qquad u\le v,
\]
the local scan found **1,351 reduced sum-free residual-pair presentations**:

| Class | Presentations |
|---|---:|
| \(C_1\) | 1,084 |
| \(C_2\) | 70 |
| \(C_3\) | 47 |
| \(C_4\) | 52 |
| \(C_5\) | 26 |
| Nonexceptional | 72 |

All agree with Section 1’s table.

A second construction starts at \(W\), generates **all** multiset merges, and then retains exactly the nodes that can reach \(y\). It agreed with the realization/family construction on the complete node and cover sets of **23 instances**, including the five exceptional examples and the rigid 46-element example.

The unbounded local classification rests on the exact symbolic certificate, rather than this numerical range.

### 4.2. COMPUTER-ASSISTED — Exhaustive rank five, input values at most 12

The enumeration covers **every unprotected Δ element** in a reduced sum-free scalar pair of rank five whose input values lie in \(\{1,\ldots,12\}\).

Completeness follows from (8): the residual inputs have size three or four, with residual realization shapes \(3\) or \(2+2\). Every such residual multiset and target was enumerated.

| Quantity | Count |
|---|---:|
| Candidate core presentations | 103,350 |
| Reduced sum-free core presentations | 36,029 |
| Unprotected pointed presentations | 31,948 |
| Distinct pairs \((W,y)\) among them | 31,800 |
| Isomorphism classes of their intervals | 99 |
| Rank-four covers checked | 63,789 |

The covers were:

| Class | Covers |
|---|---:|
| \(C_1\) | 54,102 |
| \(C_2\) | 3,139 |
| \(C_3\) | 2,353 |
| \(C_4\) | 2,916 |
| \(C_5\) | 1,279 |

For every pointed presentation, the program verified the actual lower intervals of all covers and the explicit upper-interval isomorphism (4).

A separate pass checked (5)–(7) on all **31,948 points**, comprising **61,092 residual-class occurrences**. No failure occurred.

The mark-orbit distribution, for automorphisms fixing \(t\), was:

| Orbit size | Points |
|---:|---:|
| 1 | 1,250 |
| 2 | 7,729 |
| 3 | 22,969 |

For all **31,800 pairs**, full mark-preserving isomorphism tests connected each presentation to a representative of its unmarked isomorphism class. There were **31,701 successful comparisons**, preserving **all** Δ marks. Thus (A) holds between any two presentations in this bounded collection.

These counts concern numerical presentations, not types up to renaming values.

### 4.3. COMPUTER-ASSISTED — Targeted ranks six and seven

The generator used seed `33220261222`, with 150 attempts for each residual class-size pattern:

- Rank six: \(4,\ 3+2,\ 2+2+2\).
- Rank seven: \(5,\ 4+2,\ 3+3,\ 3+2+2,\ 2+2+2+2\).

These are all possible residual class-size patterns for the respective ranks. The values were sampled, rather than exhaustively enumerated.

The generator chose \(3\le c\le12\), \(1\le x<c\), \(e=2c-x\). Half the attempts used residual values from \(\{c,x,e\}\); half used values from \(\{1,\ldots,24\}\).

| Quantity | Rank 6 | Rank 7 |
|---|---:|---:|
| Generation attempts | 450 | 750 |
| Reduced sum-free pointed presentations | 258 | 345 |
| Unprotected pointed presentations | 123 | 75 |
| Covers checked | 377 | 315 |
| Element-count range among unprotected cases | 38–289 | 47–688 |
| Successful full-mark comparisons between generated entries | 87 | 32 |

Every accepted unprotected case passed the cover classification, upper-interval isomorphism and residual-class restrictions.

Mark orbits were computed for the first 100 accepted rank-six cases and all 75 rank-seven cases:

| Orbit size | Rank 6: first 100 | Rank 7: all 75 |
|---:|---:|---:|
| 1 | 7 | 18 |
| 2 | 52 | 29 |
| 3 | 41 | 28 |

The four rank-seven examples of `marksA_en.md`, Section 5.5, were also rebuilt separately:

| Elements | Cover classes above the stated \(t\) | Mark-orbit size |
|---:|---|---:|
| 312 | \(C_1,C_1,C_1,C_1\) | 1 |
| 324 | \(C_1,C_1,C_1\) | 1 |
| 352 | \(C_1,C_1,C_1\) | 1 |
| 297 | \(C_1,C_1,C_1\) | 1 |

Thus even having **only \(C_1\) covers** does not imply that the mark is movable.

### 4.4. Programs and reproducibility

The working folder contains:

| File | Purpose |
|---|---|
| `check.py` | Realizations, families, merge intervals, exact graph isomorphism and local scan |
| `symbolic.py` | Unbounded exact local certificate |
| `scan.py` | Rank-five enumeration, residual restrictions and targeted higher-rank tests |
| `literal.py` | Independent construction by unrestricted bottom-up merging |
| `symbolic.json` | Exact-certificate output |
| `local12.json` | Bounded local scan |
| `rank5.json` | Exhaustive bounded rank-five results |
| `terminal12.json` | Exhaustive residual-class checks |
| `targeted.json` | Targeted rank-six/seven results |
| `literal.json` | Independent construction comparisons |

Reproduction commands, run in that folder:

```sh
python3 -B symbolic.py
python3 -B check.py local 12
python3 -B scan.py rank5 12
python3 -B scan.py terminal 12
python3 -B scan.py targeted 150
python3 -B literal.py
```

`symbolic.py` uses SymPy for rational nullspaces; the version used was 1.14.0. The checks use no floating-point feasibility decisions.

## 5. Remaining gap and limitations

**CONJECTURAL:** the finite assertions \(\mathsf F_r\) for \(r\ge7\).

The cover classification freezes the upper interval and constrains all \(t\)-realizations. It does not control the non-\(t\)-realizations sufficiently to prove compatibility of corrections on incomparable parts of the interval. The rigid examples show that transitivity of the three outer atoms cannot fill this gap.

No general proof of one-point alignment, simultaneous alignment, or sufficiency of \(K_{\mathrm{pair}}\) is claimed. The finite reduction above was not exhaustively executed in rank seven or higher.

No network was used. Prior-work comparison was limited to the specified local paper, earlier report and note; no novelty claim is made.

Process enumeration and an optional Python bytecode-cache write were denied by the sandbox. Neither operation was pursued, and neither was needed for the completed mathematical computations.