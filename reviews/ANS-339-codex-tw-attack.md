# REQ-339: Counterexample search and the exchange argument

**PROVED, under the stated assumptions and the normal-form results used in ANS-338:** The square-free-arm rigidity theorem extends to singleton arms. In particular, the previously unresolved **1,999-element rank-eight example is mark-rigid across all reduced sum-free presentations**. Additional realizations are allowed.

**COMPUTER-ASSISTED:** No counterexample to (TW) was found among **410 presentations containing 421 unprotected Δ elements**, in ranks 8–11. The search includes all 17 side core patterns and an exact generic exclusion for **160 pairs of arm multiplicity patterns**.

**CONJECTURAL / UNRESOLVED:** General (TW), the exchange principle for arbitrary repeated arms and arbitrary side realizations, and consequently the unrestricted deduction of Conjecture 9.39.

Part **B looks more promising**: the exchange has a simpler formulation than the original matching argument, and its normalization exception can be resolved in the singleton-arm case.

## 1. Assumptions and notation

I assume BL, equivariance of \(E\), T′, and U1–U3. I also use the normalization theorem and the classification of isomorphisms between normal forms already used in ANS-338, including its Lemma 3.1.

Write
\[
k=\langle cc\rangle,\qquad m=\langle xe\rangle,\qquad
A=\{ccc,xe\},\qquad B=\{cc,cxe\},
\]
where \(x+e=2c\) and the three values are distinct.

Words denote multisets of input values. Thus \(EJ\) means adjoining one occurrence of \(E\) to \(J\).

---

## 2. Part A: counterexample search

### 2.1. Singleton-arm matching systems

For a singleton arm, the endpoints must remain independent between branches. The correct target forms are
\[
R_B'=\{CC,CXE,PQ,TV'\},\qquad
S'=\{CXE,CX,RS,DV'\},
\]
where
\[
X+E=2C,\qquad v=\sigma(V').
\]

Here \(PQ\) and \(RS\) are unordered pairs; their endpoints may repeat. No correspondence of singleton letters between the branches is assumed.

Equality of contents and sums gives
\[
\{C,P,Q,T\}=\{X,R,S,D\},                                      \tag{1}
\]
\[
\{2C,P+Q,T+v\}=\{C+X,R+S,D+v\}.                              \tag{2}
\]

There are six content cases after unordered endpoint symmetries, and six sum matchings for each: **36 systems**.

**COMPUTER-ASSISTED, exact rational calculation:**

| Outcome | Systems |
|---|---:|
| Core values identified | 14 |
| \(RS\) becomes the core atom \(CC\) | 7 |
| \(\sigma(V')\) becomes an input value | 11 |
| Survive these necessary conditions | 4 |

The four surviving cases appear explicitly in Section 4.4. Their completeness is also proved there without relying on the program.

For each surviving system, I constructed two generic target points in each rank 8–11, giving **32 target presentations**, and closed them under **all** realizations.

“Generic” was verified exactly: every equality between sums of submultisets of the entire input content had to follow from the defining linear equations. This was checked using rational nullspaces, rather than inferred from large random integers.

The corresponding generic singleton-arm source and target cardinalities are:

| Rank | Source | Surviving target cardinalities |
|---:|---:|---:|
| 8 | 1,999 | 3,720; 4,304 |
| 9 | 7,854 | 15,269; 18,225 |
| 10 | 34,059 | 68,926; 84,506 |
| 11 | 161,209 | 338,658; 425,034 |

Thus these generic source–target comparisons already fail cardinality. Section 4 handles the exceptional specializations as well.

### 2.2. Repeated arms: 160 generic pairs excluded

I considered every pair of integer partitions describing the internal multiplicities of separated arms \(U,V\), with
\[
|U|+|V|\in\{5,6,7,8\},\qquad 1\le |U|\le |V|.
\]
Distinct arm values were kept disjoint from the other arm and the core.

The source systems were
\[
R_B=\{cc,cxe,xU,eV\},\qquad S=\{cxe,xe,cU,cV\}.
\]
Their sum condition is
\[
\sigma(U)-\sigma(V)=c-x.
\]

The target systems were the cyclic systems
\[
R_B'=\{CC,CXE,XU',QV'\},\qquad
S'=\{CXE,CX,QU',CV'\},
\]
with matching arm multiplicities and
\[
\sigma(U')=2C-Q,\qquad
\sigma(V')=C+X-Q.                                             \tag{3}
\]

**COMPUTER-ASSISTED:**

| Rank | Arm multiplicity pairs |
|---:|---:|
| 8 | 11 |
| 9 | 26 |
| 10 | 40 |
| 11 | 83 |
| **Total** | **160** |

For every pair:

- Both integer witnesses passed the exact generic-mask check.
- Both presentations were reduced, sum-free and unprotected at the designated core.
- All realizations and quotient interval elements were constructed.
- The source and target rank-size vectors differed.
- The source had three realizations, two safe; the target had five realizations, four safe.

The safe-realization counts give another exclusion under BL, which bijects safe realizations.

This excludes **160 specified generic equality masks**, not merely 160 isolated numerical comparisons. An equality mask determines all realization and quotient identifications; the checked witnesses have exactly their prescribed masks.

It does **not** exclude every specialization of these systems or every other content matching for repeated arms.

### 2.3. All 17 side core patterns

I also generated systems beyond the doubled-pair schema.

For each of the 17 partitions of the designated \(c^3xe\) content, I distributed residual occurrences among five output classes and matched their sums against
\[
2c,\quad 3c,\quad\text{three residual class sums}.
\]
The search used bounded sets of tail layouts and output matchings.

It proposed **128,101 linear systems**. Floating-point linear programming was used only to propose witnesses. Every accepted witness was reconstructed rationally and checked by integer arithmetic.

There were **1,717 exact proposed points**; **50** were accepted after the reduced, sum-free and unprotected tests. Their complete realization closures were computed.

I then checked the induced core partitions in actual **side realizations**, over all choices of the designated occurrences. All 17 occurred:

| Rank | Accepted presentations | Side core patterns actually present |
|---:|---:|---:|
| 8 | 14 | 14 |
| 9 | 16 | 16 |
| 10 | 11 | 15 |
| 11 | 9 | 16 |

Several presentations contain multiple patterns.

The union consists of
\[
\begin{gathered}
ccc|x|e,\ cccx|e,\ ccce|x,\\
cc|c|x|e,\ cc|c|xe,\ cc|cx|e,\ cc|ce|x,\\
ccx|c|e,\ cce|c|x,\ ccx|ce,\ cce|cx,\\
c|c|c|x|e,\ c|c|c|xe,\ c|c|cx|e,\ c|c|ce|x,\ c|c|cxe,\ c|cx|ce.
\end{gathered}
\]

Unsuccessful LP proposals were **not** treated as mathematical exclusions.

### 2.4. Complete comparisons within the resulting collection

The main collection comprised:

| Rank | Cyclic arm pairs | Other-pattern presentations | Singleton target points | Product controls | Distinct presentations |
|---:|---:|---:|---:|---:|---:|
| 8 | 11 | 14 | 8 | 2 | 46 |
| 9 | 26 | 16 | 8 | 2 | 78 |
| 10 | 40 | 11 | 8 | 2 | 101 |
| 11 | 83 | 9 | 8 | 2 | 185 |
| **Total** | **160** | **50** | **32** | **8** | **410** |

Each cyclic arm pair contributes two presentations.

I enumerated every unprotected arithmetic Δ core in these presentations, obtaining **421 pointed presentations**: respectively \(50,81,103,187\) in ranks 8–11.

For every ordered pointed comparison, both possible nonmark preimages of the target mark were considered. After rank-size filtering, **1,570 point–atom comparisons** remained:

| Disposition | Comparisons |
|---|---:|
| Excluded by the atom’s upper rank-size profile | 1,491 |
| A suitable correcting twist exists | 62 |
| Remaining anchored isomorphism tests | 17 |
| Counterexamples | **0** |

All 17 remaining tests were rejected by exact simultaneous colour refinement. The isomorphism procedure includes complete backtracking when refinement does not decide the question. The twist tests check descent and every cover; they do not infer automorphism from rank sizes.

There were **258 individual twist tests at 43 pointed presentations**.

As positive controls, actual mark-moving cross-presentation isomorphisms were constructed in each rank 8–11. Their intervals have \(121,165,242,330\) elements, respectively; all six core twists are automorphisms.

**Precise finite exclusion:** No (TW) counterexample occurs between any two of the 410 recorded presentations, at any of their 421 unprotected cores.

This is not an exhaustive search of ranks 8–11.

---

## 3. Part B: the exchange in its simplest form

### 3.1. PROVED — The output exchange

Suppose a target presentation has a realization
\[
R_B'=\{CC,CXE\}\uplus R_0',
\]
and a residual class \(J\in R_0'\) satisfies
\[
\sigma(J)=C+X.
\]
Then
\[
\boxed{
H'=\{CC,CX,EJ\}\uplus(R_0'-\{J\})
}                                                             \tag{4}
\]
is another realization.

Indeed, the replacement
\[
\{CXE,J\}\longmapsto\{CX,EJ\}
\]
preserves content and exchanges the two sums
\[
3C,\ C+X,
\]
because \(E+C+X=3C\).

Consequently, once a lifted side realization has **literal member** \(CX\), the exchange is available: \(C+X\in y'\), and this output must belong to a residual class in every large-core realization. It equals neither \(2C\) nor \(3C\).

The word “literal” is essential. An atom \(CX\) lying inside a larger class does not by itself imply \(C+X\in y'\).

The remaining work is to justify inverse BL and control whether its two designated pairs remain literal members.

### 3.2. PROVED — Equal-cardinality letter lemma

Put
\[
\mathcal X=\{(2,1),(3),(4),(3,1),(4,1),(5)\}.
\]

Let \(F\) have pairwise distinct pair members, with every larger member’s shape outside \(\mathcal X\). Suppose
\[
\gamma:\downarrow F\longrightarrow\downarrow G
\]
is an isomorphism and
\[
|C(F)|=|C(G)|.
\]
Then \(\gamma\) is induced by compatible groupwise letters.

**Proof.** The family \(F\) is normal and contains none of the nine exceptional normal-form components. The induced isomorphism to \(N(G)\) is therefore a gluing. Thus \(N(G)\) has the same larger shapes and distinct pair members.

A pure-cube normalization creates two equal pairs, which is impossible here. The fourth-power and decorated-power normalizations retain an excluded larger shape. The only possible normalization steps of \(G\) are therefore splittings of isolated \(aab\) members into \(aa,ab\).

Each such splitting preserves rank and increases the number of members, hence the number of occurrences, by one. Equal occurrence counts exclude every splitting. Thus \(G\) is already normal, and the actual isomorphism is a gluing. The excluded \(aab\) shape removes the remaining larger-member letter exception. ∎

**COMPUTER-ASSISTED checks:** The criterion passed 185 admissible branch instances in 24 sampled rank-five presentations and 3,320 instances in 19 sampled rank-six presentations. These checks support, but do not replace, the argument.

### 3.3. PROVED — A general sufficient exchange criterion

Suppose \(\beta(m)=\langle CX\rangle\), the source output \(2c\) has multiplicity one, and \(|W|=|W'|\). If an exchange (4) can be chosen such that:

1. \(H'\) is safe;
2. its pair members are distinct;
3. every larger member has shape outside \(\mathcal X\);

then \(\beta\) is impossible.

**Proof.** Inverse BL lifts \(H'\) to a source realization. The preceding lemma makes the inverse lift memberwise. Its members \(CC,CX\) become the literal source members \(cc,xe\), both of sum \(2c\), contradicting its multiplicity one. ∎

This criterion applies to arbitrary side configurations satisfying its hypotheses. Those hypotheses have not been established universally.

---

## 4. PROVED — Square-free-arm rigidity, including singleton arms

### 4.1. Theorem

Let \(U,V\) be nonempty square-free multisets, mutually disjoint and disjoint from \(\{c,x,e\}\). Assume at least one has cardinality at least two.

Suppose
\[
W=c^3x^2e^2\uplus U\uplus V
\]
has an unprotected core \(t\), and
\[
R_B=\{cc,cxe,xU,eV\},\qquad
S=\{cxe,xe,cU,cV\}                                            \tag{5}
\]
are realizations.

Then every isomorphism to a reduced sum-free presentation preserves the mark of \(t\).

**Additional realizations are allowed.**

### 4.2. Multiplicity and the two-long-arm case

The output \(2c\) occurs exactly once in
\[
y=\{2c,3c,x+\sigma(U),e+\sigma(V)\}.                           \tag{6}
\]
For example, \(x+\sigma(U)=2c\) would give \(\sigma(U)=e\), excluded by sum-freeness when \(U\) is non-unit and by disjointness when it is a singleton. The other arm is identical.

Assume a mark-moving isomorphism and name the target so that
\[
\beta(m)=\langle CX\rangle,\qquad X+E=2C.
\]

If both arms have size at least two, the residual lift and the lift of \(S\) are letter-induced by ANS-338, Lemma 3.1. Hence \(S'\) has literal member \(CX\), and some residual class \(J\) has sum \(C+X\).

Apply (4). The resulting \(H'\) has two distinct pair members and larger members that are square-free, except possibly for one doubled value in \(EJ\), whose degree is at least four. It is safe and has no exceptional larger shape. Inverse BL and ANS-338, Lemma 3.2 make \(cc,xe\) literal members, contradicting (6).

This also supplies a shorter proof of the two-long-arm case of ANS-338.

### 4.3. Singleton arm: obtaining the correct lifts

It remains to take
\[
U=\{u\},\qquad |V|\ge2.
\]

The residual family \(\{xu,eV\}\) has one pair and one square-free larger member. Its lift is letter-induced, and large-core additivity gives
\[
R_B'=\{CC,CXE,PQ,TV'\}.                                      \tag{7}
\]
In particular, the target and source have equal total occurrence counts.

The safe realization \(S\) has two distinct pairs and square-free larger members. The equal-cardinality lemma therefore gives
\[
S'=\{CXE,CX,RS,DV'\}.                                        \tag{8}
\]
The same \(V'\) occurs in both formulas by compatibility on the common non-unit subgroup \(V\).

The group \(V'\) is square-free, and \(T,D\notin V'\). Neither \(PQ\) nor \(RS\) is a core pair: their preimages \(xu,cu\) are not core atoms.

Equations (1)–(2) now follow.

### 4.4. The four surviving matchings

Since \(C\ne X\), either \(PQ\) contains \(X\), or \(T=X\). After unordered endpoint choices, the possibilities are:

| Case | \(PQ\) | \(T\) | \(RS\) | \(D\) | Equations |
|---|---|---|---|---|---|
| A | \(Xp\) | \(q\) | \(pq\) | \(C\) | \(p+q=2C,\ X+p=C+v,\ q+v=C+X\) |
| B | \(Xp\) | \(q\) | \(Cq\) | \(p\) | \(p+v=2C,\ X+p=C+q,\ q+v=C+X\) |
| C | \(pq\) | \(X\) | \(Cq\) | \(p\) | \(p+v=2C,\ p+q=C+X,\ X+v=C+q\) |
| D | \(pq\) | \(X\) | \(Cp\) | \(q\) | \(q+v=2C,\ p+q=C+X,\ X+v=C+p\) |

Here is a direct completeness check.

When \(PQ=Xp,T=q\), equation (1) makes \(D\) one of \(C,p,q\).

- For \(D=C\), the sum \(2C\) must match \(p+q\): the other matches give \(C=X\) or \(v=C\). The non-cyclic remaining matching makes \(PQ=CX\), a forbidden core atom. This leaves A.
- For \(D=p\), matching \(2C\) with \(C+q\) gives \(RS=CC\). Thus \(2C=p+v\); the non-cyclic remaining matching again makes \(PQ\) a core atom. This leaves B.
- For \(D=q\), either immediately or in the remaining two matches one obtains \(RS=CC\). No case survives.

When \(PQ=pq,T=X\), choosing \(D=C\) cancels \(p+q\) and forces \(v=C\). Choosing \(D=p\) or \(D=q\) gives C or D after excluding \(RS=CC\) and \(v=C\).

Sum-freeness excludes \(v=C\), since \(V'\) is non-unit.

### 4.5. Cases A and B

In both cases, \(J=TV'\) has sum \(C+X\). The exchange gives
\[
H'=\{CC,CX,PQ,ETV'\}.                                       \tag{9}
\]

Its three pair members are distinct. Its larger member has degree at least four and at most one doubled value. Therefore \(H'\) is safe and its larger shape lies outside \(\mathcal X\).

The equal-cardinality lemma applied to inverse BL makes \(cc,xe\) literal source members. This contradicts the unique occurrence of \(2c\).

### 4.6. Cases C and D, except the doubled endpoint

It is enough to treat C, since D exchanges \(p,q\).

Here \(J=pq\), and
\[
H'=\{CC,CX,Epq,XV'\}.                                       \tag{10}
\]

If \(E,p,q\) are distinct, its larger members are square-free, so the same inverse argument applies.

If \(p=E\), then \(p+v=2C\) gives \(v=X\), violating sum-freeness. If \(q=E\), then \(RS=CE\) is a forbidden core atom.

The only remaining case is
\[
p=q=A,\qquad 2A=C+X.                                        \tag{11}
\]

### 4.7. The isolated \(aab\) exception

Now
\[
H'=\{CC,CX,EAA,XV'\}.                                       \tag{12}
\]

The triple \(EAA\) is isolated. Indeed, \(A\notin\{C,X,E\}\), and \(A\notin V'\), because \(AV'\) in (8) is square-free. Its pairs \(AA,EA\) occur in no other member of \(H'\).

Normalizing \(EAA\) gives
\[
N(H')=\{CC,CX,AA,EA,XV'\}.                                  \tag{13}
\]
This has four distinct pairs, one square-free larger member, and \(|W|+1\) occurrences.

Let \(H\) be its inverse BL realization. The normal-form classification implies that normalizing \(H\) performs exactly one isolated \(aab\) splitting:

- pure-cube splittings would create equal pairs;
- the other power splittings would leave an excluded larger shape;
- each remaining \(aab\) splitting increases the occurrence count by one.

The inverse images of the three known atoms in (13) are
\[
CC\longmapsto cc,\qquad CX\longmapsto xe,\qquad
AA\longmapsto xu.                                           \tag{14}
\]

No two among \(cc,xe,xu\) can be the two atoms of an \(aab\): neither mixed pair contains \(c\), and \(xe,xu\) are distinct mixed pairs. Therefore the source \(aab\) uses the unknown fourth atom together with exactly one of these three.

If it uses \(xu\), both \(cc,xe\) remain literal, already impossible.

To handle the other two choices, put \(v_0=\sigma(V)\). Comparing the source sums in (5) gives
\[
u-v_0=c-x.
\]
Thus
\[
y=\{2c,3c,\alpha,\eta\},\qquad
\alpha=x+u=c+v_0,\quad \eta=e+v_0=c+u.                       \tag{15}
\]
These four values are distinct:

- \(\alpha=2c\) gives \(v_0=c\), violating sum-freeness;
- \(\alpha=3c\) gives \(v_0=2c\), forbidden by U2 because \(V\) is a proper subgroup of the residual class \(eV\);
- \(\eta=2c\) gives \(u=c\);
- \(\eta=3c\) gives \(u=2c\), an input equal to the core pair sum;
- \(\alpha\ne\eta\), since \(x\ne c\).

**The \(aab\) uses \(cc\).** Then
\[
H=\{ccz,xe,xu,L\},\qquad z\ne c.
\]
Content leaves \(z\) among \(\{c,e\}\uplus V\), with
\[
L=ceV-\{z\}.
\]
The two remaining outputs in (15) force
\[
z=c\quad\text{or}\quad z=v_0-x.
\]
The former is excluded. If \(z=e\), then \(v_0=x+e=2c\), contradicting U2. If \(z\in V\), then
\[
\sigma(V-\{z\})=x.
\]
For a singleton remainder this identifies an external value with \(x\); for a larger remainder it violates sum-freeness.

**The \(aab\) uses \(xe\).** It is \(xxe\) or \(xee\). The former, together with literal \(xu\), requires three occurrences of \(x\), whereas \(W\) has only two. The latter forces
\[
H=\{cc,xu,xee,cV\}.
\]
Both \(xu\) and \(cV\) have sum \(\alpha\), which occurs only once in \(y\). This is the final contradiction. ∎

### 4.8. The previously unresolved example

Take
\[
(c,x,e)=(100,90,110),\qquad
U=\{83\},\qquad V=\{7,13,24,29\}.
\]

Therefore:

> **PROVED:** Every isomorphism from the 1,999-element interval in ANS-338, Section 9, to any reduced sum-free presentation preserves this core’s mark.

The normalization exception is arithmetically real. For example,
\[
C=100,\quad X=90,\quad E=110,\quad A=95,\quad
V'=\{17,23,29,36\}
\]
gives an unprotected target with
\[
W'=(17,23,29,36,90^2,95^2,100^3,110),\qquad
y'=(190,195,200,300),
\]
and the forced realization
\[
\{100^2,\ 90\,100,\ 110\,95^2,\ 90V'\}.
\]
Its isolated \(95^2\,110\) is precisely the exception treated above. The target has 3,452 elements. Thus discarding this specialization on a genericity assumption would miss a necessary part of the proof.

---

## 5. What remains open

The exchange construction itself is general. The unresolved steps are making its hypotheses available for every obstruction:

1. A lifted marked pair need not remain a literal member, so its sum need not be an output.
2. Repeated-arm normalizations can change occurrence counts or introduce exceptional components.
3. A forced exchange realization needs an admissible inverse lift.
4. When \(2c\) already has higher output multiplicity, two literal members \(cc,xe\) alone give no contradiction.
5. The remaining core patterns can require exchanges involving several classes rather than the single class \(J\).

The 160 generic repeated-arm pairs avoid these difficulties computationally: their complete safe closures already differ. That does not control their exceptional specializations.

The 17-pattern search supplies actual arithmetic tests beyond doubled pairs, but no universal exchange theorem for those patterns. I obtained no proof that an extremal choice of side realization always resolves the remaining issues.

**Assessment:** Part B is more promising. The exchange (4), the equal-cardinality lemma and the treatment of the isolated \(aab\) exception produce an unbounded theorem, including the previously unresolved singleton example. Part A excludes substantial specified families but provides no counterexample or candidate approaching one.

---

## 6. Verification and reproducibility

The new realization engine was written independently of the earlier project enumerators. It enumerates all target partitions, all family refinements, and all quotient identifications.

Three examples were also checked with the earlier independent family engine and a direct-merge construction. Complete node and cover sets agreed:

| Example | Elements | Families | Realizations | Safe realizations |
|---|---:|---:|---:|---:|
| Singleton-arm source | 1,999 | 2,109 | 3 | 2 |
| Doubled-endpoint target | 3,452 | 3,673 | 5 | 4 |
| Original two-long-arm source | 1,444 | 1,525 | 3 | 2 |

The atom profiles used for filtering were additionally checked against reachability in the constructed cover graphs. All **168** tested output exchanges were realizations; all were safe in this collection.

The working folder contains these principal files:

| File | Purpose |
|---|---|
| `engine339.py` | Independent realization and quotient closure |
| `short339.py`, `short_systems.json` | Exact 36-system singleton calculation |
| `generic339.py` | Exact subset-sum genericity certificate |
| `arms_generic339.py`, `arms_generic.json` | The 160 generic arm-pair exclusions |
| `patterns339.py`, `patterns.json` | Other core-pattern systems and closures |
| `actual_patterns.json` | Patterns found in actual side realizations |
| `compare339.py`, `comparison.json` | Complete finite comparison; exact presentation manifest |
| `controls339.py` | Actual mark-moving positive controls |
| `lemma339.py` | Lower-rank letter-lemma checks |
| `verify339.py`, `verification.json` | Independent reconstruction and exchange checks |
| `proof_notes.md` | Detailed proof scratch |

Main reproduction commands, from the working folder:

```sh
python3 -B short339.py
python3 -B arms_generic339.py
python3 -B patterns339.py
python3 -B controls339.py
python3 -B compare339.py
python3 -B lemma339.py
python3 -B verify339.py
```

No network or Lean process was used. Prior-work comparison was local; no external novelty claim is made. A requested `nice -n 15` priority adjustment was denied by the sandbox.