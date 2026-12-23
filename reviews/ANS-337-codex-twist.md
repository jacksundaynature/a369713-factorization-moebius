# REQ-337: Local twists, their obstructions, and the remaining alignment problem

**PROVED:** T′ holds in every rank. In fact, a correcting twist fixes the entire lower interval of every other Δ element, including protected ones.

**COMPUTER-ASSISTED:** T holds on the complete supplied rank-five catalogue, on the specified rank-six sample, and on the product examples tested below. Cross-presentation (TW) also passes the complete rank-five comparison.

**CONJECTURAL / UNRESOLVED:** I do not prove (TW) in every rank. Consequently, this report does not prove (A) or Conjecture 9.39 in every rank.

I obtain an exact arithmetic descent criterion and a complete cover-level criterion for a proposed twist. These give four obstruction schemas. I do not obtain the stronger classification showing that every obstruction distinguishes the actual mark across all arithmetic presentations. A concrete unresolved schema is the doubled-marked-pair obstruction, illustrated below in rank eight.

## 1. Findings on the supplied statements

References in this table are to `TWIST.md`.

| Location | Verdict |
|---|---|
| Lines 3–4: definition of \(E\) and the proposed twist | **CORRECT**, with descent through the fibres of \(E\) required before \(\tau_\sigma\) is a function. |
| Lines 6–8: Observation T | **COMPUTER-ASSISTED.** The rank-five counts are independently reproduced. No exception occurs in the rank-six sample. I did not reproduce the complete rank-six totals. |
| Lines 9–10: Observation T′ | **CORRECT — PROVED** below, with a stronger conclusion. |
| Lines 12–14: deduction of (A) from (TW) and T′ | **CORRECT — PROVED CONDITIONALLY.** The complete argument and its dependencies appear in Section 7. |

In `twist.py`, line 36 reads the pointed orbit from the catalogue. My checks instead enumerate the automorphisms of the reconstructed interval and compute that orbit independently.

## 2. Independent computations

### 2.1 Method

**COMPUTER-ASSISTED.** The new twist checker uses the earlier independently written literal-family checker from REQ-335. It imports no author enumeration implementation.

For each presentation it reconstructs realizations, families, quotient fibres and covers. It then:

1. enumerates all automorphisms of the interval;
2. computes the orbit under the stabilizer of \(t\);
3. tests all six elements of \(\operatorname{Aut}(\Delta)\);
4. checks descent, bijectivity and every cover;
5. checks every other Δ element and its entire lower interval.

Catalogue rows supply numerical witnesses, not automorphisms or asserted orbit information. Completeness of the rank-five input list remains a dependency on the supplied catalogue.

A second construction, using direct multiset merging and exact packing into the target, independently reproduced the complete cover graphs of the principal examples and products.

### 2.2 T and T′

**COMPUTER-ASSISTED.**

| Range | Unprotected points | T: yes | T: no | Exceptions |
|---|---:|---:|---:|---:|
| Complete supplied rank-five list, 224 presentations | 235 | 437 | 268 | 0 |
| Rank-six sample | 194 | 252 | 330 | 0 |

The rank-six sample takes rows numbered \(0,97,194,\ldots\) after filtering the 18,729 unprotected rows, retaining their original file order.

The tests examined 292 mark-moving twists in rank five and 72 in the rank-six sample. The comparisons involving another Δ element included a protected element in each range. Every tested other lower interval was fixed pointwise.

The complete rank-six search was not completed; no full-rank-six count is claimed here.

### 2.3 Named examples and products

Here
\[
m=\langle xe\rangle,\qquad a=\langle cx\rangle,\qquad b=\langle ce\rangle.
\]

**COMPUTER-ASSISTED.**

| Example | Rank | \(|P|\) | \(|\operatorname{im}E|\) | Successful twist targets |
|---|---:|---:|---:|---|
| 69-element example, \((c,x,e)=(5,3,7)\) | 5 | 69 | 44 | \(\{m\}\) |
| 77-element example, either unprotected core | 5 | 77 | 44 | \(\{m\}\) |
| 42-element example, \((c,x,e)=(3,2,4)\) | 5 | 42 | 42 | \(\{m,b\}\) |
| \(\Delta\times\Delta\), either core | 6 | 121 | 121 | \(\{m,a,b\}\) |
| \(Q\times\Delta\), core from \(Q\) | 8 | 429 | 363 | \(\{m,a\}\) |
| \(Q\times\Delta\), added Δ core | 8 | 429 | 429 | \(\{m,a,b\}\) |
| \(\Delta\times\Delta\times B_2\), either core | 8 | 484 | 484 | \(\{m,a,b\}\) |

The successful targets equal the independently computed pointed mark orbits in every row. T′, including its stronger pointwise conclusion below, passes throughout.

The arithmetic products used
\[
Q=[(3^4,4^3,5),(8,9,12)]
\]
and the separated presentations described in the verification programs.

### 2.4 Cross-presentation tests

**COMPUTER-ASSISTED.** Among the supplied rank-five presentations:

- 16,214 interval isomorphisms were enumerated;
- these gave 16,538 unprotected pointed cases;
- 9,440 cases moved the mark;
- (TW) passed in every case;
- the twist-subgroup transport identity of Section 5 passed in all 16,538 pointed cases.

An additional search with seed \(337\) made 3,000 construction attempts in ranks six through eight. It accepted 1,148 reduced sum-free presentations and tested 455 unprotected pointed cases. No T or T′ exception occurred. This was a bounded exploratory search.

## 3. PROVED: T′, including protected elements

Write
\[
k=\langle cc\rangle,\quad
m=\langle xe\rangle,\quad
a=\langle cx\rangle,\quad
b=\langle ce\rangle,
\]
and
\[
h=\langle ccc\rangle,\qquad v=\langle cxe\rangle.
\]

The six automorphisms of Δ fix
\[
0,\ k,\ h,\ v,\ t
\]
and permute \(m,a,b\), together with the three coatoms
\[
k\sqcup m,\quad k\sqcup a,\quad k\sqcup b.
\]

### Theorem

Suppose the proposed \(\tau_\sigma\) descends and is an automorphism. If \(\sigma(m)\ne m\), then for every Δ element \(s\ne t\),
\[
\boxed{\quad \tau_\sigma|_{[0,s]}=\operatorname{id}.\quad}
\]

In particular,
\[
\tau_\sigma(s)=s,\qquad
\tau_\sigma(m(s))=m(s).
\]

No protection hypothesis on \(s\) is needed.

### Proof

We use content uniqueness, the arithmetic description of Δ, and
\[
\operatorname{rk}E(d,z)=\operatorname{rk}d+\operatorname{rk}z.
\]

**First, every Δ element is fixed.**

Elements outside \(\operatorname{im}E\) are fixed by definition. Let
\[
s=E(d,z)
\]
be a Δ element inside the image.

If \(d\) is fixed by \(\sigma\), then \(s\) is fixed. Otherwise \(d\) is either an outer atom or one of the three moving rank-two coatoms.

A Δ element has merged content of size five.

If \(d\) is a moving rank-two coatom, its representative consists of two pairs, hence has content size four. Since \(s\) has rank three, the residual family has rank one and content size two. Their union would have content size six, contradicting content uniqueness.

Thus the only remaining case is that \(d\) is an outer atom. Its representative is a distinct-entry pair \(p\). The residual family has rank two and content size three, so it is one triple \(G\).

The family
\[
\{p,G\}
\]
represents a Δ element. The two representatives of any arithmetic Δ element have forms
\[
\{u^3,vw\},\qquad \{u^2,uvw\},
\qquad v+w=2u.
\]
Because \(p\) has distinct entries, it cannot be the equal-entry pair in the second form. Consequently
\[
G=u^3,\qquad \sigma(p)=2u,
\]
where \(\sigma(p)\) here denotes the sum of the pair.

Applying the proposed twist replaces \(p\) by a different outer pair \(q\) and leaves \(G\) unchanged. Its value must again be a Δ element. The same argument forces
\[
\sigma(q)=2u.
\]

But the three outer pair sums are
\[
2c,\qquad c+x,\qquad c+e,
\]
which are pairwise distinct. This is impossible.

Therefore every Δ element is fixed.

**Second, no atom below another Δ element can move.**

At rank one, the only atoms that the proposed twist can move are the three outer atoms of \(t\): coordinates with core coordinate \(0\) are fixed, and the central atom \(k\) is fixed.

Suppose an atom \(r\le s\), with \(s\ne t\), moves. Since \(s\) is fixed, both \(r\) and its distinct image are outer atoms of \(t\) lying below \(s\).

By content uniqueness, the content of \(s\) therefore contains the union of two distinct pairs among
\[
xe,\quad cx,\quad ce.
\]
That union contains all three distinct values \(c,x,e\).

An arithmetic Δ core has exactly three distinct values. Hence the value set of the core of \(s\) is exactly \(\{c,x,e\}\). Its repeated centre must be \(c\): among these three distinct values, only \(c\) satisfies the required midpoint equation. Thus its content is \(c^3xe\), and \(s=t\), a contradiction.

All atoms below \(s\ne t\) are fixed. In Δ, every rank-two element has a different set of atoms below it. Therefore its entire lower interval is fixed. ∎

**Dependencies.** BL and the equivariance theorem are not used. Unprotectedness supplies the map \(E\) and its residual presentation; no further protection argument enters this proof.

## 4. PROVED: Exact arithmetic criteria for a proposed twist

This section gives necessary and sufficient criteria. It does **not** give a bounded classification of all group configurations needed to prove (TW).

### 4.1 Content-and-sum signatures

For a family \(F\), put
\[
\Sigma(F)=(C(F),S(F)),
\]
where \(C(F)\) is its merged content and \(S(F)\) is its multiset of group sums.

Content uniqueness gives
\[
q(F)=q(G)\iff \Sigma(F)=\Sigma(G).
\]

Choose a representative \(K_d\) of each core element \(d\). Both representatives of the top have the same signature. The complete core table is:

| \(d\) | \(C(K_d)\) | \(S(K_d)\) |
|---|---|---|
| \(0\) | \(\varnothing\) | \(\varnothing\) |
| \(k\) | \(c^2\) | \(\{2c\}\) |
| \(m\) | \(xe\) | \(\{2c\}\) |
| \(a\) | \(cx\) | \(\{c+x\}\) |
| \(b\) | \(ce\) | \(\{c+e\}\) |
| \(h\) | \(c^3\) | \(\{3c\}\) |
| \(v\) | \(cxe\) | \(\{3c\}\) |
| \(k\sqcup m\) | \(c^2xe\) | \(\{2c,2c\}\) |
| \(k\sqcup a\) | \(c^3x\) | \(\{2c,c+x\}\) |
| \(k\sqcup b\) | \(c^3e\) | \(\{2c,c+e\}\) |
| \(t\) | \(c^3xe\) | \(\{2c,3c\}\) |

Thus, for residual representatives \(F,G\),
\[
E(d,q_0F)=E(e,q_0G)
\]
holds exactly when
\[
\begin{aligned}
C(K_d)\uplus C(F)&=C(K_e)\uplus C(G),\\
S(K_d)\uplus S(F)&=S(K_e)\uplus S(G).
\end{aligned}                                                    \tag{1}
\]

### 4.2 Well-definedness

**PROVED.** The proposed twist is well defined if and only if, for every equality in (1),
\[
\begin{aligned}
C(K_{\sigma d})\uplus C(F)
 &=C(K_{\sigma e})\uplus C(G),\\
S(K_{\sigma d})\uplus S(F)
 &=S(K_{\sigma e})\uplus S(G).
\end{aligned}                                                    \tag{2}
\]

Equivalently, \(\sigma\times\operatorname{id}\) must preserve the coincidence relation of \(E\).

Only distinct core states need consideration. There are \(\binom{11}{2}=55\) unordered core-state pairs in the table. This is a finite list of signature schemas, with arbitrary admissible residual families as parameters.

A separate bijectivity obstruction is unnecessary. If \(N\) is the order of \(\sigma\), descent gives
\[
\tau_\sigma^N=\operatorname{id}
\]
on the image, and the complement is fixed. Hence every well-defined proposed twist is automatically a permutation.

### 4.3 Restrictions supplied by U1–U3

**PROVED, using Proposition 9.60 and the residual consequences of ANS-332.**

For every residual group \(G\):

\[
xe\not\subseteq G,\qquad
cc\subseteq G\Longrightarrow G=cc.                              \tag{3}
\]

For every residual realization class \(H\) and nonempty proper submultiset \(G\subsetneq H\),
\[
\sigma(G)\notin\{2c,3c\}.                                      \tag{4}
\]

The first restriction in (3) follows from U3, since a residual group containing \(xe\) permits that pair to merge alongside \(t\). The other restrictions follow from U2 by exchanging a terminal core block with the equal-sum residual subgroup.

These conditions eliminate many potential instances of (1).

They also prove the useful special case
\[
\boxed{\quad
\operatorname{supp}(W_0)\cap\{c,x,e\}=\varnothing
\Longrightarrow E\text{ is injective}.
\quad}                                                         \tag{5}
\]

Indeed, the content equality in (1) then separates into its core and residual parts. All eleven core contents in the table are different, so \(d=e\). The residual content and sums then give \(q_0F=q_0G\).

In particular, a nontrivial coincidence requires a residual occurrence of at least one of \(c,x,e\).

### 4.4 Automorphism criterion and minimal witnesses

Let \(I=\operatorname{im}E\) and \(O=P\setminus I\).

**PROVED.** Once descent holds, the proposed twist is an automorphism if and only if it preserves every cover of \(P\).

The sufficiency follows because covers generate order, and the inverse is a positive power of the same cover-preserving permutation.

Covers obtained by evaluating a cover in \(\Delta\times P_0\) are automatically preserved. Covers with both endpoints in \(O\) are fixed.

Consequently every failure has one of four witness schemas:

| Schema | Witness |
|---|---|
| **F** | Two coordinates of \(E\) with equal evaluations but unequal proposed images |
| **II** | A cover inside \(I\), not obtained from a product cover, whose image is not a cover |
| **IO** | A cover from \(I\) to \(O\) whose image is not a cover |
| **OI** | A cover from \(O\) to \(I\) whose image is not a cover |

These witnesses are minimal at the level of the equivalence relation or order: one coincidence pair or one cover suffices. Longer chains need not be tested.

Each cover schema is arithmetic. Every cover has representatives
\[
H\uplus\{A\uplus B\}
\quad\text{and}\quad
H\uplus A^*\uplus B^*,
\]
where \(A,B\) are nonempty, and singleton parts are omitted from the recorded family. Membership in \(I\), evaluation and the proposed images are determined by the signature equations above.

This is an exact finite procedure for each fixed presentation. It is **not** a rank-independent bounded list of literal groups. I have not proved the stronger minimal arithmetic classification requested for the proposed proof of (TW).

### 4.5 Internal image covers must also be retained

**COMPUTER-ASSISTED example; the displayed cover has a direct arithmetic verification.**

Take
\[
W=(4,5^2,6^4,8),\qquad y=(12,16,18),
\qquad(c,x,e)=(6,4,8).
\]
Here
\[
P_0=[(5,5,6),(16)],\qquad |P|=58,
\]
and \(E\) is injective with image size \(44\).

There is an additional cover
\[
E(k,\langle55\rangle)
\prec
E(a,\langle556\rangle).                                       \tag{6}
\]

Indeed,
\[
\{46,556\}\approx\{466,55\},
\]
and splitting \(466\) into \(66\) and the unmerged singleton \(4\) gives \(\{66,55\}\).

The core coordinates \(k,a\) are incomparable. Since \(E\) is injective, (6) is not an evaluated product cover.

Thus an exhaustive obstruction inventory must include additional order relations **inside** \(\operatorname{im}E\), as well as relations with its complement.

### 4.6 The 42-element fibre obstruction

For
\[
W=(1,2,3^3,4^3),\qquad y=(6,9,9),
\]
use \((c,x,e)=(3,2,4)\). The residual realization is \(144\), and
\[
\{14,234\}\approx\{144,23\}.                                   \tag{7}
\]

Both sides have content \(1\,2\,3\,4^2\) and group sums \(\{5,9\}\).

The left side has fixed core coordinate \(v=\langle234\rangle\); the right side uses \(a=\langle23\rangle\). Therefore descent forces \(a\) to be fixed. The successful twist subgroup is
\[
\{\operatorname{id},(m\ b)\},
\qquad m=\langle24\rangle,\quad b=\langle34\rangle.
\]

This explains arithmetically why the twist can exchange \(24\) and \(34\), but cannot send the mark to \(23\).

## 5. PROVED: Transport of the complete obstruction system

Define
\[
H_t(P)=
\{\sigma\in\operatorname{Aut}(\Delta):
       \tau_\sigma\text{ descends and is an automorphism of }P\}.
\]

**PROVED.** This is a subgroup of \(S_3\), since
\[
\tau_\sigma\tau_\rho=\tau_{\sigma\rho}
\]
whenever the twists exist, and inverses exist by finite order.

Let \(\beta:P\to P'\) be an isomorphism between arithmetic presentations, and put
\[
g=\beta_\Delta,\qquad h=\beta_0.
\]

Here I use the allowed equivariance theorem from ANS-335:
\[
\beta E(d,z)=E'(gd,hz).                                        \tag{8}
\]

It gives \(\beta(I)=I'\) and \(\beta(O)=O'\), and transports the coincidence relation and every cover. Consequently
\[
\boxed{\quad
H_{\beta t}(P')=gH_t(P)g^{-1}.
\quad}                                                         \tag{9}
\]

More precisely, whenever the twist exists,
\[
\beta\tau_\sigma\beta^{-1}
   =\tau'_{g\sigma g^{-1}}.                                    \tag{10}
\]

This proves the structural transport proposed in the request.

**CONJECTURAL / UNRESOLVED.** What is still needed is
\[
g^{-1}(m')\in H_t(P)m.                                         \tag{11}
\]
Equation (11) is exactly (TW).

Transporting the obstruction system proves (9), but it does not by itself select the orbit containing the actual mark. The remaining arithmetic assertion is that two actual presentations must select corresponding \(H_t\)-orbits.

I have not proved that assertion. In particular, I have not justified a contradiction merely from transporting an obstruction and exchanging the roles of \(m\) and \(b\).

BL is used here through its established consequence (8). It is not used in the proof of T′ or in the elementary descent and cover criteria.

## 6. The first unresolved obstruction schema: a doubled marked pair

### 6.1 PROVED: A doubled marked pair forbids every mark-moving twist

Suppose \(t\) is unprotected and
\[
F=\{xe,xe\}\in D.
\]
Let \(u=q(F)\). Then
\[
\boxed{\quad
u\notin I,\qquad \mathrm{LC}(u)=\{m\}.
\quad}                                                         \tag{12}
\]

The content of \(u\) is \(x^2e^2\). Every nonzero core state except \(m\) has a representative whose content contains \(c\). Therefore a coordinate for \(u\) could use only core state \(0\) or \(m\).

With core state \(m\), the residual part would require the pair \(xe\), contrary to U3. With core state \(0\), a residual representative with content \(x^2e^2\) and sums \(\{2c,2c\}\) would again consist of two copies of \(xe\), also contrary to U3.

Thus \(u\notin I\). Its representative is uniquely the doubled pair, and its only lower cover is \(m\).

Every proposed twist fixes \(u\). Therefore a twist moving \(m\) fails to preserve the cover \(m\prec u\). ∎

This lemma was checked on all relevant occurrences in the completed catalogue ranges: three rank-five points and two points in the rank-six sample.

The missing presentation-independent statement for this schema is:

> **CONJECTURAL — Doubled-pair rigidity.** If \(t\) is unprotected and \(\{xe,xe\}\in D\), every isomorphism to another arithmetic presentation preserves the mark of \(t\).

(TW) would imply this immediately. The obstruction calculation alone does not prove it.

### 6.2 A rank-eight example beyond the established rank bound

**COMPUTER-ASSISTED, with the orbit obstruction explained directly.**

Take
\[
\begin{aligned}
W&=(17,23,33,39,44,90^2,100^3,110^2),\\
y&=(173,183,200,300),
\end{aligned}
\]
and
\[
(c,x,e)=(100,90,110).
\]

Put
\[
U=(39,44),\qquad V=(17,23,33),
\]
so that
\[
\sigma(U)=83,\qquad \sigma(V)=73,\qquad
\sigma(U)-\sigma(V)=c-x.
\]

The complete reconstructed realization list is
\[
\begin{aligned}
R_A&=\{c^3,xe,xU,eV\},\\
R_B&=\{c^2,cxe,xU,eV\},\\
S&=\{cxe,xe,cU,cV\}.
\end{aligned}                                                   \tag{13}
\]

The interval is reduced and sum-free. The chosen \(t\) is unprotected:

- U1 holds since \(c^2xe\) has sum \(400>300\).
- Above \(t\), the outputs \(200,300\) cannot absorb anything: after retaining \(300\), all remaining target entries are at most \(200\).
- The residual presentation has the unique realization \(\{xU,eV\}\), with no permitted pair of sum \(200\).

The computations give
\[
|P|=1444,\qquad |D|=1525,\qquad |P_0|=75,
\]
and
\[
|\Delta\times P_0|=|\operatorname{im}E|=825.
\]

Its rank sizes are
\[
(1,18,107,304,461,375,152,25,1).
\]

For every proper \(z\ge t\), all six proposed core permutations restrict to automorphisms of \([0,z]\). There are 74 such upper elements and 444 successful restrictions. Thus
\[
C(t)=\{m,a,b\}.                                                 \tag{14}
\]

Globally, the family \(\{xe,xe\}\) packs into \(S\): use its literal \(xe\) and the pair \(xe\) inside \(cxe\). It supplies a rank-two element with sole lower atom \(m\).

Neither \(\{cx,cx\}\) nor \(\{ce,ce\}\) packs into any realization in (13). A triple cannot supply a sole distinct-entry pair atom. Hence no corresponding rank-two element exists over \(a\) or \(b\). Therefore
\[
\operatorname{Aut}(P)_t m=\{m\}.                                \tag{15}
\]

The twist subgroup is also trivial:
\[
H_t(P)=\{\operatorname{id}\}.
\]

This is an explicit rank-eight configuration in which every proper lower interval permits either artificial replacement of the mark, but the whole interval forbids both.

**It is not a counterexample to (TW) or (A).** No second global arithmetic presentation realizing the artificial mark \(a\) or \(b\) has been constructed. Excluding such a presentation is precisely the missing arithmetic step. I make no minimality claim for this example.

## 7. PROVED CONDITIONALLY: From (TW) to (A) and Conjecture 9.39

Assume (TW) in every rank.

Start with any interval isomorphism
\[
\beta:P\longrightarrow P'.
\]
If it preserves every mark, nothing remains.

Otherwise choose a Δ element \(t\) with
\[
\beta(m(t))\ne m'(\beta t).
\]
Theorem 9.51 implies that \(t\) is unprotected. Put
\[
b=\beta^{-1}(m'(\beta t)).
\]

By (TW), some \(\sigma\) gives an automorphism \(\tau_\sigma\) with
\[
\tau_\sigma(t)=t,\qquad \tau_\sigma(m(t))=b.
\]
Set
\[
\gamma=\beta\tau_\sigma.
\]
Then
\[
\gamma(m(t))
 =\beta(b)
 =m'(\beta t)
 =m'(\gamma t).
\]
Thus \(t\) is corrected.

For every other Δ element \(s\), T′ gives
\[
\tau_\sigma(s)=s,\qquad
\tau_\sigma(m(s))=m(s).
\]
Consequently the mark equation at \(s\) is unchanged. The number of incorrect mark equations decreases by exactly one.

There are finitely many Δ elements. Iteration therefore produces a mark-preserving isomorphism. This proves (A). Theorem 9.49 then lifts that isomorphism to the diagrams, proving Conjecture 9.39.

The dependencies are:

| Dependency | Role |
|---|---|
| Content uniqueness and the arithmetic description of Δ | Proof of T′ |
| Proposition 9.60 and its finite rank-four dependencies | Unprotected residual presentations and \(E\) |
| Theorem 9.51 | Every moved mark is unprotected |
| **(TW), still unproved** | Existence of each correcting twist |
| T′, proved here | Other mark equations are unchanged |
| Finiteness of the interval | Termination |
| Theorem 9.49 / Corollary 9.50 | Passage from (A) to diagram reconstruction |

No rank bound is used in this conditional argument. BL and equivariance enter the attempted proof of (TW), not the correction iteration itself.

## 8. Verification record and final status

**COMPUTER-ASSISTED.** The consolidated assertion check returned `PASS`. Additional completed checks included:

- 223,707 coordinate-pair comparisons verifying the signature coincidence criterion;
- 2,191 products verifying closure of the computed twist subgroups;
- independent direct-merge reconstruction of six principal examples/products, totaling 1,222 interval elements;
- independent direct-merge reconstruction of the 1,444-element rank-eight example.

Reproduction commands, from the working folder:

```sh
python3 -B check337.py 5 > rank5.log
python3 -B check337.py 6 97 > rank6.log
python3 -B check337.py examples > examples.log
python3 -B verify337.py > verification.log
python3 -B cross337.py > cross.log
python3 -B explore337.py 3000 > random.log
python3 -B rank8_337.py > rank8.log
python3 -B final_checks337.py > final_checks.log
```

No network was used. No Lean run was performed. Prior-work comparison was limited to the supplied local paper, notes and earlier answers; no novelty claim is made.

**Final status:** T′ is proved in every rank. Descent and automorphism of a proposed twist admit exact arithmetic tests, including additional internal-image covers. The unresolved step is proving that their obstruction system forces the actual marks of two arithmetic presentations into corresponding twist-subgroup orbits. Neither (TW) nor Conjecture 9.39 in every rank is established here.