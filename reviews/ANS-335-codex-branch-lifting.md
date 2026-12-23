# ANS-335: Branchwise lifting and the residual coordinates

**Verdict — COMPUTER-ASSISTED.** BL holds in every rank. Its condition is also necessary, and the lift is unique.

The proof below is a hand induction using the established formal extension results of `lifting.md`, with a finite, independently checked base in ranks at most four. Consequently, its overall status inherits the computer-assisted dependencies of those results. Alignment statement (A) and the rank-five, rank-six and rank-seven classifications are not used.

The consequence about safe realizations holds, with one terminology correction: \(q(D_{\preceq R})\) need not be an ideal of \(P\). The collection of these **branch images**, regarded as subsets of \(P\), is preserved.

For every unprotected \(t\), the coordinate identity for \(E\) holds on its entire domain, including \(d=\langle ccc\rangle\) and residual families lying only below non-safe realizations.

## 1. Tests first

### 1.1 Independent checker

**COMPUTER-ASSISTED.** I wrote the checker from the definitions, without importing the project enumeration programs.

Groups and families are literal multisets. The program:

1. Enumerates realizations by partitioning the input multiset into classes with the prescribed target sums.
2. Enumerates families below each realization by splitting classes.
3. Evaluates every family and constructs the quotient interval.
4. Enumerates every order isomorphism between the intervals being compared.
5. Processes families in increasing rank. For a family \(f\), its image must have value \(\beta q(f)\) and lower-cover set equal to the images of \(\partial f\).

Theorem 9.41(1) makes this candidate unique when it exists. Equality of lower-cover sets recursively verifies that the resulting principal map is an order isomorphism.

As an additional check on the implementation, an independent enumeration by literal packing, without lower-cover recursion, reproduced all families in the 17 realization branches of the six exceptional examples and the 39-element example.

### 1.2 Exhaustive small-value range

**COMPUTER-ASSISTED.** The complete range was:

\[
\text{values in }\{1,2,3,4\},\qquad
\operatorname{rk}P\in\{3,4,5\}.
\]

Every reduced sum-free interval in this range was included. Reducedness gives
\[
r+1\le |W|\le 2r,
\]
so inputs through ten entries suffice.

| Rank | Intervals |
|---|---:|
| 3 | 206 |
| 4 | 655 |
| 5 | 1,852 |
| **Total** | **2,713** |

All automorphisms and all isomorphisms between ordered pairs were covered.

| Quantity | Count |
|---|---:|
| Isomorphisms | 603,160 |
| Isomorphism–family cases | 12,002,410 |
| Cases satisfying BL’s condition | 12,002,237 |
| Cases excluded by the condition | 173 |
| Successful principal lifts | 12,002,237 |
| Disagreements | **0** |

The larger run shared computations between diagrams identical after a permutation of their value names. Its exact key retained every family, the complete fibre partition and the marks. There were 709 such keys and 78,006 representative isomorphisms actually evaluated; multiplicities give the totals above.

This caching was checked against a completed direct run with \(|W|\le8\): both methods gave exactly 209,142 isomorphisms, 2,931,082 family cases, 2,931,032 lifts and 50 excluded cases.

### 1.3 Structured examples and higher ranks

**COMPUTER-ASSISTED.**

| Test set | Isomorphisms | Family cases | BL-admissible cases | Disagreements |
|---|---:|---:|---:|---:|
| Fourteen structured presentations | 500 | 65,846 | 60,089 | 0 |
| Two presentations of \(Q\times\Delta\), rank eight | 48 | 25,344 | 23,120 | 0 |

Here
\[
Q=[(3^4,4^3,5),(8,9,12)].
\]

The rank-eight product was realized arithmetically by multiplying the values of \(Q\) by \(1000\) and adjoining either presentation
\[
[(1,3^3,5),(6,9)]
\quad\text{or}\quad
[(3,4^3,5),(8,12)]
\]
of \(\Delta\). Each product had 429 interval elements, 528 families, six realizations and two \(\Delta\) elements.

The structured tests also included \(\Delta\times\Delta\) and the accepted reduced sum-free examples among
\[
W=(2a-b,a^4,b^4,2b-a),\qquad
y=(2a,3a,2b,3b),
\]
for \(2\le a\le5\), \(a<b<2a\). These include examples with two interacting arithmetic \(\Delta\) cores.

No counterexample was found. These bounded observations are separate from the all-rank proof below.

## 2. The branchwise lifting theorem

Put
\[
A_s=\{c_s^3,x_se_s\},\qquad
B_s=\{c_s^2,c_sx_se_s\}.
\]
Thus \(A_s\) and \(B_s\) are the small and large representatives of a \(\Delta\) element.

Call \(f\) **\(\beta\)-admissible** if
\[
A_s\npreceq f
\quad\text{whenever}\quad
\beta(m(s))\ne m'(\beta s).
\]

### 2.1 Statement and necessity

**PROVED, subject to the finite dependencies stated below.**

For every family \(f\), the following are equivalent:

1. \(f\) is \(\beta\)-admissible.
2. There are \(f'\in D'\) and an order isomorphism
   \[
   \gamma:\downarrow f\longrightarrow\downarrow f',
   \qquad q'\gamma=\beta q.
   \]

Such \(f'\) and \(\gamma\) are unique.

For necessity, suppose \(A_s\preceq f\). Restrict a proposed lift to \(\downarrow A_s\). This principal poset has six elements. Over \(\beta s\), the two representatives have principal posets of sizes six and ten, so \(A_s\) must map to \(A'_{\beta s}\).

The two atoms in this small branch are the central atom \(\langle c_s^2\rangle\) and the mark. The central atom is intrinsically distinguished in the \(\Delta\) interval as the atom below its unique chain coatom. Therefore the restriction must send the mark to the mark. A moved mark makes this impossible.

Uniqueness follows by induction from Theorem 9.41(1): a family is determined by its value and its set of lower covers. This argument also proves compatibility of principal lifts on every intersection of their domains.

### 2.2 Finite base

**COMPUTER-ASSISTED.** In ranks at most four, use the established classification and Proposition 9.43.

For non-value-injective presentations in these ranks, the classification supplies local gluings to the standard representatives. These preserve the diagram and its marks. Thus the only additional principal-lifting checks are the automorphisms of the six exceptional representatives.

The independent checker exhausted every automorphism and every family:

| Class | \(|D|\) | Automorphisms | Moving the mark | Admissible families per moving automorphism |
|---|---:|---:|---:|---:|
| \(\Delta\) | 12 | 6 | 4 | 11 |
| \(C_1\) | 24 | 6 | 4 | 22 |
| \(C_2\) | 36 | 4 | 2 | 34 |
| \(C_3\) | 32 | 2 | 1 | 30 |
| \(C_4\) | 22 | 2 | 1 | 20 |
| \(C_5\) | 19 | 6 | 4 | 17 |

In every case, the families admitting a principal lift were exactly the admissible families.

This is the new finite base check. Its exhaustiveness for arbitrary values uses the cited rank-at-most-four classification, not the small-value census.

### 2.3 Induction and formal extension

**PROVED.** Suppose the statement holds below rank \(r\), and let \(f\) be admissible of rank \(r\ge5\).

Apply Proposition 9.40 to \(q(f)\) and \(\beta q(f)\). We may work in the resulting reduced lower intervals, where \(f\) is a realization and
\[
W=C(f).
\]
Marks and representatives are inherited unchanged.

Every proper \(g\prec f\) is admissible. Its principal lift exists by induction. Uniqueness makes these lifts agree on intersections.

Their union is injective. Indeed, if two families first acquire the same image in some rank, their values agree and, by injectivity in lower ranks, their lower-cover sets agree. Theorem 9.41(1) then makes them equal.

We therefore obtain an order isomorphism
\[
\gamma^-:\downarrow f\setminus\{f\}\longrightarrow J,
\]
where \(J\subseteq D'\) is down-closed.

If \(f\) is simple, every \(\Delta\) core below its value has \(c^2xe\in M\). Theorem 9.51(a) protects every such mark, so the already established Theorem 9.49 supplies the required lift.

Assume \(f\) has at least two members. Normalize \(f\), compose \(\gamma^-\) with the normalization isomorphism, and apply Theorem C and Lemma A of `lifting.md`. Exactly as in its line 295, this constructs \(z\in U\) with
\[
\partial z=\gamma^-(\partial f),
\qquad
\downarrow z=J\cup\{z\}.
\]
The resulting extension
\[
\gamma:\downarrow f\longrightarrow\downarrow z
\]
is a formal order isomorphism.

This construction requires no marks outside \(\downarrow f\).

As in `lifting.md`, line 96, normal-form classification shows that \(z\) is non-simple. Every colour of \(z\) occurs in a lower cover, hence is a value of \(W'\).

It remains to prove \(z\in D'\). Suppose otherwise. Lemma N applies.

### 2.4 Rows N1–N6

**PROVED.** These rows reduce to cases where the source lower interval has no \(\Delta\) elements.

* In N1, N2, N3 and N6, \(\downarrow z\) has one atom and is not a chain. The same argument as `lifting.md`, lines 103–104, forces every member of \(f\) to be a power of one value.
* In N4, normal-form classification forces
  \[
  f=(a^2b)^k.
  \]
* In N5, the chain argument forces
  \[
  f=g^r
  \]
  for one pair \(g\).

Thus \(W=C(f)\) has at most two different values. A \(\Delta\) core needs three different values, so there are no marks in this reduced source interval.

Theorem 9.49 consequently gives a full lift here. Its restriction agrees with \(\gamma^-\) by uniqueness, and its image of \(f\) supplies the required extension.

No hypothesis about marks elsewhere in the original interval has been introduced.

### 2.5 Rows N7–N9: safe inverse witnesses

**PROVED.** The obstruction to copying Theorem B verbatim is its use of \(\alpha^{-1}F'\), with \(F'\notin J\), in lines 124–159. A branch lift does not provide that inverse.

The particular \(F'\) used there is, however, always safe. Therefore inverse induction provides exactly the inverse that is needed.

Write
\[
z=\pi_1^{n_1}\uplus\pi_2^{n_2},
\]
where the pairs of group types are
\[
(cx,cz),\qquad(c^2,cx),\qquad(c^3,cx)
\]
in N7, N8 and N9 respectively. Lemma N gives the realization obtained by replacing one \(\pi_1,\pi_2\) by
\[
T'=cxz,\qquad c^2x,\qquad c^3x.
\]

Choose \(F'\) exactly as in lines 124–129 of `lifting.md`: remove an available pair, or, in N9 with \(\ell=1\), replace a remaining \(c^3\) by \(c^2\). Then:

\[
\operatorname{rk}F'=r-1,\qquad F'\notin J,
\]
and \(F'\) covers the two displayed families \(a',b'\in J\).

The safety check is direct:

* N7: no member contains a repeated triple.
* N8: no member contains a repeated triple.
* N9: the only possible repeated triple has centre \(c\), while every pair contained in a member of \(F'\) contains \(c\). Hence no pair of two distinct outer values can accompany that triple.

Inverse BL in rank \(r-1\) therefore supplies
\[
\delta:\downarrow F'\longrightarrow\downarrow F.
\]
Uniqueness on overlaps gives
\[
\delta(a')=\gamma^{-1}(a'),\qquad
\delta(b')=\gamma^{-1}(b').
\]
Set these two families equal to \(a,b\). Thus \(F\) covers \(a,b\).

Here is the remaining two-cover calculation, including the exceptional possibilities.

| Source shape | \(a,b\) | Possible \(F\) |
|---|---|---|
| Product-of-chains case \(f=A\uplus g^L\) | \(a=A\uplus g^{L-2}\), \(b=A^-\uplus g^{L-1}\) | \(F=A\uplus g^{L-1}\preceq f\) |
| \(f=(p^3)^i q^\ell\), \(\ell\ge2\) | \(a=(p^3)^i q^{\ell-2}\), \(b=p^2(p^3)^{i-1}q^{\ell-1}\) | \(F=(p^3)^i q^{\ell-1}\preceq f\) |
| \(f=(p^3)^i q\), \(i\ge2\) | \(a=p^2(p^3)^{i-1}\), \(b=(p^2)^2(p^3)^{i-2}q\); for \(i=2\), possibly \(b=\{p^3,q\}\) | \(F\preceq f\), or the exceptions below |
| \(f=\{(p^3)^i,u^3\}\), \(u\ne p\) | \(a=(p^3)^i\), \(b=p^2(p^3)^{i-1}u^2\) | \(F=(p^3)^i u^2\preceq f\) |

In the first two rows, \(|W-C(a)|=4\). A rank-\((r-1)\) family covering \(a\) must therefore add a pair; comparison with \(b\) forces that pair to be \(g\) or \(q\).

In the last two rows, \(|W-C(a)|=3\), so a cover either adds a pair or attaches one value to a member. In the last row an attachment cannot create \(u^2\), since \(a\) contains no \(u\).

In the third row, the attachment exceptions require \(q=pv\) and are exactly
\[
F=\{p^2\}\uplus(p^3)^{i-2}\uplus\{p^3v\},
\]
or, when \(i=2\),
\[
F=\{p^2v,p^3\}.
\]
Each misses precisely two copies of \(p\). Membership in \(D\) would force \(F+\{p^2\}\) to be a realization. Its sums would be respectively
\[
\{2p,2p,(3p)^{i-2},3p+v\},
\qquad
\{2p,2p+v,3p\},
\]
which differ from the prescribed
\[
\{(3p)^i,p+v\}.
\]
Thus these exceptions are not in \(D\).

Consequently \(F\preceq f\) in every possible case. Uniqueness then forces \(\gamma F=F'\), contradicting \(F'\notin J\).

This excludes N7–N9 using only a safe inverse witness of smaller rank.

### 2.6 Row N10: the small branch is the exact obstruction

**PROVED.** Suppose
\[
z=(c^3)^i(cx)^\ell,\qquad
W'=C(z)-c+e,\qquad x+e=2c.
\]

Lemma N supplies the target \(\Delta\) element \(t'\) represented by
\[
\{c^3,xe\},\qquad \{c^2,cxe\}.
\]
Let
\[
s=\beta^{-1}(t').
\]
Write its source core as \(p^3uv\), with mark \(\langle uv\rangle\).

The unique coatom of the \(\Delta\) interval having only one atom below it is \(\langle c^3\rangle\). Hence
\[
\beta^{-1}q'(\langle c^3\rangle)=q(\langle p^3\rangle).
\]
This source value has the unique representative \(\langle p^3\rangle\): its content has size three. Therefore
\[
\gamma^{-1}(\langle c^3\rangle)=\langle p^3\rangle. \tag{1}
\]

Apply the formal source-shape analysis R1–R2 in `lifting.md`, lines 117–120 and 167.

* The all-pairs source shape is impossible by (1).
* The shape \(\{(p^3)^i,a^3\}\), whose other factor atom is \(a^2\), is impossible: the preimage of the outer atom \(cx\) must be an outer atom of \(s\), and those pairs have different entries.
* The remaining source shape is
  \[
  f=(p^3)^i q^\ell,
  \]
  including the \(i=1\) case, where
  \[
  q\in\{pu,pv,uv\}.
  \]

If \(q=pu\) or \(pv\), then \(W=C(f)\) lacks the other outer value of the source core \(p^3uv\). This contradicts the existence of \(s\).

If \(q=uv\), then
\[
A_s=\{p^3,uv\}\preceq f.
\]
But \(\beta\) sends its mark \(uv\) to the nonmark outer atom \(cx\) of \(t'\). Thus \(s\) is a moved-mark element forbidden by admissibility.

All possibilities are excluded.

This replaces the inverse images of the small target branch used in `lifting.md`, lines 162–182. Neither that branch nor its mark outside \(J\) needs to be lifted.

Therefore \(z\in D'\), completing the induction and proving BL. ∎

### 2.7 Exact audit of the change to `lifting.md`

**PROVED.**

| Location | Dependence beyond a single branch | Replacement |
|---|---|---|
| Line 297 | Preservation of all marks supplies lifts over every proper lower interval and hence a global \(\alpha^-\). | Lift only proper principal subfamilies of the chosen admissible \(f\), then glue by uniqueness. |
| Lines 103–115 | Global proper-part counts and images are used in N1–N6. | Those source shapes have at most two values, hence no \(\Delta\); established Theorem 9.49 applies automatically. |
| Lines 124–159 | \(\alpha^{-1}F'\) is needed for \(F'\notin J\). | This \(F'\) is safe, so inverse branchwise induction applies. |
| Lines 162–182 | Both target \(\Delta\) representatives and the external mark are pulled back. | The unique chain coatom and the source-shape analysis force either missing content or a forbidden moved small branch. |
| Theorem C and line 295 | Formal principal-poset extension. | No change: these arguments require no marks. |

The alignment statement (A) is not used. “Lemma A” above is the proved additivity lemma, not alignment statement (A).

A useful strengthened formulation follows.

**PROVED.** Let
\[
D_\beta=\{f\in D:f\text{ is }\beta\text{-admissible}\}.
\]
Then the unique principal lifts assemble into an order isomorphism
\[
D_\beta\longrightarrow D'_{\beta^{-1}}
\]
commuting with \(\beta\). Necessity shows that the image is admissible; inverse BL supplies its inverse.

## 3. Consequences

### 3.1 Safe realizations

**PROVED.** Every safe realization \(R\) is admissible for every \(\beta\), so BL maps it to a realization \(R'\).

Moreover, \(R'\) is safe. Otherwise it contains some small representative \(A'_{s'}\). Pulling its six-element principal poset back through the branch isomorphism produces the small representative of \(\beta^{-1}s'\) below \(R\), contradicting safety.

The inverse argument gives a bijection of safe realizations, and
\[
\beta\bigl(q(\downarrow R)\bigr)=q'(\downarrow R').
\]

**Terminology correction.** The phrase “ideals \(q(D_{\preceq R})\)” is not literally correct in general. Already in \(\Delta\), the safe realization
\[
B=\{cc,cxe\}
\]
has a ten-element branch image containing the top but missing \(\langle ccc\rangle\). It is not down-closed in the eleven-element interval.

Thus the asserted bijection is correct for the collection of **branch images as subsets of \(P\)**.

### 3.2 Precise coordinate statement

Let \(t\) be unprotected, with core \(c^3xe\), and put
\[
P_0=[W_0,y_0],\qquad
W_0=W-c^3xe,\qquad
y_0=y-\{2c,3c\}.
\]
Let \(t'=\beta t\), and use primed notation for its core and residual interval.

Write
\[
\beta_\Delta:[0,t]\longrightarrow[0,t']
\]
for the restriction, with both lower intervals identified with their core copies of \(\Delta\). Let
\[
\beta_0:P_0\longrightarrow P_0'
\]
be the isomorphism induced by \(\beta:[t,1]\to[t',1]\) through Proposition 9.60.

For \(z_0=q_0(F_0)\), define
\[
E(d,z_0)=q(K_d\uplus F_0),
\]
where \(K_d\) represents \(d\) in the core diagram. This is independent of both representative choices, by Lemma 2.5.

**PROVED, inheriting the stated computer-assisted dependencies.**
\[
\boxed{\;
\beta E(d,z_0)
=
E'\bigl(\beta_\Delta d,\beta_0z_0\bigr)
\quad\text{for every }d\in\Delta,\ z_0\in P_0.
\;} \tag{2}
\]

This is equivariance of the specified map; it does not assert that \(E\) is injective. For example, when the residual interval contains the pair \(cc\),
\[
E(\langle cc\rangle,0)=E(0,\langle cc\rangle).
\]

### 3.3 Literal core members and elimination of moved small branches

Two elementary consequences of unprotectedness are useful.

**PROVED — Literal-member property.** If either \(A_s\) or \(B_s\), for an unprotected \(s\), packs into a family \(F\), its two groups occur as literal members of \(F\).

If they packed into one member, that member would contain \(c_s^2x_se_s\), contradicting U1. If either packed properly into its assigned member, attaching one additional value would contradict U2.

**PROVED — Admissible representative lemma.** Every residual value \(z_0\in P_0\) has a representative \(F_0\in D_0\) that is admissible for the ambient \(\beta\).

Start with any representative. If a moved small core packs into it, that element is unprotected: protected marks cannot move. By the literal-member property, perform
\[
F_0\longmapsto F_0-A_s+B_s.
\]
Content and sums are unchanged, so this is another residual representative of the same value. The number of members that are pure repeated triples decreases by one: \(c_s^3\) disappears and \(c_sx_se_s\) has three different entries.

Iteration terminates. No assumption about safe residual realizations is needed.

Also:

**PROVED.** No residual group properly contains \(cc\).

Indeed, suppose a residual realization has a class \(G\supsetneq cc\). In the realization containing the core \(B=\{cc,cxe\}\), exchange the core \(cc\) with two copies of \(c\) from \(G\). The new class
\[
cc_{\mathrm{core}}\uplus(G-cc)
\]
has the original sum of \(G\), while the removed residual \(cc\) supplies the output \(2c\). This permits an attachment to the core class \(cc\), contrary to U2.

In particular, no residual member contains \(ccc\).

### 3.4 Two admissible families

Choose the admissible representative \(F_0\) just constructed, and put
\[
G=B\uplus F_0,\qquad
K=\{ccc\}\uplus F_0.
\]

**PROVED.** Both families are \(\beta\)-admissible.

For \(G\), a moved small core would have to occur as two literal members. Its repeated triple must lie in \(F_0\), since neither member of \(B\) contains one. Its distinct outer pair must also lie in \(F_0\), since the only pair member of \(B\) is \(cc\). This contradicts admissibility of \(F_0\).

For \(K\), the only additional possibility uses its core \(ccc\) and a residual pair of sum \(2c\). U3 says that such a pair can only be \(cc\), which is not a pair of distinct outer values.

BL supplies principal lifts of \(G\) and \(K\), agreeing on their common subfamilies.

### 3.5 Additivity on the large branch

**PROVED.** The lift on \(\downarrow G\) is additive between \(B\) and \(F_0\).

Use the minimal-bad-element argument of Lemma A′ in `lifting.md`. A first failure of additivity would be one of:

* E1: two different pairs map to a simple \(u^2v\);
* E2: two equal pairs map to a simple \(u^3\);
* E3: \(\{aaa,aa\}\) maps to a simple \(u^4\).

They are excluded as follows.

* If the core pair lies in \(cxe\), E1 is excluded by Lemma S, since this triple has three different values.
* For the core pair \(cc\), E1 is excluded using the compatible lift of \(K\) and Lemma S with the triple \(ccc\).
* E2 for an outer core pair is impossible because its image is a pair of different values.
* E2 for \(cc\) is impossible in the lift of \(K\): its possible simple image is the image of \(ccc\), violating injectivity.
* E3 would require a residual \(ccc\), which was just excluded.

The lower-cover induction of Lemma A therefore gives additivity.

Let \(\gamma_G\) denote this lift. The large representative \(B\) must map to \(B'\), since the two representatives over \(t'\) have branch sizes ten and six. Hence
\[
\gamma_G(G)=B'\uplus H_0,\qquad H_0=\gamma_G(F_0).
\]
Evaluating at the top and using the frozen upper coordinates gives
\[
q_0'(H_0)=\beta_0(z_0). \tag{3}
\]

Every \(d\ne\langle ccc\rangle\) belongs to the large core branch. Additivity and (3) prove (2) for all these \(d\).

### 3.6 The coordinate \(d=\langle ccc\rangle\)

**PROVED.** Consider the compatible lift on
\[
K=\{ccc\}\uplus F_0.
\]

The preceding arguments exclude E1 and E2. The only additional E3 possibility is
\[
\{ccc,cc\}\longmapsto\langle p^4\rangle,
\]
where \(p\) is the centre of \(t'\).

If this source family occurs, the residual pair \(cc\) occurs. Consider
\[
z=E(t,\langle cc\rangle).
\]
It covers \(t\), and Proposition 9.60 identifies its lower interval as \(C_5\). Its image is the corresponding \(C_5\) cover of \(t'\), with residual pair \(pp\).

In this rank-four interval,
\[
q(\{ccc,cc\})
\]
is the unique rank-three element having only one atom below it. Its image is therefore
\[
q'(\{ppp,pp\}),
\]
not \(q'(\langle p^4\rangle)\).

Thus E3 is excluded as well. Additivity gives
\[
\gamma_K(K)=\{ppp\}\uplus H_0.
\]
The unique chain coatom of \(\Delta\) is preserved, so this is exactly (2) for \(d=\langle ccc\rangle\).

Equation (2) now holds throughout the domain. ∎

### 3.7 Residual families below only non-safe realizations

**PROVED.** The admissible representative lemma addresses this case directly: it replaces representatives over the same residual value and never requires extending the chosen representative to a safe realization.

**COMPUTER-ASSISTED explicit example.** In
\[
Q=[(3^4,4^3,5),(8,9,12)],
\]
the realizations are
\[
R_1=\{333,345,44\},\qquad
R_2=\{333,35,444\},\qquad
R_3=\{3333,44,45\}.
\]
The family
\[
F_0=\{35,444\}
\]
lies below exactly \(R_2\), which is non-safe. Nevertheless,
\[
F_0^*=\{44,345\}
\]
has the same value. Likewise, replacing this small core in \(R_2\) produces \(R_1\).

In \(Q\times\Delta\), four automorphisms move both marks. For each, the coordinate identity was checked at \(d=\langle ccc\rangle\) for both \(F_0\) and \(R_2\). Thus the requested boundary case was tested explicitly, not inferred from safe-realization coverage.

## 4. Verification and dependencies

**COMPUTER-ASSISTED.** Additional checks found:

* 212 coordinate-map cases with no failure;
* 1,012 additivity cases with no failure;
* 42 successful small-to-large representative replacements preserving content and value.

The all-rank argument uses the established normal-form and formal extension results, Lemma N, the small-rank classification and the relevant results cited in `lifting.md`. Their existing finite proofs were not independently regenerated in this task. The new finite base, bounded searches and coordinate checks are identified above. No conjectural step remains in the presented argument.

Programs in the assigned working folder:

```sh
python3 -B census_cached.py
python3 -B census_cached.py 8
python3 -B branch_test.py structured
python3 -B base_cases.py
python3 -B coordinates.py
python3 -B proof_checks.py
python3 -B non_safe_residual.py
```

All final programs use the Python standard library. No network was used. Prior-work comparison was limited to the supplied local paper, `lifting.md` and ANS-334; no external novelty claim is made.

An attempted process inspection with `ps` was denied and abandoned. It did not block any mathematical verification.