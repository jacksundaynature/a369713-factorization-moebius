# REQ-412 — Referee report and extensions

**Verdict: ACCEPT the thin-family theorems, with the proof details below.** Theorem A, Theorem B, and the corollary for elements with at most one blue per block are **CORRECT**. Corollary C has a compressed proof requiring supplementation; the gap is repairable. In fact, its polynomiality holds for **every integer \(z\ge0\)**.

The extension to all blocks with at most two blues, or to all cores with a bounded number of core splittings, remains unproved. Below I give exact obstructions to the direct extensions, two proved subfamilies, and a conditional counting lemma identifying what a successful heap representation would need.

All line references refer to the frozen `NOTE.md`.

## 1. Itemized verdicts

| Item | Lines | Verdict | Finding |
|---|---:|---|---|
| (2.1) | 42–45 | **CORRECT** | Every core block consumes a blue, so each capacity contains at most one core block; that block is thin. |
| (2.2), \(m\le b-2\) | 47–49 | **CORRECT** | Two empty capacities accommodate \((2,0)\) and \((1,1)\) separately. |
| (2.2), \(m=b-1\) | 50–53 | **CORRECT** | The universal quantifier over assignments is essential and is used correctly. |
| (2.2), \(m=b\) | 54–55 | **CORRECT** | The coefficient is one precisely when no assignment leaves a red residual of at least two. |
| Lemma (2.3), necessity | 57–67 | **CORRECT** | Adjacent lowering sites produce an exchange leaving residual two. |
| Lemma (2.3), sufficiency | 68–71 | **CORRECT** | The threshold argument proves the required assertion for every assignment. |
| Lemma (2.3), phantom part | 72–73 | **CORRECT** | Adding one phantom \(1\) converts the special case to the same matching problem. |
| Lemma (2.3), bijection | 62 | **CORRECT** | Finite support and the displayed recurrence uniquely recover every \(r_v\). |
| (2.4), operator identity | 75–79 | **CORRECT** | Use the completed graded space described below. There are no multiplicity factors. |
| Cartier–Foata inversion | 83–89 | **CORRECT** | Operator substitution is locally finite. |
| Run contraction | 91–95 | **CORRECT** | Runs and their contraction are intrinsic to the trace; expansion multiplicities give a bijection. |
| Cancellation identity | 96–98 | **CORRECT** | The binomial cancellation leaves exactly one lowering at each non-deletion occurrence. |
| Theorem A, including ballot conditions | 100–109 | **CORRECT** | Edge projections characterize the trace, and the ballot conditions characterize legality. |
| Sign corollary | 111–112 | **CORRECT** | The parity agrees with rank after restoring the allowed atoms. |
| Theorem B | 117–118 | **CORRECT** | The exponent calculation is correct, including the separate \(L=2\) case. |
| Corollary for \(x\in V_{a,b}\) | 120–121 | **CORRECT** | Follows from the stated support theorem and the thin-core bound. |
| Corollary C | 128–133 | **GAP, repaired** | “\(z\) is large, so the count is polynomial” and positivity of the leading coefficient need arguments. Section 3 supplies them and removes the large-\(z\) restriction. |
| Proposed generalization | 143–149 | **CONJECTURE/HEURISTIC** | Non-local splitting operators can be letters, but the required clique identity is not established. Polynomially many exceptional letter types and \(O(b)\) occurrences alone do not prove the claimed bound. |

The support theorem and general core recurrence in lines 29–36 are treated here as cited inputs. Their applications were also checked independently on the finite ranges in Section 7.

## 2. Verification of the thin-family argument

Write
\[
P=\{(\ell_1,1),\ldots,(\ell_b,1)\},\qquad
a=\sum_i\ell_i,\qquad e=a-2b.
\]

### 2.1. The coefficient calculation

A core block has at least one blue. Thus a capacity \((\ell,1)\) contains at most one core block, necessarily \((q,1)\) with \(q\ge2\). In particular, \(|Q|\le b\).

The atom \((0,2)\) never fits, even after changing the assignment of \(Q\).

If \(|Q|\le b-2\), any assignment leaves two empty capacities. The atoms \((2,0)\) and \((1,1)\) fit separately and jointly, so
\[
c(P,Q)=1-1-1+1=0.
\]

If \(|Q|=b-1\), both individual atoms fit into the empty capacity. They fit jointly if some assignment either leaves an empty capacity of red size at least three or leaves red residual at least two in an occupied capacity. Hence
\[
c(P,Q)=-1
\]
exactly when **every** assignment has empty capacity \(2\) and all occupied red residuals at most one.

If \(|Q|=b\), no blue remains for \((1,1)\). Consequently
\[
c(P,Q)=1-[Q\sqcup\{(2,0)\}\preceq P],
\]
which gives precisely the stated tightness condition.

These are Boolean packing indicators, not counts of assignments.

### 2.2. The nonconsecutive-support lemma

First consider equal-size multisets of scalar parts.

A feasible matching can be sorted: if
\[
p_1\le\cdots\le p_b,\qquad q_1\le\cdots\le q_b,
\]
then a feasible matching exists exactly when \(q_i\le p_i\) for every \(i\).

For a tight \(Q\), the sorted matching therefore lowers every part by zero or one. Let \(r_v\) count the parts lowered from \(v\) to \(v-1\).

If \(r_v,r_{v+1}>0\), exchange the corresponding assigned parts:
\[
v-1\longmapsto v+1,\qquad v\longmapsto v.
\]
This is feasible and leaves red residual two. Thus the support of \(r\) cannot contain adjacent integers.

Conversely, suppose \(Q=P\downarrow r\) and the support is nonconsecutive. Set
\[
\alpha_t=\#\{p\in P:p\ge t\},\qquad
\beta_t=\#\{q\in Q:q\ge t\}.
\]
Then
\[
\alpha_t-\beta_t=r_t.
\]
If some assignment sends \(q\) to a capacity at least \(q+2\), then for both \(t=q+1\) and \(t=q+2\), the capacities at least \(t\) contain all \(\beta_t\) parts at least \(t\), as well as this smaller part. Therefore
\[
r_{q+1}\ge1,\qquad r_{q+2}\ge1,
\]
a contradiction.

For the special case, adjoining the phantom part \(1\) is exact: its assigned capacity is the empty capacity in the original problem. Residual at most one forces that capacity to be \(2\). There is exactly one phantom, so \(r_2=1\). The same exchange and threshold arguments apply.

Finally, if \(n'_v\) denotes the multiplicity after lowering, then
\[
n'_v=n_v-r_v+r_{v+1}.
\]
Starting above the largest occupied value and descending gives
\[
r_v=n_v-n'_v+r_{v+1}.
\]
Thus the lowering data are unique. The recurrence has coefficient one for each resulting multiset, even when several indistinguishable parts are lowered.

### 2.3. The operator identity and its completion

Let \(\mathcal S\) be the set of thin scalar multisets, including the empty multiset. Give a state grade
\[
g(P)=\sum_{\ell\in P}\ell.
\]
There are finitely many states of bounded grade.

The operators act on functions \(\mathcal S\to\mathbb Z\). Every nonidentity transition strictly lowers the grade of the argument. Thus if \(K=I+N\),
\[
K^{-1}=\sum_{j\ge0}(-N)^j
\]
is well defined pointwise: only finitely many terms contribute at any state.

For nonadjacent \(v,w\), the lowering operators touch disjoint inventories and commute. Expanding
\[
\sum_{\substack{I\text{ finite}\\I\text{ nonconsecutive}}}
\prod_{v\in I}x_v
\]
selects exactly the lowering data in Lemma (2.3). The sign is negative precisely when site \(2\) is selected. This proves (2.4) on the completed graded space.

At the empty state, only the identity term survives. Hence the recurrence is exactly
\[
Kw=\delta_\varnothing.
\]

### 2.4. Cartier–Foata inversion

Put \(y_v=-x_v\), and impose commutation for \(|v-w|\ge2\).

For completeness, the formal inversion follows directly from heaps. In a nonempty trace, the minimal occurrences have distinct, pairwise commuting labels. Factoring off an initial clique amounts to choosing a subset of those minimal occurrences. Its total signed contribution is
\[
\sum_{C\subseteq\operatorname{Min}(t)}(-1)^{|C|}=0.
\]
The empty trace contributes one. Therefore
\[
\left(\sum_C(-1)^{|C|}C\right)
\left(\sum_t t\right)=1.
\]

This is the classical Cartier–Foata identity; the original monograph and its electronic edition explicitly present the inversion and its heap interpretation. [Cartier–Foata, *Commutation and Rearrangements*](https://www.mat.univie.ac.at/~slc/books/cartfoa.html)

Substitution of the present operators is legitimate because every nonzero letter application lowers grade. Hence
\[
w=\left(\sum_t t\right)\delta_\varnothing.
\]

### 2.5. Run contraction is a bijection

Order the occurrences of each label \(v\). Consecutive \(v\)-occurrences belong to the same run exactly when no \(v-1\) or \(v+1\) occurs between them. This condition is invariant under swapping commuting letters.

Contract each run to one occurrence. The result is reduced. Contracting a neighboring run cannot remove a separator altogether, so the simultaneous contractions are consistent.

Conversely, expand every occurrence of a reduced trace into a positive number of copies of its label. Its original run boundaries remain separated by neighboring labels. Contracting recovers the reduced trace and all expansion lengths uniquely.

Thus
\[
\{\text{traces}\}
\longleftrightarrow
\{(\text{reduced trace},\text{positive length at each occurrence})\}.
\]

### 2.6. The cancellation

For \(v\ge3\),
\[
y_v=-\sum_{s\ge1}L_v^{(s)},\qquad
L_v^{(r)}L_v^{(s)}=L_v^{(r+s)}.
\]
The coefficient of \(L_v^{(s)}\) in \(y_v^k\) is
\[
(-1)^k\binom{s-1}{k-1}.
\]
Therefore
\[
\sum_{k\ge1}y_v^k
=
\sum_{s\ge1}
\left(\sum_{k=1}^s(-1)^k\binom{s-1}{k-1}\right)L_v^{(s)}
=-L_v^{(1)}.
\]

At site \(2\), \(y_2=D\), so
\[
\sum_{k\ge1}y_2^k=D+D^2+\cdots.
\]

Consequently every surviving non-deletion occurrence lowers exactly one part by one. Their number is \(e\), and their common sign is \((-1)^e\).

### 2.7. Edge words and ballot conditions

Projection to all dependent pairs determines a trace. For a path, edge words with matching occurrence counts can also be glued to a trace: add the edges successively, inserting each new endpoint label into the specified gaps around the shared label. These insertions preserve the previously specified projections.

Here the counts are
\[
\#Z_v=\alpha_v=\#\{\ell_i\ge v\}\quad(v\ge3),\qquad
\#D=b.
\]

At level \(v-1\), after a prefix the inventory is
\[
n_{v-1}+\#Z_v-\#Z_{v-1}.
\]
Thus legality is equivalent to
\[
\#Z_{v-1}\le n_{v-1}+\#Z_v
\]
on every edge-word prefix. The highest level needs no extra inequality because its total number of operations equals its initial inventory.

Reducedness is precisely the separation condition stated in Theorem A. Consecutive unit deletions are allowed: they are the expansion of one contracted deletion run.

This proves
\[
\boxed{w(P)=(-1)^eT(P).}
\]

For \(L=2\), the unique object is \(D^b\), so \(T(P)=1\).

### 2.8. The exponential bound and rank sign

Ignoring ballot and reduction conditions gives
\[
T(P)\le\prod_{v=3}^L
\binom{\alpha_{v-1}+\alpha_v}{\alpha_v}.
\]
Since
\[
\sum_{v=2}^L\alpha_v=a-b,
\]
we obtain
\[
T(P)
\le2^{2(a-b)-\alpha_2-\alpha_L}
\le2^{2a-3b-1}
\qquad(L\ge3).
\]
This proves Theorem B.

For a surviving element with at most one blue per block, the support theorem leaves a thin core, unit blocks, and at most one copy of each allowed size-two atom. If the thin core has red total \(A\), blue total \(B\), and there are \(s\) size-two atoms, then
\[
\operatorname{rank}x=A+s,\qquad e+s=A-2B+s.
\]
The parities agree. Also \(A\le a\), giving
\[
\boxed{|\mu(\hat0,x)|\le4^a.}
\]

## 3. Corollary C: repair and strengthening

**PROVED.** Let every part of \(\rho\) be at least three, and let \(r=\ell(\rho)\). Then
\[
F_\rho(z)=(-1)^e w(2^z\sqcup\rho)
\]
is a polynomial in \(z\) for **all integers \(z\ge0\)**. Its degree is exactly \(r\), with positive leading coefficient.

Fix an upper configuration: all edge words above \(\{2,3\}\), satisfying their ballot conditions and reducedness at sites \(v\ge4\). Let \(H_\rho\) be the number of such configurations.

For a fixed configuration, write the bottom word as
\[
D^{c_0}Z_3D^{c_1}Z_3\cdots Z_3D^{c_r}.
\]
There are exactly \(r\) occurrences of \(Z_3\), and
\[
\sum_{i=0}^r c_i=z+r.
\]

Some internal gaps require a deletion to separate consecutive \(Z_3\)'s. Write these requirements as
\[
c_i\ge h_i,\qquad h_i\in\{0,1\},\qquad h_0=h_r=0.
\]
The ballot inequalities become
\[
\sum_{i>k}c_i\ge r-k,\qquad 0\le k<r.
\]

Put
\[
u_i=c_i-h_i,\qquad H=\sum_i h_i,\qquad N=z+r-H.
\]
We count weak compositions of \(N\), subject to fixed lower bounds on suffix sums.

Without the suffix restrictions, the count is
\[
\binom{N+r}{r},
\]
a degree-\(r\) polynomial with leading coefficient \(1/r!\).

Apply inclusion–exclusion to the bad events
\[
B_k:\quad
\sum_{i>k}u_i\le r-k-1-\sum_{i>k}h_i.
\]
For a nonempty intersection, let \(k\) be its smallest index. Its suffix variables range over a fixed finite set, independent of \(z\). If their sum is \(s\), the remaining \(k+1\) variables contribute
\[
\binom{N-s+k}{k}.
\]
This is a polynomial of degree at most \(k\le r-1\).

There is no small-\(z\) truncation hidden here. The bad-event bound gives
\[
N-s\ge z+k+1-\sum_{i\le k}h_i\ge z+1,
\]
because \(h_0=0\) and \(\sum_{i\le k}h_i\le k\). Thus these binomial expressions count correctly for every \(z\ge0\).

Each upper configuration therefore contributes a polynomial of degree \(r\), with leading coefficient \(1/r!\). Summing gives
\[
\boxed{\deg F_\rho=r,\qquad [z^r]F_\rho(z)=\frac{H_\rho}{r!}.}
\]

Finally, \(H_\rho>0\): lower one original part at a time down to \(2\), leaving deletions aside. Every repeated occurrence at a site \(v\ge4\) is separated by an occurrence at \(v-1\). This constructs an admissible upper configuration.

Indeed, any admissible upper configuration extends at every \(z\ge0\): choose
\[
c_0=z,\qquad c_1=\cdots=c_r=1.
\]

For \(r=0\), the polynomial is the constant \(1\).

Thus the large-\(z\) assertion in the frozen note is correct, and the all-\(z\) assertion follows by the argument above.

## 4. Blocks containing at most two blues

### 4.1. First exact obstruction: incompatible choices of placement

Let
\[
U=(2,1),\qquad V=(1,2),\qquad P=\{U,V\},
\]
and write
\[
R=(2,0),\quad M=(1,1),\quad B=(0,2).
\]

Every proper subset of \(\{R,M,B\}\) packs into \(P\), but the triple does not:

| Subset | Placement |
|---|---|
| \(R,M\) | \(R\) in \(U\), \(M\) in \(V\) |
| \(M,B\) | \(M\) in \(U\), \(B\) in \(V\) |
| \(R,B\) | \(R\) in \(U\), \(B\) in \(V\) |
| \(R,M,B\) | Impossible |

No capacity can contain two of these atoms. Hence
\[
c(P,\varnothing)=1-3+3=1.
\]

This is a minimal-total-size example for the blue-at-most-two family: two core capacities already require total size six; a single capacity with at most two blues cannot accommodate the pair \(M,B\).

The obstruction is stronger than merely observing a non-flag feasible-subset complex. A deterministic placement of \(M\) cannot support both feasible pairs:

- To permit the subsequent placement of \(R\), \(M\) must use \(V\).
- To permit the subsequent placement of \(B\), \(M\) must use \(U\).

Thus “place the atom by one deterministic rule” cannot turn these Boolean existential packing conditions into commuting placement operations.

**Scope of the obstruction.** This disproves the direct identification
\[
\text{feasible atom subsets}=\text{commuting cliques}
\]
and the corresponding deterministic placement model. It does **not** exclude richer operator representations. In particular, a clique action can have state-dependent zero products, and an enlarged state space could retain placement alternatives.

### 4.2. A proved non-thin subfamily

Despite that obstruction, another choice of letters works for
\[
P=U^iV^j.
\]

**PROVED.**
\[
\boxed{w(U^iV^j)=1\qquad(i,j\ge0).}
\]

Every lower core is \(U^pV^q\), with \(p\le i,\ q\le j\). Occupied capacities have no residual supporting an atom.

If one \(U\)-capacity is empty, the available atoms are \(R,M\), giving coefficient \(-1\). An empty \(V\)-capacity similarly gives \(-1\). One empty capacity of each type gives the triangle-boundary example above, with coefficient \(+1\). All other nontrivial deletion patterns have coefficient zero.

Consequently
\[
K=(I-D_U)(I-D_V),
\]
where \(D_U,D_V\) delete one core block of the indicated type. The constant function \(1\), extended by zero outside nonnegative indices, satisfies
\[
K1=\delta_{(0,0)}.
\]
Uniqueness of the triangular inverse proves the formula.

This also illustrates why the raw-atom obstruction is not a universal prohibition on other clique descriptions.

### 4.3. The rank-sign rule fails without any core splitting

Set
\[
W=(2,2),\qquad P=UW^2.
\]
Then
\[
\boxed{w(P)=-1,\qquad \operatorname{rank}P=8.}
\]
Every block has at most two blues, yet the value has the opposite sign from \((-1)^{\operatorname{rank}P}\).

Here is a finite core-recurrence certificate. The listed rows are all lower cores. The entries follow from packing the three atoms; the smaller \(w\)-values follow recursively.

| \(Q\) | \(c(P,Q)\) | \(w(Q)\) |
|---|---:|---:|
| \(\varnothing\) | 0 | 1 |
| \(U\) | 0 | 1 |
| \(V\) | 0 | 1 |
| \(W\) | 0 | −1 |
| \(U^2\) | −1 | 1 |
| \(UV\) | −1 | 1 |
| \(V^2\) | −1 | 1 |
| \(UW\) | −1 | −1 |
| \(VW\) | −1 | −1 |
| \(W^2\) | −1 | 0 |
| \(U^3\) | 1 | 1 |
| \(U^2V\) | 1 | 1 |
| \(UV^2\) | 1 | 1 |
| \(U^2W\) | 1 | −1 |
| \(UVW\) | 1 | 0 |
| \(UW^2\) | 1 | −1 |

For example, the smaller values used here are obtained from
\[
w(W)=-1,\quad w(UW)=w(VW)=-1,\quad
w(W^2)=0,\quad w(U^2W)=-1,\quad w(UVW)=0.
\]
The values involving only \(U,V\) are covered by Section 4.2.

For the proper rows, the coefficient-weighted sum is
\[
-\underbrace{(1+1+1-1-1+0)}_{=1}
+\underbrace{(1+1+1-1+0)}_{=2}
=1.
\]
Thus the recurrence gives \(w(UW^2)=-1\).

An independent calculation directly from the original reduced partition interval gives 112 elements and proper-lower Möbius sum \(1\), confirming the certificate.

This is an obstruction to extending the **one-sign reduced-trace formula**. It is not a counterexample to an exponential absolute-value bound.

### 4.4. A further proved exponential subfamily

There is an elementary exponential bound when both coordinates of every core block are at most two.

**PROVED.** For every core \(P\) consisting of \(U,V,W\), with red total \(a\),
\[
\boxed{|w(P)|\le484^a.}
\]

Every refinement uses only block vectors in \(\{0,1,2\}^2\). Across these block types there are exactly eleven unordered binary splitting rules:

- one each for \((2,0),(1,1),(0,2)\);
- two each for \(U,V\);
- four for \(W\).

Repeated copies do not create additional distinct choices of a rule. Thus every element has at most eleven downward covers.

Let the interval rank be \(R\). It has at most \(11^R\) saturated chains. Every chain between its endpoints extends to a saturated chain, and a saturated chain contains at most \(2^R\) choices of subchain. The chain formula for the Möbius function therefore gives
\[
|w(P)|\le22^R.
\]

If \(P\) has \(m\) blocks and blue total \(b\), then \(b\le2m\) and \(m\le a\). Hence
\[
R=a+b-m\le a+m\le2a,
\]
which proves the claim.

This bound is deliberately crude. It supplies a uniform exponential estimate for a non-thin family, but does not handle unbounded red coordinates in blue-two blocks.

## 5. Bounded numbers of core splittings

A precise interpretation of the splitting parameter is needed. Define \(\sigma(P)\) to be the maximum number of binary core-to-two-core splits along a downward refinement history.

### 5.1. Exact formula for the splitting budget

**PROVED.** For a core block \((u,v)\), the maximum number of disjoint core descendants is
\[
d(u,v)=\min\!\left(u,v,\left\lfloor\frac{u+v}{3}\right\rfloor\right).
\]
Consequently
\[
\boxed{\sigma(P)=\sum_{(u,v)\in P}\bigl(d(u,v)-1\bigr).}
\]

The upper bound follows because each descendant consumes at least one red, one blue, and three units in total.

For attainability, let \(k=d(u,v)\). Choose \(x\) copies of \(U\) and \(k-x\) copies of \(V\). They fit when
\[
k+x\le u,\qquad 2k-x\le v.
\]
An integer \(x\) exists because
\[
\max(0,2k-v)\le\min(k,u-k),
\]
using \(k\le u,v\) and \(3k\le u+v\). These descendants can be separated successively by \(k-1\) core splits.

Conversely, the leaves of any binary splitting tree consume disjoint material. A tree with \(s\) splits has \(s+1\) core leaves, including branches subsequently discarded. This proves the upper bound on the number of splits.

For blocks with blue coordinate at most two, this simplifies to
\[
\boxed{\sigma(P)=\#\{(\ell,2)\in P:\ell\ge4\}.}
\]

### 5.2. The obstruction already occurs at \(j=0\)

The core \(UW^2\) in Section 4.3 has \(\sigma(P)=0\): all its blocks have size at most four, so no block can contain two cores of minimum size three. Nevertheless its rank sign fails.

The placement obstruction \(UV\) also has \(\sigma(P)=0\).

Thus bounded splitting count does not control all departures from the thin mechanism. Even at \(j=0\), short blue-two blocks introduce incompatible placement choices and additional cancellations.

I do **not** obtain a bound of the proposed strength for all \(\sigma(P)\le j\). Nor do these examples disprove such a bound. They show that treating core splittings as the only exceptional events is insufficient.

## 6. Splitting letters, non-local heaps, and the proposed bound

### 6.1. Splittings can be letters

There is no difficulty in defining a letter
\[
S_{v;u,w}
\]
that replaces one block \(v\) by \(u,w\), with coefficient one and value zero when unavailable. Letters whose full inventories are disjoint commute. This gives a representation of a partially commutative monoid.

A non-local footprint is also compatible with ordinary heap theory: pieces need not occupy consecutive sites. Thus the failure of the **path** dependence graph does not imply failure of every heap model.

The missing identity is
\[
K=\sum_{\text{cliques }C}(-1)^{|C|}\prod_{\lambda\in C}Y_\lambda
\]
for the actual Boolean core kernel. Defining letters does not establish this identity.

Summing over placements introduces another issue: it counts assignments, whereas \(c(P,Q)\) uses an existence indicator. An exact model must account for this distinction.

### 6.2. Both orientations require care

If splitting and its reverse merger are both admitted as unmarked counting letters, local finiteness can fail. The smallest example is
\[
\{(4,2)\}
\xrightarrow{\text{split}}
\{U,U\}
\xrightarrow{\text{merge}}
\{(4,2)\}.
\]
Arbitrarily many repetitions give nonzero words at the same state.

Accordingly, a usable inversion must choose a consistent decreasing orientation, retain formal degree variables, or prove another resummation. The grade argument used in the thin theorem does not apply to an unrestricted mixture of both directions.

### 6.3. A useful bound for the complete thin inverse

The thin argument gives more than its empty-target column.

Let \(R=K^{-1}\) on thin states. If \(R(P,Q)\ne0\), write
\[
d=|P|-|Q|,\qquad \Delta a=a(P)-a(Q).
\]
After run contraction, there are \(d\) unit deletions and
\[
m=\Delta a-2d
\]
unit lowerings. Their counts at each site are forced by inventory balance.

The same edge-projection bound gives
\[
|R(P,Q)|\le4^{m+d}\le4^{\Delta a}.
\]
Thus
\[
\boxed{|K^{-1}(P,Q)|\le4^{a(P)-a(Q)}.}
\]

This is a genuine estimate on intermediate transitions. It may be useful in an extension, but it does not by itself control the number of intermediate states or the missing exceptional kernel.

### 6.4. Conditional counting lemma

The following makes the proposed \(e^{O(b\log a)}C^a\) strategy precise.

**PROVED, conditional on the stated representation.** Suppose a reduced-trace representation has:

1. regular letters whose dependence graph is a disjoint union of paths;
2. at most \(a\) regular occurrences;
3. at most \(cb\) exceptional occurrences, for a fixed constant \(c\);
4. polynomially many exceptional letter types in \(a+b\);
5. each exceptional type dependent on at most \(d\) regular types, for fixed \(d\);
6. regular occurrence counts determined by the endpoints and the exceptional subtrace.

Then its number of objects is at most
\[
4^a\exp\!\bigl(O(b\log(a+b))\bigr).
\]
When \(b\le a\), this has the requested form
\[
\exp(O(b\log a))\,C^a.
\]

**Proof.** Fix a canonical word for the exceptional subtrace. If it has \(m\) occurrences and the exceptional alphabet has size \(N\), there are at most \(N^m\) such words.

The regular–regular edge projections have at most \(4^a\) possibilities. For each dependent regular–exceptional pair, its projection has at most
\[
\binom{n_v+m_s}{m_s}\le(a+m)^{m_s}
\]
possibilities. Summing \(m_s\) over these pairs gives at most \(dm\), so these projections contribute at most \((a+m)^{dm}\).

Dependent exceptional–exceptional projections are already determined by the fixed exceptional word. All dependent-pair projections together determine the trace. Summing over \(m\le cb\) proves the bound. ∎

A split touches only three block types, so bounded incidence with local lowering letters is plausible. What remains unproved is the exact kernel representation and a cancellation rule producing these reduced objects.

A more general monoid or category inversion is possible formally, but its existence alone supplies no bound on the resulting Möbius coefficients.

## 7. Independent exact checks and the broken control

The independent programs and their output certificates are in the working directory:

- `check412.py`, `check412_results.json`;
- `poly412.py`, `poly412_results.json`;
- `obstructions412.py`, `obstructions412_results.json`.

The definition-level calculation enumerates all reduced partitions fitting each capacity, forms the full lower set by combining these refinements and removing duplicate multisets, and applies
\[
\mu(\varnothing)=1,\qquad
\mu(P)=-\sum_{Q<P}\mu(Q).
\]
It does not use the core recurrence to compute these values.

The trace calculation enumerates canonical representatives under commuting-letter swaps. It does not use the frozen edge-word dynamic program.

**NUMERICAL — exact integers, stated ranges:**

| Check | Range | Result |
|---|---|---|
| Theorem A against definition-level Möbius values | Every thin core with \(1\le b\le4,\ 0\le e\le8\): 128 cores | 0 mismatches |
| Coefficients and Lemma (2.3) | Every lower core of those 128 cores: 3,542 pairs | 0 mismatches |
| Support prediction, Theorem A, and \(4^a\) bound | Every \(x\in V_{a,b}\), \(0\le a\le6,\ 0\le b\le4\), with at most one blue per block: 476 elements | 0 mismatches |
| Broken control: omit reducedness | Same 128 thin cores | 92 mismatches |
| Polynomial counts and leading coefficients | The 13 \(\rho\)'s listed in the note, each \(z=0,\ldots,11\): 156 values | All finite-difference checks passed |
| Zero-split sign counterexample | \(UW^2\), full reduced lower interval of size 112 | \(w=-1\) |
| Bounded-coordinate branching certificate | All binary splits of vectors in \(\{0,1,2\}^2\) | Exactly 11 rules |

The smallest broken control encountered was
\[
P=\{(3,1),(3,1)\}.
\]
The correct value is \(w(P)=1\). Omitting reducedness counts two legal words,
\[
Z_3Z_3DD,\qquad Z_3DZ_3D,
\]
instead of retaining only the second one.

The independent polynomial checks also reproduced the two displayed examples:
\[
F_{(3,4,5)}(z)=\frac{(z+1)(8z^2+67z+144)}6,
\]
\[
F_{(4,3,3,3)}(z)=\frac{(z+1)(z+3)(z+4)(z+5)}6.
\]

All computation was single-threaded, one job at a time, with a 55-second limit per computational invocation. The successful main check took about 2.39 seconds.

### Frozen numerical claims

The frozen directory does not include `mlow_7.pkl`, `mlow_10.pkl`, or `thin_poly.py`. Therefore the historical totals and maxima in lines 123 and 155–164 cannot all be certified from the delivered artifacts alone.

The sample-generation code in `thin_trace.py` does produce 195 inputs. Its actual ranges are
\[
\begin{array}{c|c}
b& e\\ \hline
1,2,3&0,\ldots,11\\
4&0,\ldots,6\\
5&0,\ldots,5\\
6&0,\ldots,4.
\end{array}
\]
Thus “\(b\le6,e\le11\)” is a bounding envelope, not an exhaustive rectangle.

These are reproducibility limitations of the historical numerical record, not counterexamples to the theorems.

## 8. What follows for \(\nu(a,b)\)?

### 8.1. Direct consequences

For \(b=1\), the top element itself belongs to the thin family, and
\[
\boxed{\nu(a,1)=(-1)^a.}
\]
The cases \(a=0,1\) are the unit and size-two cases; \(a\ge2\) follows from the one-block thin formula.

By color symmetry, the analogous assertion holds for \(\nu(1,b)\).

For \(a,b\ge2\), the one-block core \(\{(a,b)\}\) is outside the thin family. The theorem does not directly estimate its Möbius value.

### 8.2. The entire thin contribution has an exponential bound

There is a useful aggregate consequence.

Let \(\mathcal T_{a,b}\) be the elements of \(V_{a,b}\) with at most one blue per block, and put
\[
M_{\rm thin}(a,b)=
\sum_{x\in\mathcal T_{a,b}}|\mu(\hat0,x)|.
\]

**PROVED.**
\[
\boxed{M_{\rm thin}(a,b)\le4p(a)\,4^a,}
\]
where \(p(a)\) is the ordinary partition number. In particular, for \(a\ge1\),
\[
\boxed{M_{\rm thin}(a,b)\le2\cdot8^a.}
\]

Indeed, a nonzero term consists of a thin core, unit blocks, and optional single copies of \((2,0)\) and \((1,1)\). There are at most four atom choices.

For each choice, the thin-core scalar parts form a partition into parts at least two with total at most \(a\). The number of all such partitions is \(p(a)\): append enough ones to reach total \(a\), or remove all ones to invert this operation. The ambient red and blue unit counts are then determined. Hence there are at most \(4p(a)\) nonzero terms, each bounded by \(4^a\).

Finally, \(p(a)\le2^{a-1}\), by comparison with compositions.

### 8.3. Why this does not bound the remaining contribution

For \(a,b\ge2\), Möbius cancellation gives
\[
\nu(a,b)
=
-\sum_{x\in\mathcal T_{a,b}}\mu(\hat0,x)
-\!\!\sum_{\substack{x<\hat1\\x\notin\mathcal T_{a,b}}}
\mu(\hat0,x).
\]
The first sum is exponentially bounded as above. The second remains uncontrolled.

Grouping by the thin part does not produce a product formula. The example already proved gives
\[
w(U)=1,\qquad w(W^2)=0,\qquad w(UW^2)=-1,
\]
so
\[
w(UW^2)\ne w(U)\,w(W^2).
\]

Moreover, the group with **empty thin part** already contains the one-block core \(\{(a,b)\}\) itself when \(a,b\ge2\). Thus grouping alone does not remove the original difficult term.

The thin theorem therefore proves a uniform exponential bound for a substantial sub-sum, but does **not** presently prove an exponential bound for \(\nu(a,b)\).

## 9. Scope, independence, and remaining claims

The established conclusions are:

- **PROVED:** Theorem A, Theorem B, the rank-sign consequence, and the \(4^a\) corollary.
- **PROVED:** Corollary C for every integer \(z\ge0\).
- **PROVED:** The two explicit non-thin subfamily results, the splitting-budget formula, the counterexamples, the conditional trace-counting lemma, and the aggregate thin-mass bound.
- **NUMERICAL:** Only the finite checks and ranges specified in Section 7.
- **UNRESOLVED:** The proposed bound for all blue-at-most-two cores, for all bounded-splitting-budget cores, and for \(\nu(a,b)\) in general.

Neither `ANS-396` nor `ANS-398` was opened. The mandatory project status file contains brief summaries of them; no argument here relies on those summaries. The frozen note was read before the written derivations were constructed, so this is not a blind derivation of its main theorem. The independent checker was written before the frozen programs were read.

External searches on **2026-12-24 JST** covered Cartier–Foata inversion, trace projections, Lallement-type inversion, multiset-partition Möbius functions, OEIS A369713, and A369713 queries restricted to the two specified GitHub projects. Relevant results included the [Cartier–Foata edition](https://www.mat.univie.ac.at/~slc/books/cartfoa.html), the [factorization-poset paper](https://arxiv.org/abs/2611.18194), [OEIS A369713](https://oeis.org/A369713), and the [Left to Solve problem page](https://lefttosolve.com/p/oeis-a369713). This was not an exhaustive pull-request audit. **No novelty claim is made.**

---

*Editorial note (2026-12-24; added on publication, not part of the report).* The report is about a working note (`NOTE.md`, not included), written before the text of [AMR-2026-027](../papers/level-decomposition/paper.md). The letter w of the report is ω in the paper. Its results on thin cores are Lemma 3.2 and Corollary 4.2 of the paper; Section 7.1 of the paper takes two examples from the report. Corollary C (Section 3) and the results of Sections 4 to 6 and 8 of the report on other families are not stated in the paper in that form. The programs written for the review are not included. The report above is unchanged. SHA-256 of the original report: `ebdeb5560e9f497558eea6f4078e91faffb7d1cffea404f71aa6721cdea8d326`.
