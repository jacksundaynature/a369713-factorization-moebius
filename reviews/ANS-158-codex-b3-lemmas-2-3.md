# ANS-158 — Partial proofs and a reduction of the remaining boundary map

**Status: the all-\(a\) problem remains unresolved.** I do not have a proof or counterexample for Lemmas 2 and 3 in their full generality.

The following statements are **PROVED** below. Write
\[
Q_{k,l}:=(\hat0,\{(k,2),(l,1)\}),\qquad a=k+l.
\]

1. Besides the supplied endpoint cases,
   \[
   Q_{k,1}\simeq \Sigma\bar V_{k,2},\qquad
   Q_{1,l}\simeq S^l,\qquad
   Q_{2,l}\simeq S^{l+1}.
   \]
   Thus Lemma 2 holds for every \(a\) when
   \[
   l\in\{0,1,a-2,a-1,a\},
   \]
   retaining only valid indices.
2. The additional interval \(Q_{3,2}\) is homotopy equivalent to three copies of \(S^4\). Consequently, the arguments here prove Lemma 2 for every \(a\le5\).
3. The summands of the target of \(\partial\) indexed by triples containing \(0\) or \(1\) are generated integrally by the two source summands indexed by \(y_0,y_1\).
4. In particular, the cokernel in Lemma 3 is naturally isomorphic to the cokernel of the smaller map
   \[
   \boxed{
   \partial_{\ge2}:
   \bigoplus_{l=2}^{a-4}
      \widetilde H_{a-1}(Q_{a-l,l};\mathbb Z)
   \longrightarrow
   \bigoplus_{\substack{2\le p\le q\le r\\p+q+r=a}}
      \widetilde H_{a-2}(L(p,q,r);\mathbb Z).
   }
   \tag{1}
   \]
   An empty direct sum means zero. This proves Lemma 3 for \(a\le5\).

**CONJECTURE / unresolved:** integral surjectivity of (1), and top-degree concentration for the remaining general family \(Q_{k,l}\) with \(k\ge3,\ l\ge2\). The isolated case \(Q_{3,2}\) is proved here.

The supplied Theorem A, Lemma 1, and the equivalence between the \(S\)- and \(V\)-lower intervals are used as established inputs.

## 1. PROVED: top-degree freeness is automatic

The dimension of \(\Delta Q_{k,l}\) is \(a-1\). Therefore
\[
\widetilde H_{a-1}(Q_{k,l};\mathbb Z)
=
\ker\!\left(
C_{a-1}\longrightarrow C_{a-2}
\right)
\]
is a subgroup of a finitely generated free abelian group, hence is free.

Thus the unresolved content of Lemma 2 is the vanishing of homology below degree \(a-1\). Freeness in that degree does not require a separate argument.

## 2. PROVED: splitting a block of size two

The following elementary observation will also give the compatibility needed for the boundary map.

### 2.1. Singleton cancellation

Adding fixed singleton blocks is an order embedding of multiset-partition posets.

Indeed, in any merging realization, a singleton target block must receive an identical singleton source block. Canceling these source and target blocks gives a merging realization on the remaining blocks.

Consequently, if a top partition contains specified singleton blocks, deleting those singletons identifies its whole lower interval with the corresponding lower interval on the smaller multiset.

### 2.2. A size-two block lemma

Let \(q\) be a block consisting of two singleton colors, possibly equal. For a partition \(x\), let \(g(x)\) split every occurrence of \(q\), except one if any are present, into its two singleton constituents.

Then \(g\) is an order-preserving, idempotent map with \(g(x)\le x\).

To verify order preservation, start with a merging realization of \(x\le y\).

- If \(y\) has no \(q\)-block, splitting source \(q\)-blocks preserves the realization.
- If both \(x\) and \(y\) contain \(q\), arrange that one source \(q\) goes to one target \(q\). If necessary, exchange a source \(q\) consumed by a larger target with the two singleton source blocks forming a target \(q\). The exchanged collections have the same multiset.
- Splitting every other source and target \(q\) now preserves the merging realization.
- If \(x\) has no \(q\), every target \(q\) was already formed from its singleton constituents, so splitting these target blocks is harmless.

This proves the assertion about \(g\).

There are two consequences.

**Repeated-block case.** If a top partition \(t\) contains at least two copies of \(q\), then
\[
L(t)\simeq *.
\tag{2}
\]
Indeed, \(g\) restricts to \(L(t)\), and its image has maximum \(g(t)<t\).

**Single-block case.** Suppose \(t\) contains exactly one copy of \(q\). Let \(c\) be obtained by splitting that copy into singletons, and suppose \(c>\hat0\). Then
\[
L(t)\setminus\{c\}\simeq *,
\qquad
L(t)\simeq \Sigma L(c).
\tag{3}
\]

Here is a proof of the first assertion. The map \(g\) preserves \(L(t)\setminus\{c\}\): its value can equal the \(q\)-free partition \(c\) only when its input is \(c\).

On its image, define \(h\) by retaining a \(q\)-block if present and otherwise merging its two singleton constituents into \(q\). Those constituents exist because the partition refines \(t\), whose \(q\)-block must be formed from them. The only partition sent to \(t\) is \(c\), which was removed.

The map \(h\) is an ascending closure operator. Order preservation follows by following the singleton constituents of a target \(q\), or of the singleton blocks used to create it. Its image has minimum: the partition consisting of one \(q\) and all remaining entries as singletons. Thus the punctured interval is contractible.

Finally, \(c\) is maximal in \(L(t)\). Adding it attaches a cone on \(L(c)\) to a contractible complex, proving (3).

### 2.3. Applications

Take \(q=(1,1)\) and
\[
t=\{(k,2),(1,1)\}.
\]
Splitting \(q\) gives
\[
c=\{(k,2),(1,0),(0,1)\}.
\]
Singleton cancellation identifies \(L(c)\) with \(\bar V_{k,2}\). Hence
\[
\boxed{Q_{k,1}\simeq\Sigma\bar V_{k,2}.}
\tag{4}
\]
Theorem A proves Lemma 2 for this entire family.

The same argument gives, whenever \(p,q\ne1\) and \(p+q\ge2\),
\[
\boxed{L(1,p,q)\simeq\Sigma L(p,q).}
\tag{5}
\]
The suspension isomorphism is specifically the connecting map obtained by deleting the coatom formed by splitting \((1,1)\).

If a triple contains at least two entries equal to \(1\), its lower interval is contractible by (2). These zero summands can therefore be discarded from the boundary-map target.

Taking \(q=(0,2)\) also recovers the supplied endpoint
\[
Q_{0,l}\simeq\Sigma\bar V_{l,1}\simeq S^{l-1}
\qquad(l\ge1).
\tag{6}
\]

## 3. PROVED: the families \(Q_{1,l}\) and \(Q_{2,l}\)

This section works in \(S\). The supplied lower-interval equivalence transfers the conclusions to \(V\).

Use the notation
\[
J(i,j)=\{(i,2),(j,1)\},\qquad
D(u,v,w)=\{(u,1),(v,1),(w,1)\},
\]
with enough red singletons to supply the ambient total. These symbols denote flagless elements. A flag is a block \((2,0)\).

A \(D\)-element with two entries equal to \(1\) is absent from \(S\).

### 3.1. The flag complement

For a lower interval \(P=Q_{k,l}\), let \(W\) consist of the flagless elements for which adding a red pair is impossible or leaves \(P\). Then
\[
B=P\setminus W
\]
is contractible: adding the red pair is a closure operator, and the flagged image has minimum the red-pair atom.

The set \(W\) is an upper set. Indeed, if an element can be coarsened to a flagged element, its red pair can already be formed from two red singleton source blocks.

The membership tests are explicit:

- \(J(i,j)\le J(k,l)\) precisely when \(i\le k,\ j\le l\).
- Its flagged version lies below the top precisely when, additionally,
  \[
  k-i\ge2\quad\text{or}\quad l-j\ge2.
  \]
- A flagless \(D(u_1,u_2,u_3)\) lies below the top precisely when some index \(i\) satisfies
  \[
  u_i\le l,\qquad \sum_{j\ne i}u_j\le k.
  \]
  Its flagged version lies below the top precisely when one such assignment also satisfies
  \[
  l-u_i\ge2
  \quad\text{or}\quad
  k-\sum_{j\ne i}u_j\ge2.
  \tag{7}
  \]

An exceptional \(D\)-element has total red deficit at most two: if the deficit were at least three, some feasible assignment would have a slack of at least two.

We use two elementary deletion facts:

- A vertex whose strict upper set has a minimum can be deleted without changing homotopy type.
- Adding a maximal vertex attaches a cone on its open lower interval. A contractible lower interval therefore does not change homotopy type.

### 3.2. The exceptional sets

For \(k=1,2\), put
\[
\begin{aligned}
c&=J(k,l-1),&d&=J(k-1,l),&e&=J(k-1,l-1),\\
z&=D(0,k,l),&u&=D(0,k-1,l),\\
v&=D(0,k,l-1),&w&=D(0,k-1,l-1).
\end{aligned}
\]

Tests (7) give the following complete list.

| Parameters | \(W\) |
|---|---|
| \(k=1,\ l\ge3\) | \(c,d,e,z,u,v,w\) |
| \(k=1,\ l=2\) | \(c,d,e,z,u\) |
| \(k=2,\ l\ge4\) | \(c,d,e,z,u,v,w\) |
| \(k=2,\ l=3\) | \(c,d,e,z,u,v\) |
| \(k=2,\ l=2\) | \(c,d,e,z,u\), with \(v=u\) |

For completeness, in the generic cases the large entry \(l\) or \(l-1\) must occupy the single-blue slot. The remaining pair has total \(k\) or \(k-1\), giving exactly the displayed triples. The exceptional changes are:

- For \((k,l)=(1,2)\), \(v\) has two entries equal to \(1\), and \(w=D(0,0,1)\) admits a flag.
- For \((2,3)\), \(w=D(0,1,2)\) admits a flag by assigning the entry \(1\) to the single-blue slot.
- For \((2,2)\), \(v=u\), and \(w=D(0,1,1)\) is excluded from \(S\).

In the seven-element cases, the relations between adjacent levels are
\[
w<u,v,e,\qquad
u<d,z,\qquad
v<c,z,\qquad
e<c,d.
\tag{8}
\]

Delete \(c\). Then delete \(e\) under \(d\), delete \(v\) under \(z\), and delete \(w\) under \(u\), whenever these vertices are present and distinct. The result is
\[
R=B\cup\{u,d,z\},
\qquad u<d,z.
\tag{9}
\]
The same conclusion follows in each exceptional case from its displayed list.

### 3.3. The case \(k=1\)

First consider \(R\setminus\{d\}\). The vertex \(u\) can be deleted under \(z\), leaving \(B\cup\{z\}\).

The lower link of \(z\) is
\[
L(z)\setminus\{u,v,w\}\quad(l\ge3),
\]
or \(L(z)\setminus\{u\}\) when \(l=2\).

The top \(z=D(0,1,l)\) has one \((1,1)\)-block. The closure from §2 adds that block, with sole top-producing exception \(u\). When \(v,w\) occur, the closure sends \(w\) to \(v\). Deleting both therefore preserves the closure. Its image still contains its minimum. These links are contractible, so
\[
R\setminus\{d\}\simeq *.
\tag{10}
\]

For \(l\ge3\), the lower link of \(d=J(0,l)\) in \(R\) is
\[
L(d)\setminus\{e,w\}.
\tag{11}
\]
After also deleting \(u\), adding \((0,2)\) gives a closure with a minimum: its top-producing exception is \(u\), and its only preimage of the removed vertex \(e\) is the removed vertex \(w\).

Adding \(u\) back has lower link \(L(u)\setminus\{w\}\). Singleton cancellation identifies this with
\[
\bar S_{l,1}\setminus
\bigl\{\{(l-1,1),(1,0)\}\bigr\}.
\]
This is contractible by adding a red pair: the displayed deleted coatom is exactly the flag exception in the one-blue model. Thus (11) is contractible.

For \(l=2\), the link is \(L(d)\setminus\{e\}\). It is the five-vertex path
\[
\text{mixed-pair atom}
\;-\;u\;-\;
\text{red-pair atom}
\;-\;\{(2,0),(0,2),(0,1)\}
\;-\;\text{blue-pair atom}.
\]
It is contractible as well.

Combining this with (10) proves
\[
Q_{1,l}\setminus\{J(1,l-1)\}\simeq *
\qquad(l\ge2).
\tag{12}
\]
Adding the deleted coatom and canceling its extra red singleton gives
\[
Q_{1,l}\simeq\Sigma Q_{1,l-1}.
\tag{13}
\]
The bases are \(Q_{1,0}\simeq S^0\) and, by (4), \(Q_{1,1}\simeq S^1\). Therefore
\[
\boxed{Q_{1,l}\simeq S^l\qquad(l\ge0).}
\tag{14}
\]

### 3.4. The case \(k=2\)

Again, deleting \(d\) from (9) and then deleting \(u\) under \(z\) leaves \(B\cup\{z\}\).

Singleton cancellation identifies \(L(z)\) with \(L(2,l)\). The vertices removed from this link are exactly its red-flag exceptional set:
\[
\begin{cases}
\{(1,l),(2,l-1),(1,l-1)\},&l\ge4,\\
\{(1,3),(2,2)\},&l=3,\\
\{(1,2)\},&l=2.
\end{cases}
\]
Thus the link is contractible, and \(R\setminus\{d\}\) is contractible.

The lower link of \(d\) is:

- \(Q_{1,l}\setminus\{J(1,l-1)\}\) for \(l=2,3\);
- that same punctured interval with \(D(0,1,l-1)\) additionally removed for \(l\ge4\).

The first is contractible by (12). In the second, the additional vertex is an upper beat point under \(D(0,1,l)\), so its removal preserves contractibility.

It follows that
\[
Q_{2,l}\setminus\{J(2,l-1)\}\simeq *,
\qquad
Q_{2,l}\simeq\Sigma Q_{2,l-1}
\qquad(l\ge2).
\tag{15}
\]
Theorem A gives \(Q_{2,0}\simeq S^1\), and (4) gives \(Q_{2,1}\simeq S^2\). Hence
\[
\boxed{Q_{2,l}\simeq S^{l+1}\qquad(l\ge0).}
\tag{16}
\]

## 4. PROVED: the remaining case with \(a=5\)

For \(P=Q_{3,2}\), the same flag test gives
\[
W=\{c,d,e,z_1,z_2,u,v\},
\]
where
\[
\begin{aligned}
c&=J(3,1),&d&=J(2,2),&e&=J(2,1),\\
z_1&=D(0,2,3),&z_2&=D(1,2,2),\\
u&=D(0,2,2),&v&=D(0,1,3).
\end{aligned}
\]
Its nontrivial adjacent-level relations are
\[
e<c,d,\qquad u<d,z_1,z_2,\qquad v<c,z_1.
\tag{17}
\]

Delete \(c\), then delete \(e\) under \(d\) and \(v\) under \(z_1\). With \(B=P\setminus W\), the remaining poset is
\[
R=B\cup\{u,d,z_1,z_2\}.
\]

The complex \(B\cup\{u,z_2\}\) is contractible: delete \(u\) under \(z_2\), then use the single-\((1,1)\) closure on \(L(z_2)\setminus\{u\}\).

Adding \(z_1\) has link
\[
L(z_1)\setminus\{v\}
\cong L(2,3)\setminus\{(1,3)\}.
\]
In \(L(2,3)\), the flag exceptions are \((1,3)\) and \((2,2)\). Thus the last complex is
\[
\simeq \Sigma L(2,2)\simeq S^3.
\]
Consequently,
\[
R\setminus\{d\}\simeq S^4.
\]
The link of \(d\) in \(R\) is
\[
Q_{2,2}\setminus\{J(2,1)\},
\]
which is contractible by (15). Therefore \(P\setminus\{c\}\simeq S^4\).

Finally,
\[
L(c)\cong Q_{3,1}
\simeq \Sigma\bar V_{3,2}
\simeq S^3\vee S^3.
\]
Its attaching map into \(P\setminus\{c\}\simeq S^4\) is null-homotopic, since \(\pi_3(S^4)=0\). Hence
\[
\boxed{Q_{3,2}\simeq S^4\vee S^4\vee S^4.}
\tag{18}
\]

Together with §§2–3 and the supplied endpoints, this proves Lemma 2 for every \(a\le5\).

## 5. PROVED: eliminating all target triples containing \(0\) or \(1\)

All homology groups in this section have coefficients in \(\mathbb Z\). The argument uses the full \(V\)-intervals.

### 5.1. The canonical \(b=2\) residue isomorphism

For \(k\ge1\), removing the all-blue-containing coatoms from \(\bar V_{k,2}\) leaves the contractible pure-red-block subposet. The cone-attachment exact sequence therefore gives the canonical isomorphism
\[
\rho:
\widetilde H_{k-1}(\bar V_{k,2})
\xrightarrow{\;\cong\;}
\bigoplus_{\substack{p\le q\\p+q=k}}
\widetilde H_{k-2}(L(p,q)).
\tag{19}
\]
Its components are the coatom connecting maps.

### 5.2. Triples containing \(0\)

Let \(T_0\) be the target direct sum indexed by triples containing \(0\).

Singleton cancellation identifies \(L(y_0)\) with \(\bar V_{a,2}\), and identifies its relevant coatoms with those in (19). Thus
\[
\partial_{y_0}:
\widetilde H_{a-1}(L(y_0))
\xrightarrow{\;\cong\;}T_0.
\tag{20}
\]
Moreover, this source summand has no components outside \(T_0\).

### 5.3. Triples containing \(1\)

Let \(T_1\) be the direct sum indexed by triples containing \(1\). Repeated-\(1\) triples have zero groups by (2).

Set \(k=a-1\), and consider
\[
y_1=\{(k,2),(1,1)\},\qquad
c=\{(k,2),(0,1),(1,0)\}.
\]
By §2, the coatom connecting map is an isomorphism
\[
\alpha:
\widetilde H_{a-1}(L(y_1))
\xrightarrow{\;\cong\;}
\widetilde H_{a-2}(L(c))
\cong \widetilde H_{k-1}(\bar V_{k,2}).
\tag{21}
\]

For a nonzero target indexed by
\[
z=\{(1,1),(p,1),(q,1)\},
\qquad p+q=k,\quad p,q\ne1,
\]
put
\[
w=\{(1,0),(0,1),(p,1),(q,1)\}.
\]
Splitting the unique \((1,1)\)-block gives another connecting isomorphism
\[
\beta_z:
\widetilde H_{a-2}(L(z))
\xrightarrow{\;\cong\;}
\widetilde H_{a-3}(L(w))
\cong\widetilde H_{k-2}(L(p,q)).
\tag{22}
\]

The needed compatibility is
\[
\boxed{
\beta_z\,\partial_{y_1,z}
=\pm\rho_{p,q}\,\alpha.
}
\tag{23}
\]

Here is a chain-level verification. The rank-two interval \((w,y_1)\) contains exactly \(c\) and \(z\). Indeed, merging the red singleton with the blue singleton gives \(z\), while merging the \(p\)- and \(q\)-blue blocks gives \(c\). Every other merge fails to refine \(y_1\), unless it produces one of these same partitions. The conditions \(p,q\ne1\) exclude the other possibilities.

In a top-dimensional cycle of \(L(y_1)\), take the boundary coefficient of a saturated chain ending at \(w\). Its only extensions by one vertex are through \(c\) and \(z\). Their coefficients sum to zero. Taking residues at \(c,z\), and then at \(w\), gives (23), up to orientation sign.

Since (19) is an integral isomorphism, its projection onto the summands with \(p,q\ne1\) is onto. Equations (21)–(23) prove
\[
\boxed{\partial_{y_1}:\widetilde H_{a-1}(L(y_1))\twoheadrightarrow T_1.}
\tag{24}
\]
This source has no components outside \(T_1\).

The argument applies directly for \(a\ge3\); at \(a=2\), \(T_1=0\).

This also supplies integral lifts of bases: choose bases in the summands on the right of (22), lift their coordinate vectors through (19), and then through (21). Equation (23) identifies their images, with only unit signs.

### 5.4. The reduced map

Let \(T_{\le1}\) be the target direct sum indexed by triples having an entry \(0\) or \(1\). Equations (20) and (24) show
\[
\operatorname{im}(\partial_{y_0})+
\operatorname{im}(\partial_{y_1})
=T_{\le1}.
\tag{25}
\]
Therefore
\[
\operatorname{coker}\partial
\cong
\operatorname{coker}\left(
\bigoplus_l\widetilde H_{a-1}(L(y_l))
\longrightarrow T/T_{\le1}
\right).
\]

A triple with all entries at least \(2\) can lie below \(y_l\) only when
\[
2\le l\le a-4.
\]
This proves precisely the cokernel reduction (1).

This reduction does **not** assume Lemma 2 for the unresolved source intervals. Their top homology groups and connecting maps are defined regardless of lower-degree homology.

For \(a\le5\), the reduced target is zero. Thus Lemma 3 holds in that range.

## 6. PROVED consequences and the remaining gap

Using the supplied exact sequence and simple-connectivity statement, the preceding arguments give
\[
\bar V_{a,3}\simeq
\begin{cases}
\bigvee_2 S^2,&a=2,\\
\bigvee_3 S^3,&a=3,\\
\bigvee_5 S^4,&a=4,\\
\bigvee_8 S^5,&a=5.
\end{cases}
\]
The multiplicities follow from Theorem A and the interval calculations above. These are deductions from the proofs, not new numerical computations.

For \(a=1\), the two \(y\)-intervals are two-point complexes, and color symmetry reduces the full poset to the one-blue case. For \(a=0\), Lemma 2 concerns an empty interval, with \(\widetilde H_{-1}=\mathbb Z\); the stated five-term sequence should not be used unchanged at that degenerate endpoint.

The outstanding assertions are:

| Requested assertion | Status of this answer |
|---|---|
| Lemma 2, request line 39 | **PROVED** for the families and isolated case listed above; **unresolved in general**. |
| Lemma 3, request line 40 | **PROVED** on all target summands containing \(0\) or \(1\); equivalent to integral surjectivity of (1) on the remaining summands. |
| All-\(a\) wedge conclusion, request line 41 | **Not proved here.** |

In particular, the arguments do not establish that the remaining map (1) has saturated image. No rational-rank argument is being substituted for integral surjectivity.

## 7. Verification, limitations, and provenance

**Numerical status:** no new numerical result was obtained.

I wrote an independent exploratory block-packing script, `explore.py`, but it was not run:

- its run stopped at startup;
- no output was produced.

I stopped that computational line and did not rerun it. The script is unvalidated and is not evidence for any statement above. The exceptional-set calculations in §§3–4 are proved from the displayed packing tests.

**Independence limitation:** the initial whole-file read exposed the Appendix before my first serious attempt. This violated the requested reading order. Accordingly, this answer must not be described as a blind solution.

**Literature limitation:** a limited background search, logged at **2026-12-12 13:44:39 JST**, located [Hersh–Kleinberg’s paper on the multiset-partition Möbius function](https://plhersh.math.ncsu.edu/muquestions.pdf) and [Babson–Hersh’s paper on lexicographic discrete Morse functions](https://arxiv.org/abs/math/0311265). No result from either paper is needed for the proofs above. This was not a comprehensive priority search, and I make no novelty claim.

No Git or Lean commands were run, no public-repository files were accessed, and no outward writes were made.

---

*Editorial note (added on publication; not part of the report; lines 536, 538, 539 and 541 were neutralized: a working folder and process and resource settings).* Source version sha256 7f1f960f81e9940b5468ee60829f9b2ac4d69b3fd0bdcef779ad490eefd6e2e0 (546 lines). This is the round-1 report on Lemmas 2 and 3 by OpenAI Codex. It is **not refereed**; its "PROVED" labels are the author's. It is included because ANS-162 §§2.5–2.6 use its results for Q_{1,l}, Q_{2,l} and Q_{3,2} (§§3–4 here), so the referee report ANS-167 on ANS-162 is relative to these unrefereed inputs. Its Q_{k,1} result and the reduction to ∂_{≥2} (§5) reappear in ANS-162 §2.1 and ANS-166 §2.1. "Request line" refers to the private task statement. The author states that the report is not blind. See `proofs/results_2026-12-12g.md` §1. No human has checked this report.
