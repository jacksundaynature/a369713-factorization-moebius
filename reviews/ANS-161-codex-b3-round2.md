PROVED: all stated triple-interval wedge recursions, a recursive integral homology basis, and \(Q_{6,2}\simeq\bigvee_{9}S^7\); OPEN: general Lemma 2 and surjectivity of \(\partial_{\ge2}\).

## Executive summary

- **PROVED BY HAND:** every proposed boundary recursion for \(L(p,q,r)\) is correct. The specified coatom sets have contractible complements in the support poset.
- **PROVED:** together with the supplied two-blue theorem and generic suspension step, these recursions give a wedge-of-spheres description of every \(L(p,q,r)\). This argument does not use the computer-assisted proof of Lemma 1.
- **PROVED:** an explicit combinatorial indexing set consists of labelled paths through the recursion, ending in a monomer–dimer tiling. Coatom residue maps give an integral basis indexed by this set; a recursive chain-level construction is given below.
- **PROVED BY FINITE CERTIFICATES:** for \(3\le k\le6\),
  \[
  Q_{k,2}\setminus\{J(k-1,2),D(0,2,k)\}\simeq *,
  \qquad
  Q_{k,2}\simeq\Sigma Q_{k-1,2}\vee\Sigma L(0,2,k).
  \]
  In particular, \(Q_{6,2}\simeq\bigvee_9S^7\). The certificates were independently replayed using the full multiset-partition merge order.
- **NUMERICAL, EXACT:** the triple recurrence agrees with 109 independently computed Möbius values for \(2\le a\le13\), and with all 124 available successful triple-homology records. Those records include partial data at \(a=14\).
- **NUMERICAL, EXACT:** the displayed \(Q_{k,2}\) deletion pattern fails at \(k=7\): its complement has reduced Euler characteristic \(2\).
- **OPEN:** the general \(Q_{k,l}\) decomposition and integral surjectivity of \(\partial_{\ge2}\). No boundary matrix for \(\partial_{\ge2}\), or computation of \(\widetilde H_{a-1}(\bar V_{a,3})\) at \(a=11,12\), is claimed.

## 1. Notation and established inputs

All punctured-poset arguments below take place in the support poset \(S\). The supplied lower-interval equivalence transfers the resulting homotopy types and homology bases to \(V\).

Write a flagless triple as
\[
u=(u_1,u_2,u_3),\qquad u_1\le u_2\le u_3,
\]
and write \(u^+\) for the same three blue-containing blocks together with one red pair \((2,0)\). Red singletons complete the ambient total.

A triple is **admissible** when its entries are nonnegative and at most one entry is \(1\). Whenever a displayed list contains an inadmissible triple, that entry is omitted. Triples are sorted, and repetitions in sets are removed.

For a flagless top \(t=(p,q,r)\), put
\[
L(t)=(\hat0,t)_S,\qquad a=p+q+r.
\]
Its order complex has dimension at most \(a-2\).

The established inputs used are:

1. the support-to-\(V\) lower-interval equivalence;
2. the two-blue theorem and its coatom constructions, from ANS-150 §A;
3. the generic suspension result from ANS-154 §3:
   \[
   L(p,q,r)\setminus\{(p,q,r-1)\}\simeq *,
   \qquad r\ge q+2;
   \tag{1}
   \]
4. the repeated-size-two-block contraction from ANS-158 §2.

No computer-assisted top-concentration result is needed for the proofs in §§2–5.

## 2. Elementary tools

### 2.1. Order and the flag-exception set

For flagless triples, comparison is coordinatewise comparison after sorting.

A flagged triple \(u^+\) lies below a flagless triple \(v\) precisely when some matching of their three blue blocks satisfies
\[
u_i\le v_{\sigma(i)}\quad\text{for every }i,
\qquad
v_{\sigma(i)}-u_i\ge2\quad\text{for at least one }i.
\tag{2}
\]
The second condition permits the red pair to enter a blue-containing block.

Let
\[
W(t)=\{u\in L(t):u\text{ is flagless and }u^+\notin L(t)\}.
\]
Then \(W(t)\) is an upper set. Adding a flag is a closure operator on \(L(t)\setminus W(t)\), with image having minimum the red-pair atom. Thus
\[
L(t)\setminus W(t)\simeq *
\tag{3}
\]
whenever the top permits a red pair.

There is a useful finite description of \(W(t)\). If \(u\in W(t)\), the sorted identity matching cannot have a gain of \(2\). Hence
\[
u_i\in\{t_i-1,t_i\}.
\tag{4}
\]
Testing these at most eight candidates against (2) determines \(W(t)\). This observation justifies the explicit lists below by hand.

### 2.2. Removing flagged coatoms

Suppose \(M\) consists of coatoms of \(L(t)\), some flagged and some flagless. In
\[
P=L(t)\setminus M
\]
the exceptional set for adding a flag is
\[
W_M=
\left(W(t)\cup\{u:u^+\in M\}\right)\setminus M.
\tag{5}
\]

Indeed, the only new failures of the closure are the flagless counterparts of removed flagged vertices.

This remains an upper set: if \(u^+\) is a removed coatom, no other flagged element of \(P\) can lie above \(u\). Consequently,
\[
K=P\setminus W_M\simeq *
\tag{6}
\]
by the same flag closure.

### 2.3. Beat points and cone attachments

We repeatedly use the following elementary facts.

- If the strict upper set of a vertex has a minimum, deleting the vertex preserves homotopy type.
- Adding a maximal vertex \(c\) attaches a cone on its strict lower interval.
- If both the existing complex and that lower interval are contractible, the resulting complex is contractible.

More generally, if \(M\) is an antichain of maximal vertices and \(P\setminus M\) is nonempty and contractible, then
\[
\Delta P\simeq
\bigvee_{m\in M}\Sigma\Delta(P_{<m}).
\tag{7}
\]
To see this, collapse \(\Delta(P\setminus M)\) to a point. Each remaining cone becomes a suspension, and distinct cones meet only in the collapsed subcomplex.

### 2.4. The lower interval of a flagged coatom

For an admissible \(u\), consider the interval below \(u^+\). Delete the flagless vertex \(u\). Adding a flag is then a closure operator on the remaining interval, with minimum the red-pair atom.

Therefore
\[
L(u^+)\setminus\{u\}\simeq *,
\qquad
L(u^+)\simeq\Sigma L(u).
\tag{8}
\]

Thus a removed flagless coatom \(u\) contributes \(\Sigma L(u)\) in (7), while a removed flagged coatom \(u^+\) contributes \(\Sigma^2L(u)\).

## 3. Two auxiliary contractible families

These two families supply the induction needed for the boundary recursions.

For \(p\ge0\) and \(q\ge p+2\), define
\[
\begin{aligned}
T(p,q)
&=
L(p,q,q)\setminus
\{(p,q-1,q),(p,q-1,q-1)\},\\
R(p,q)
&=
L(p,q,q+1)\setminus
\{(p,q-1,q+1),(p,q,q)\}.
\end{aligned}
\tag{9}
\]

**Proposition.**
\[
T(p,q)\simeq *,
\qquad
R(p,q)\simeq *.
\tag{10}
\]

### 3.1. Proof for \(T(p,q)\)

For \(t=(p,q,q)\), \(q\ge p+2\), the flag-exception set is
\[
W(t)=\{A,B,C,D,E\},
\tag{11}
\]
where
\[
\begin{aligned}
A&=(p-1,q,q),&
B&=(p,q-1,q),&
C&=(p,q-1,q-1),\\
D&=(p-1,q-1,q),&
E&=(p-1,q-1,q-1).
\end{aligned}
\]
This follows from (4) and (2), omitting inadmissible entries.

When \(p=0\), only \(B,C\) remain in this list. Their removal leaves the flag-closure complement, proving the base case.

When \(p\ge1\), remove \(B,C\), as in the definition of \(T\). Among the remaining exceptions,
\[
E<D<A.
\]
Delete \(E\) under \(D\), then \(D\) under \(A\). The remaining poset consists of the contractible flag-closure complement together with \(A\).

The lower link of \(A\) is
\[
L(p-1,q,q)\setminus\{D,E\}=T(p-1,q),
\]
which is contractible by induction on \(p\). Adding \(A\) therefore preserves contractibility. This proves the assertion for \(T\).

### 3.2. Proof for \(R(p,q)\)

For \(t=(p,q,q+1)\), \(q\ge p+2\), the flag-exception set is
\[
W(t)=\{A,B,C,D,E\},
\tag{12}
\]
where
\[
\begin{aligned}
A&=(p-1,q,q+1),&
B&=(p,q-1,q+1),&
C&=(p,q,q),\\
D&=(p-1,q-1,q+1),&
E&=(p-1,q,q).
\end{aligned}
\]

For \(p=0\), removing \(B,C\) removes the entire exception set.

For \(p\ge1\), after removing \(B,C\), both \(D\) and \(E\) have strict upper set with minimum \(A\). Delete them. The lower link of the remaining vertex \(A\) is
\[
L(p-1,q,q+1)\setminus\{D,E\}=R(p-1,q).
\]
Induction and the cone-attachment argument complete the proof. \(\square\)

## 4. All boundary wedge decompositions

Assume throughout this section that \(p\ge2\).

**Theorem.** Each set \(M\) in the following table consists of coatoms, and
\[
L(p,q,r)\setminus M\simeq *.
\tag{13}
\]
Consequently, all the displayed decompositions hold.

| Parameters | Coatom set \(M\) | Homotopy decomposition |
|---|---|---|
| \(r=q,\ q\ge p+3\) | \(\{(p,q-2,q)^+\}\) | \(\Sigma^2L(p,q-2,q)\) |
| \(r=q,\ q=p+2\) | \(\{(p-1,q,q),(p,q-2,q)^+\}\) | \(\Sigma L(p-1,q,q)\vee\Sigma^2L(p,q-2,q)\) |
| \(r=q,\ q=p+1\) | \(\{(p-2,q,q)^+,(p,q-2,q)^+\}\) | \(\Sigma^2L(p-2,q,q)\vee\Sigma^2L(p,q-2,q)\) |
| \(r=q=p\) | \(\{(p-2,p,p)^+\}\) | \(\Sigma^2L(p-2,p,p)\) |
| \(r=q+1,\ q\ge p+2\) | \(\{(p,q-1,r),(p,q,r-1)\}\) | \(\Sigma L(p,q-1,r)\vee\Sigma L(p,q,r-1)\) |
| \(r=q+1,\ q=p+1\) | \(\{(p,q-1,r),(p,q-2,r)^+,(p,q,r-1)\}\) | \(\Sigma L(p,q-1,r)\vee\Sigma^2L(p,q-2,r)\vee\Sigma L(p,q,r-1)\) |
| \(r=q+1,\ q=p\) | \(\{(p-2,q,r)^+,(p,q,r-2)^+\}\) | \(\Sigma^2L(p-2,q,r)\vee\Sigma^2L(p,q,r-2)\) |

The decompositions follow from (7) and (8), once contractibility is proved.

### 4.1. The three cases obtained by deleting every flagged coatom

These are
\[
(p,p,p),\qquad (p,p+1,p+1),\qquad (p,p,p+1).
\]

First observe that the coatoms below a triple \(t\) with all entries at least \(2\) are precisely
\[
\operatorname{sort}(t-e_i),
\qquad
\operatorname{sort}(t-2e_i)^+,
\tag{14}
\]
with repetitions removed.

Moreover, after removing all flagged coatoms, every remaining element lies below a flagless coatom. For a flagged element \(u^+<t\), choose a matching into \(t\). If its total red deficit is \(2\), it is a flagged coatom. Otherwise the deficit is at least \(3\); one can decrease a target coordinate by \(1\) while retaining a gain of at least \(2\) somewhere. This puts \(u^+\) below a flagless coatom. The flagless case is immediate.

For \(t=(p,p,p)\), only one flagless coatom remains:
\[
c=(p-1,p,p).
\]
The complement therefore has maximum \(c\).

For \(t=(p,p+1,p+1)\), the remaining flagless coatoms are
\[
c=(p-1,p+1,p+1),\qquad d=(p,p,p+1).
\]
Their closed lower ideals intersect in a poset with maximum
\[
v=(p-1,p,p+1).
\tag{15}
\]

For \(t=(p,p,p+1)\), they are
\[
c=(p-1,p,p+1),\qquad d=(p,p,p),
\]
and the intersection has maximum
\[
v=(p-1,p,p).
\tag{16}
\]

Here is a direct check of the assertion about each intersection. A flagless common lower bound is coordinatewise at most \(v\). A flagged common lower bound could fail to lie below \(v\) only if its underlying triple belongs to \(W(v)\cup\{v\}\). The possible exceptions are:

| \(v\) | Underlying triples whose flags fail to lie below \(c\) | Underlying triples whose flags fail to lie below \(d\) |
|---|---|---|
| \((p-1,p,p+1)\) | \((p-2,p,p)\), \((p-2,p,p+1)\), \(v\) | \((p-1,p-1,p+1)\), \((p-1,p,p)\) |
| \((p-1,p,p)\) | \((p-2,p,p)\), \(v\) | \((p-1,p-1,p-1)\), \((p-1,p-1,p)\) |

These lists follow directly from (2)–(4); inadmissible entries are omitted. None can be a flagged common lower bound.

Thus, in each two-coatom case, the complement is the union of two cones whose intersection is a cone. It is contractible. This proves rows 3, 4 and 7 of the theorem.

### 4.2. The cases \(r=q+1\)

If \(q\ge p+2\), the complement in row 5 is exactly \(R(p,q)\), already proved contractible.

Now let \(q=p+1\), \(r=q+1\). Put
\[
\begin{aligned}
A&=(p-1,q,r),&
E&=(p-1,q,q),\\
B&=(p,q-1,r),&
C&=(p,q,q),\\
u&=(p,q-2,r)=(p-1,p,r)
\end{aligned}
\]
where the last equality means equality after sorting.

The ordinary flag-exception set is
\[
W(t)=\{A,E,B,C\}.
\]
The prescribed deletion removes \(B,C,u^+\). By (5), the modified exception set is
\[
\{A,E,u\}.
\]
Both \(E\) and \(u\) are upper beat points under \(A\). After their deletion, only \(A\) remains above the contractible modified flag complement.

Its lower link is
\[
L(p-1,q,r)\setminus\{u,E\}
=
R(p-1,q),
\]
since \(q=(p-1)+2\). It is contractible by §3. This proves row 6.

### 4.3. The case \(r=q,\ q=p+2\)

Use the notation \(A,B,C,D,E\) from (11), and put
\[
u=(p,q-2,q).
\]
The prescribed deletion is
\[
M=\{A,u^+\}.
\]
The modified exception set is
\[
\{B,C,D,E,u\}.
\]

Perform these upper-beat deletions:
\[
D\text{ under }B,\qquad
E\text{ under }C,\qquad
u\text{ under }B,\qquad
C\text{ under }B.
\tag{17}
\]
Only \(B=(p,q-1,q)\) remains above the modified flag complement.

Its lower link is
\[
L(B)\setminus\{D,E,u,C\}.
\]
Because \(q=p+2\), the triple \(B\) is \((p,p+1,p+2)\), and its entire flag-exception set is exactly
\[
W(B)=\{D,E,u,C\}.
\]
The link is therefore contractible by the flag closure. This proves row 2.

### 4.4. The case \(r=q,\ q\ge p+3\)

Again use (11), and put
\[
u=(p,q-2,q),\qquad M=\{u^+\}.
\]
The modified exception set is
\[
\{A,B,C,D,E,u\}.
\]

Delete
\[
u\text{ under }B,\qquad
C\text{ under }B,\qquad
E\text{ under }D.
\tag{18}
\]
The resulting poset is
\[
P_2=K\cup\{A,B,D\},\qquad D<A,B,
\]
where \(K\) is the contractible modified flag complement.

First remove \(B\). Then \(D\) is an upper beat point under \(A\), and the lower link of \(A\) after deleting \(D\) is
\[
L(p-1,q,q)\setminus\{D,E\}=T(p-1,q).
\]
Thus \(P_2\setminus\{B\}\) is contractible.

The lower link of \(B\) in \(P_2\) is
\[
L(p,q-1,q)\setminus\{u,C,E\}
=
R(p,q-1)\setminus\{E\}.
\tag{19}
\]
The hypothesis \(q\ge p+3\) ensures \(q-1\ge p+2\), so \(R(p,q-1)\) is contractible. In that poset \(E\) is an upper beat point under
\[
D=(p-1,q-1,q).
\]
Consequently, (19) is contractible too.

Adding \(B\) preserves contractibility, proving row 1 and completing the theorem. \(\square\)

## 5. Wedges of spheres and an explicit integral basis

### 5.1. Completing the recursion

The remaining cases are as follows.

- If a triple contains two entries equal to \(1\), its lower interval is contractible by the repeated-size-two-block contraction.
- If \(p=0\), singleton cancellation gives
  \[
  L(0,q,r)\cong L(q,r).
  \tag{20}
  \]
- If \(p=1\) and \(q,r\ge2\), then
  \[
  L(1,q,r)\setminus\{(0,q,r)\}\simeq *,
  \qquad
  L(1,q,r)\simeq\Sigma L(q,r).
  \tag{21}
  \]
  Indeed, on the punctured interval add a \((1,1)\)-block whenever it is absent. Every refinement of the top without such a block has the required red and blue singletons. The only top-producing exception is \((0,q,r)\), which was removed. The closure image has minimum the mixed-pair atom.
- If \(r\ge q+2\), use (1):
  \[
  L(p,q,r)\simeq\Sigma L(p,q,r-1).
  \tag{22}
  \]

Every recursive child has smaller total red count. The two-blue base is a wedge of spheres in its prescribed top degree. Every suspension in §§4–5 has exactly the degree shift needed to produce dimension \(a-2\).

Therefore, for every \(a\ge1\),
\[
\boxed{
L(p,q,r)\simeq
\bigvee_{\beta(p,q,r)}S^{a-2}.
}
\tag{23}
\]
A zero-fold wedge denotes a point, and the empty interval is treated as \(S^{-1}\).

This proves the homotopy statement by hand from the established inputs.

### 5.2. A combinatorial indexing set

Let
\[
\mathcal T_n
=
\{(w_1,\ldots,w_m):w_i\in\{1,2\},\ \sum_iw_i=n\}
\]
be the set of monomer–dimer tilings of a row of length \(n\). Thus
\[
|\mathcal T_n|=F_n,\qquad F_0=F_1=1.
\]

Define \(\mathcal B(p,q,r)\) by the following finite grammar.

1. A triple with two entries equal to \(1\) has no labels.
2. At \(p=0\), terminate with:
   \[
   \begin{cases}
   \mathcal T_q,&q<r,\\
   \mathcal T_{q-2},&q=r\ge2.
   \end{cases}
   \tag{24}
   \]
3. At \(p=1\), take the unique edge to \((0,q,r)\).
4. At \(r\ge q+2\), take the unique edge to \((p,q,r-1)\).
5. Otherwise, choose one coatom \(m\) from the appropriate row of the table in §4. Record that coatom as the edge label and move to its underlying triple \(u\), whether \(m=u\) or \(m=u^+\).

Thus an element of \(\mathcal B(t)\) is a **coatom-labelled reduction path ending in a monomer–dimer tiling**. Different choices of coatom remain distinct, even if later paths meet.

The grammar uses only integer triples and words in \(\{1,2\}\). It requires no homology computation, and
\[
\boxed{\beta(p,q,r)=|\mathcal B(p,q,r)|.}
\tag{25}
\]

For example,
\[
L(2,3,4)
\simeq
\Sigma L(2,2,4)
\vee
\Sigma^2L(1,2,4)
\vee
\Sigma L(2,3,3),
\]
so its indexing set has \(3+2+3=8\) elements.

In particular, the target ranks relevant to the first cases of \(\partial_{\ge2}\) are:

| \(a\) | Triples with all entries at least \(2\), with their ranks |
|---|---|
| \(6\) | \((2,2,2):1\) |
| \(7\) | \((2,2,3):3\) |
| \(8\) | \((2,2,4):3,\ (2,3,3):3\) |
| \(9\) | \((2,2,5):3,\ (2,3,4):8,\ (3,3,3):1\) |

These values are consequences of the proved recursion.

### 5.3. Residues specify the basis integrally

The indexing set above specifies actual integral homology classes, not merely their number.

Let \(d=a-2\), and let \(M\) be a coatom set with contractible complement \(K=L(t)\setminus M\). Excision and the relative homology sequence give an integral isomorphism
\[
\rho_M:
\widetilde H_d(L(t);\mathbb Z)
\xrightarrow{\;\cong\;}
\bigoplus_{m\in M}
\widetilde H_{d-1}(L(m);\mathbb Z).
\tag{26}
\]
Its components are the coatom residue maps.

For a flagless \(m=u\), singleton cancellation identifies the corresponding term with the homology of \(L(u)\). For \(m=u^+\), apply once more the residue isomorphism from (8):
\[
\widetilde H_{d-1}(L(u^+);\mathbb Z)
\cong
\widetilde H_{d-2}(L(u);\mathbb Z).
\tag{27}
\]

Apply these isomorphisms recursively. At the two-blue terminal interval, use the coatom basis described below. Define \(b_\gamma\), for \(\gamma\in\mathcal B(t)\), to be the inverse image of its terminal basis vector under the resulting composite residue isomorphism.

It follows immediately that
\[
\boxed{
\{b_\gamma:\gamma\in\mathcal B(t)\}
\text{ is a }\mathbb Z\text{-basis of }
\widetilde H_{a-2}(L(t);\mathbb Z).
}
\tag{28}
\]
The composite residue matrix on this basis is the identity.

The two-blue terminal basis can also be chosen by residues:

- for \(j\ge i+2\), remove the coatom \((i,j-1)\);
- for \(j=i+1\), remove the admissible coatoms \((i,i)\) and \((i-1,i+1)\);
- for \(j=i\ge2\), remove the flagged coatom \((i-2,i)^+\).

In the last case the complement has maximum \((i-1,i)\), by the same deficit argument as §4.1. The two branches in the adjacent case correspond respectively to a leading dimer and a leading monomer. Start with the generator \(1\) of
\[
\widetilde H_{-1}(L(0,1);\mathbb Z)=\mathbb Z.
\]
This realizes the tiling labels in (24).

### 5.4. Explicit chain representatives

Here is a constructive version of the inverse residue operation.

Orient every simplex by increasing poset order. Suppose \(z\) is a top-dimensional cycle in the link of a selected coatom \(m\), and choose the signed cone \(C_mz\) so that
\[
\partial(C_mz)=z.
\]
Because the complement \(K\) is contractible, there is an integral chain \(w\in C_d(K;\mathbb Z)\) with
\[
\partial w=z.
\]
Then
\[
b=C_mz-w
\tag{29}
\]
is the required lifted cycle.

Moreover, this \(w\) is unique. The complex \(K\) has dimension at most \(d\) and \(\widetilde H_d(K)=0\), so its top boundary map is injective.

Thus the basis has a deterministic chain-level construction: recursively form the cone and solve the unique integral filling equation in the explicitly specified complement. No choice of a splitting over \(\mathbb Q\), and no torsion assumption, is involved.

Naturality of the support inclusion transfers these classes to an integral basis in \(V\).

## 6. The first unresolved \(Q\)-case: a finite decomposition certificate

Write
\[
J(k,l)=\{(k,2),(l,1)\},\qquad
D(p,q,r)=\{(p,1),(q,1),(r,1)\},
\]
with ambient red singletons understood.

For \(3\le k\le6\), set
\[
M_k=\{J(k-1,2),D(0,2,k)\}\subset Q_{k,2}.
\tag{30}
\]

### 6.1. Certified contraction

The complement \(Q_{k,2}\setminus M_k\) was reduced to one vertex using:

1. upper or lower beat-point deletions;
2. deletion of a vertex whose strict upper link is dismantlable by beat points.

Both operations preserve homotopy type.

The full certificates are stored in `q_certificates.json`. An independent checker, `replay_q.py`, constructs the full lower interval by repeatedly splitting blocks, computes merge reachability, restricts to \(S\), and checks every recorded deletion.

| Interval | Support vertices before removing \(M_k\) | Certified deletions afterward | Deletions requiring a dismantlable upper link |
|---|---:|---:|---:|
| \(Q_{3,2}\) | 32 | 29 | 0 |
| \(Q_{4,2}\) | 46 | 43 | 0 |
| \(Q_{5,2}\) | 61 | 58 | 2 |
| \(Q_{6,2}\) | 81 | 78 | 4 |

For \(Q_{6,2}\), the four non-beat deletions, with beat reduction between them, are:

| Vertex | Current poset size | Strict upper-link size |
|---|---:|---:|
| \(D(0,0,4)\) | 43 | 16 |
| \(D(0,0,3)\) | 41 | 27 |
| \(D(0,2,4)\) | 25 | 5 |
| \(D(0,2,3)\) | 23 | 9 |

Each indicated upper link dismantles to one point. The final surviving vertex is \(D(2,2,4)\).

This is an exact finite combinatorial certificate of
\[
Q_{k,2}\setminus M_k\simeq *,
\qquad 3\le k\le6.
\tag{31}
\]

### 6.2. Resulting decomposition and basis

Both elements of \(M_k\) are coatoms. Their lower intervals are
\[
L(J(k-1,2))\cong Q_{k-1,2},
\qquad
L(D(0,2,k))\cong L(2,k).
\]
Hence
\[
\boxed{
Q_{k,2}\simeq
\Sigma Q_{k-1,2}\vee\Sigma L(2,k),
\qquad 3\le k\le6.
}
\tag{32}
\]

Using the established \(Q_{2,2}\simeq S^3\) and
\[
L(2,k)\simeq S^k\vee S^k\qquad(k\ge3),
\]
we obtain
\[
\begin{aligned}
Q_{3,2}&\simeq\bigvee_3S^4,\\
Q_{4,2}&\simeq\bigvee_5S^5,\\
Q_{5,2}&\simeq\bigvee_7S^6,\\
Q_{6,2}&\simeq\bigvee_9S^7.
\end{aligned}
\tag{33}
\]

The residue construction of §5 gives bases here too. Starting with the single basis element of \(Q_{2,2}\), each step adds two labels, the two tilings of length \(2\). Thus the basis of \(Q_{6,2}\) has one inherited terminal label and eight labels recording the step at which the \(L(2,k)\) branch was chosen and its tiling.

### 6.3. This deletion pattern does not extend unchanged

For \(k=7\), exact Möbius computation gives the signed ranks
\[
13,\quad 9,\quad 2
\]
for \(Q_{7,2}\), \(Q_{6,2}\), and \(L(2,7)\), respectively. Consequently,
\[
\widetilde\chi\!\left(Q_{7,2}\setminus M_7\right)
=
13-9-2=2.
\tag{34}
\]
Its complement cannot be contractible.

For \(k=8\), the corresponding complement has reduced Euler characteristic \(-2\).

The restricted search also tested all coatom subsets satisfying the necessary Euler-characteristic condition in these two intervals: three subsets for \(k=7\), eight for \(k=8\). The beat/weak-point procedure found no contraction. That failure is **not** a proof that those other complements are noncontractible.

## 7. Verification, artifacts, and remaining obstruction

The hand proof was checked by `verify161.py`, using the independently written block-packing model in `explore161.py`.

The final successful run recorded:

- 128 checks of the flag-exception formulas;
- checks of the modified flag closure for all 84 boundary triples with \(p\ge2\) and \(p+q+r\le26\);
- 21 checks of the one- or two-cone covers in §4.1;
- 109 independent Möbius comparisons, covering every admissible triple with \(2\le a\le13\);
- agreement with all 124 available successful triple-homology records.

These computations support the hand proof; the all-parameter conclusion comes from §§2–5, not extrapolation from these ranges.

The finite \(Q\)-certificates were generated by `q_search.py` and independently replayed successfully. Logs are available in `verification.txt`, `q_search.txt`, and `replay_q.txt`.

The checks were run with:

```sh
python3 verify161.py
python3 replay_q.py
```

Computations ran sequentially. No Lean was used.

The remaining mathematical obstruction is now more specific: the target of \(\partial_{\ge2}\) has a recursive integral basis with explicit residue coordinates, but this does not determine the residues of general \(Q_{k,l}\)-cycles. The finite \(Q_{6,2}\) decomposition supplies one further source basis. A compatible construction for general \(Q_{k,l}\), or another argument controlling the joint image of the source summands, is still required to prove surjectivity.

---

*Editorial note (added on publication; not part of the report; lines 610, 693, 705, 707 and 714 were neutralized: links to a local working folder and resource settings).* Source version sha256 e4b65fe0fa0b2a3922646a02a41134892bbee51f56d6aaa3bf6f1af621664029 (715 lines). This report is by OpenAI Codex. Its §§1–5 (the triple intervals) were refereed by a separate Claude instance in `reviews/ANS-163-claude-referee-ANS-161.md`: ACCEPT, with one MINOR error. **Erratum (ANS-163):** in the §4.1 table, row v = (p−1,p,p+1), the entry (p−1,p,p) belongs in the c column, not in the column "flags fail to lie below d": (p−1,p,p)^+ ≤ d = (p,p,p+1), but (p−1,p,p)^+ is not ≤ c = (p−1,p+1,p+1). The conclusion of §4.1 is unchanged. Optional (ANS-163): in §2.2, removed flagless coatoms are simply absent from W_M. Status of the theorem of §5.1 (Lemma 1 for b = 3, homotopy form, with the integral basis of §§5.2–5.4): paper proof (Codex); refereed internally by a separate Claude instance (ACCEPT, one minor table correction); not peer-reviewed; no human has checked it. "ANS-158 §2" in §1 is not part of this repository; the same argument is ANS-150 §B.1 Step 5 (refereed in ANS-152). §6 (the Q_{k,2} certificates) and every statement on Lemmas 2 and 3 are **not refereed**. The programs, certificates and logs named here are not part of this repository. The recursions of §4 were first found numerically in `reviews/ANS-155-claude-b3-structure.md`. See `proofs/results_2026-12-12f.md`.
