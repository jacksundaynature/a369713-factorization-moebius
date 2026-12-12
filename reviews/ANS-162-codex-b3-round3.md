PROVED: both requested regimes for \(Q_{k,l}\), the exceptional decomposition \(Q_{3,3}\simeq\bigvee_4S^5\), and a common reduction to one integral surjectivity statement; OPEN: that statement, and hence Lemmas 2 and 3, in unrestricted parameters.

## Executive summary

- **PROVED BY HAND:** \(Q_{k,1}\simeq\Sigma\bar V_{k,2}\).
- **PROVED BY HAND:** for \(l\ge k\), \(l\ge1\), and \((k,l)\ne(3,3)\),
  \[
  Q_{k,l}\setminus\{J(k,l-1)\}\simeq *,
  \qquad Q_{k,l}\simeq\Sigma Q_{k,l-1}.
  \]
- **PROVED BY HAND:** \(Q_{3,3}\simeq\Sigma Q_{3,2}\vee\Sigma L(0,3,3)\simeq\bigvee_4S^5\). Its one-coatom complement is \(S^5\), explaining the exception. Lemma 2 is therefore reduced to \(2\le l<k\).
- **NUMERICAL, EXACT OVER \(\mathbb Z\):** the requested matrices of \(\partial_{\ge2}\) are constructed for \(a=6,\ldots,10\), and extended to \(a=11,12\). Their sizes are
  \[
  1\times5,\ 3\times14,\ 6\times26,\ 12\times45,\ 22\times73,\ 40\times116,\ 67\times183.
  \]
  Every matrix has a signed unitriangular square submatrix. Explicit integer right inverses are saved.
- **PROVED BY HAND:** increasing the largest coordinate of a triple induces an integral surjection on its top homology by the coatom residue map.
- **PROVED:** this makes the lowest differential in a three-term flag complex surjective. Subject to the induction hypothesis on proper lower intervals, both local concentration and global concentration reduce to the single condition \(A_x\twoheadrightarrow\ker B_x\).
- **NUMERICAL, EXACT:** the pair boundary maps obtained by removing the two unflagged \(J\)-coatoms are onto in all 20 open-region/exceptional cases with \(6\le k+l\le12\).
- **NUMERICAL, EXACT:**
  \[
  \widetilde H_{10}(\bar V_{11,3};\mathbb Z)=0,\qquad
  \widetilde H_{11}(\bar V_{12,3};\mathbb Z)=0.
  \]
  The respective top groups are \(\mathbb Z^{85}\) and \(\mathbb Z^{125}\).
- **CONJECTURE:** the deterministic matrix construction continues to produce the required surjections, and the reduced global matrices continue to admit the observed unitriangular minors. An all-parameter proof is still missing.

## 1. Notation and established inputs

Write
\[
J(k,l)=\{(k,2),(l,1)\},\qquad
D(p,q,r)=\{(p,1),(q,1),(r,1)\},
\]
with red singletons supplying the ambient total. A superscript \(+\) adds a red pair. Thus
\[
Q_{k,l}=L(J(k,l)),\qquad a=k+l.
\]

The proofs use the support poset \(S\). Its inclusion into \(V\) induces the supplied lower-interval homotopy equivalences and commutes with coatom residue maps.

Triple entries are sorted. Triples containing two entries equal to \(1\) are omitted from \(S\). All homology has coefficients in \(\mathbb Z\).

The following established results from rounds 1–2 are used:

1. the size-two-block contraction;
2. the punctured-interval results for \(Q_{k,l}\) with \(k\le2\);
3. the generic triple puncture
   \[
   L(p,q,r)\setminus\{D(p,q,r-1)\}\simeq *,
   \qquad r\ge q+2;
   \tag{1.1}
   \]
4. the proved triple recursions and their integral coatom-residue bases;
5. \(Q_{3,2}\simeq\bigvee_3S^4\).

## 2. PROVED: the two regimes and the exception

### 2.1. The regime \(l=1\)

Let
\[
t=J(k,1),\qquad c=J(k,0),
\]
where \(c\) includes the red and blue singletons obtained by splitting the distinguished \((1,1)\)-block.

On \(L(t)\setminus\{c\}\), the size-two-block closure adds a \((1,1)\)-block when absent. The necessary singleton constituents exist because the partition refines \(t\). The only partition whose image would be \(t\) is \(c\), which has been removed. The closure image has the mixed-pair atom as minimum.

Consequently,
\[
L(t)\setminus\{c\}\simeq *.
\]
Adding the maximal vertex \(c\), and canceling its fixed singletons, gives
\[
\boxed{Q_{k,1}\simeq\Sigma\bar V_{k,2}.}
\tag{2.1}
\]

### 2.2. Flag exceptions for \(l\ge k\)

Assume \(k\ge3\) and \(l\ge k\). Put
\[
c=J(k,l-1),\qquad d=J(k-1,l),\qquad e=J(k-1,l-1).
\]

Define
\[
\begin{aligned}
Z_i&=D(i,k-i,l),\\
U_i&=D(i,k-1-i,l),\\
V_i&=D(i,k-i,l-1),\\
N_i&=D(i,k-1-i,l-1).
\end{aligned}
\tag{2.2}
\]
For \(Z_i,V_i\), use \(0\le i\le\lfloor k/2\rfloor\). For \(U_i,N_i\), use \(0\le i\le\lfloor(k-1)/2\rfloor\). Omit inadmissible triples and identify repetitions.

Let \(W\) be the flagless elements of \(Q_{k,l}\) whose flagged versions do not lie in \(Q_{k,l}\). Then
\[
W=\{c,d,e\}\cup\{Z_i,U_i,V_i,N_i\},
\tag{2.3}
\]
with exactly these adjustments:

| Parameters | Adjustment |
|---|---|
| \(l\ge k+2\) | None |
| \(l=k+1\) | Omit \(N_0\) |
| \(l=k\) | Omit \(N_1\); identify \(V_0=U_0\) |

Here and below an already inadmissible \(N_1\) remains omitted.

**Verification of (2.3).** A \(J(i,j)\)-element admits a flag below \(J(k,l)\) precisely when
\[
k-i\ge2\quad\text{or}\quad l-j\ge2.
\]
Its exceptions are therefore \(c,d,e\).

For a triple \(u\), choose the entry assigned to the one-blue slot. If \(u\) is exceptional, every feasible assignment has both red slacks at most one. Hence its total red deficit is at most two.

Because \(l\ge k\), assigning a largest entry to the one-blue slot is feasible whenever any assignment is feasible: the other two entries then have the smallest possible sum. The candidates are exactly the four families in (2.2).

The alternative assignments permitting a flag account for the two omissions:

- At \(l=k+1\), \(N_0=(0,k-1,k)\) can assign \(k-1\) to the one-blue slot, leaving slack two there.
- At \(l=k\), \(N_1=(1,k-2,k-1)\) can assign \(k-2\) to the one-blue slot, again leaving slack two.

For the remaining candidates, the inequalities defining a feasible alternative assignment exclude slack two. This proves the list.

The set \(W\) is an upper set. Its complement
\[
B=Q_{k,l}\setminus W
\]
is contractible by adding a red pair.

### 2.3. Reduction after deleting \(c\)

Delete \(c\), then delete \(e\) under \(d\).

Next delete the members of the \(V\)- and \(N\)-families whose largest entry is \(l-1\), in decreasing rank order. Retain the duplicate \(V_0=U_0\) when \(l=k\).

These are upper-beat deletions:

- \(V_i\) is deleted under \(Z_i\);
- after the \(V\)-deletions, \(N_i\) is deleted under \(U_i\).

The result is
\[
R=B\cup\{d\}\cup\{U_i,Z_i\}.
\tag{2.4}
\]

The lower link of \(d\) in \(R\) is
\[
Q_{k-1,l}\setminus\bigl(\{e\}\cup\{\text{deleted }N_i\}\bigr).
\tag{2.5}
\]
In \(Q_{k-1,l}\setminus\{e\}\), each additional \(N_i\) is an upper beat point under \(U_i\). Thus (2.5) has the homotopy type of
\[
Q_{k-1,l}\setminus\{J(k-1,l-1)\}.
\]
It is contractible by induction on \(k\). The base \(k\le2\) was proved in round 1. The induction never encounters \((3,3)\), since \(l\ge k>k-1\).

We may therefore delete \(d\).

### 2.4. A generic punctured-link observation

Suppose \(r\ge q+2\), and put
\[
\begin{aligned}
v&=(p,q,r-1),&
u&=(p,q-1,r),\\
n&=(p,q-1,r-1),&
n'&=(p-1,q,r-1).
\end{aligned}
\]

Start with \(L(p,q,r)\setminus\{v\}\), which is contractible by (1.1).

- When present, \(n'\) is an upper beat point under \((p-1,q,r)\).
- If \(p<q\) and \(u,n\) are admissible, delete \(n\) under \(u\). The lower link of \(u\) after this deletion is
  \[
  L(p,q-1,r)\setminus\{n\},
  \]
  which is contractible by (1.1). Hence \(u\) can also be deleted.
- When \(p=q\), the \(u,n\) pair is omitted in this statement; the remaining \(n'\)-deletion applies.

Thus deleting the indicated additional vertices preserves contractibility. Inadmissible vertices are simply absent.

### 2.5. Finishing the dominant regime

Starting from (2.4) with \(d\) removed, process the \(Z_i\) in decreasing \(i\).

If \(U_i\) exists, its only remaining upper cover is \(Z_i\), so first delete \(U_i\) under \(Z_i\). The lower link of \(Z_i\) is its original lower interval with the applicable members of
\[
\{V_i,U_i,N_i,N_{i-1}\}
\tag{2.6}
\]
removed.

For \(i\ge2\), and also for \(i=1\) when \(l\ge k+1\), this link is contractible by §2.4.

There are three boundary links to check.

**The link at \(i=1,\ l=k,\ k\ge4\).** Put \(q=k-1\ge3\). The link is
\[
L(1,q,q+1)\setminus
\{(1,q-1,q+1),(1,q,q),(0,q,q)\}.
\tag{2.7}
\]
The first two deletions give the contractible family \(R(1,q)\) from round 2. The additional vertex \((0,q,q)\) is an upper beat point under \((0,q,q+1)\). Therefore (2.7) is contractible.

For clarity, the required \(R(1,q)\) contraction follows directly from the flag list: after deleting the first two vertices, the remaining exceptions are
\[
(0,q,q+1),\quad(0,q-1,q+1),\quad(0,q,q).
\]
Delete the latter two under the first. Its remaining lower link is the two-blue flag complement.

**The final link \(i=0,\ l=k+1\).** It is
\[
L(0,k,k+1)\setminus\{(0,k,k),(0,k-1,k+1)\},
\]
the two-blue flag complement.

**The final link \(i=0,\ l=k\).** It is
\[
L(0,k,k)\setminus\{(0,k-1,k),(0,k-1,k-1)\},
\]
again the two-blue flag complement.

For \(i=0,\ l\ge k+2\), §2.4 applies directly.

All these links are contractible. Removing their vertices leaves \(B\), which is contractible. Consequently,
\[
\boxed{
Q_{k,l}\setminus\{J(k,l-1)\}\simeq *
\quad(l\ge k,\ (k,l)\ne(3,3)).
}
\tag{2.8}
\]
Adding the deleted coatom proves
\[
\boxed{Q_{k,l}\simeq\Sigma Q_{k,l-1}.}
\tag{2.9}
\]

Together with the previously proved \(k\le2\) cases, this covers every valid parameter in the stated regime.

### 2.6. The exceptional case \((k,l)=(3,3)\)

Here the flag exceptions are
\[
\begin{aligned}
c&=J(3,2),&d&=J(2,3),&e&=J(2,2),\\
z_0&=D(0,3,3),&z_1&=D(1,2,3),\\
u&=D(0,2,3),&v&=D(1,2,2),&n&=D(0,2,2).
\end{aligned}
\]

I claim
\[
Q_{3,3}\setminus\{c,z_0\}\simeq *.
\tag{2.10}
\]

With \(B\) the flag complement, delete
\[
e\text{ under }d,\qquad
v\text{ under }z_1,\qquad
n\text{ under }u.
\]
The remaining poset is \(B\cup\{d,u,z_1\}\).

The lower link of \(d\) is
\[
Q_{2,3}\setminus\{J(2,2),D(0,2,2)\}.
\]
It is contractible: the first deletion is the established \(k=2\) puncture, and the second is an upper-beat deletion under \(D(0,2,3)\). Delete \(d\), then delete \(u\) under \(z_1\).

The remaining lower link of \(z_1\) is
\[
L(1,2,3)\setminus\{D(0,2,3),D(1,2,2),D(0,2,2)\},
\]
its flag complement. This proves (2.10).

Therefore
\[
\boxed{
Q_{3,3}\simeq
\Sigma Q_{3,2}\vee\Sigma L(0,3,3)
\simeq\bigvee_4S^5.
}
\tag{2.11}
\]
Moreover, adding \(z_0\) alone to the contractible complement in (2.10) gives
\[
\boxed{Q_{3,3}\setminus\{c\}\simeq S^5.}
\tag{2.12}
\]
Thus the single-coatom rule genuinely fails here.

This completes task 1: the remaining part of Lemma 2 is \(2\le l<k\).

## 3. PROVED: a residue-surjectivity lemma for triples

The following lemma is useful for the common reduction in §6.

**Largest-coordinate residue lemma.** For every admissible non-bottom triple \(w=(p,q,r)\), the coatom residue
\[
\epsilon_w:
\widetilde H_{p+q+r-1}(L(p,q,r+1))
\longrightarrow
\widetilde H_{p+q+r-2}(L(p,q,r))
\tag{3.1}
\]
is onto over \(\mathbb Z\).

If \(r\ge q+1\), this is the generic suspension isomorphism.

Suppose \(r=q\).

- For \(p=0\), it is a projection in the established two-blue adjacent recursion.
- For \(p=1\), split the unique mixed pair. The two residue squares identify (3.1), up to a unit sign, with the corresponding two-blue residue. Hence it is onto.
- For \(p\ge2,\ q\ge p+1\), the adjacent triple recursion explicitly includes the coatom \((p,q,q)\), so its residue is onto.

It remains to treat \(w=(p,p,p)\), \(p\ge2\). Put
\[
t=(p,p,p+1),\quad
v=(p-2,p,p)^+,\quad
A=(p-2,p,p+1)^+,\quad
C=(p-1,p,p)^+.
\]
The diagonal recursion makes
\[
\operatorname{res}_{w,v}:\widetilde H_*(L(w))
\longrightarrow\widetilde H_{*-1}(L(v))
\]
an isomorphism. The adjacent-diagonal recursion for \(t\) gives an isomorphism of its top homology onto the direct sum of the \(A\)- and \(C\)-residue groups.

In the support poset, the rank-two interval \((v,t)\) has exactly the three intermediate elements
\[
w,\ A,\ C.
\]
The cycle relation at \(v\) therefore gives
\[
\operatorname{res}_{w,v}\operatorname{res}_{t,w}
=
\pm\operatorname{res}_{A,v}\operatorname{res}_{t,A}
\pm\operatorname{res}_{C,v}\operatorname{res}_{t,C}.
\tag{3.2}
\]

Under the flag suspension identifications, \(\operatorname{res}_{A,v}\) is the largest-coordinate residue
\[
L(p-2,p,p+1)\longrightarrow L(p-2,p,p).
\]
This is onto by the already handled gap-two case, including its \(p-2=0,1\) endpoints.

Choose the \(C\)-residue to be zero and choose the \(A\)-residue to lift any prescribed class of \(L(v)\). Equation (3.2), followed by the inverse of \(\operatorname{res}_{w,v}\), proves the remaining surjectivity. \(\square\)

## 4. Integer chain model and basis conventions

### 4.1. Why the smaller matrices compute actual homology

Let \(P\) be a lower ideal in the support poset, excluding the bottom. Suppose every \(L(x)\), \(x\in P\), has free homology concentrated in degree \(\operatorname{rk}(x)-2\).

Filter \(\Delta P\) by vertex rank. At rank \(r\), the relative homology is
\[
\bigoplus_{\substack{x\in P\\\operatorname{rk}(x)=r}}
\widetilde H_{r-2}(L(x)),
\]
placed in degree \(r-1\). The rank-filtration spectral sequence has one nonzero row. It therefore computes \(\widetilde H_*(P)\) using the augmented complex
\[
C_{r-1}(P)=
\bigoplus_{\substack{x\in P\\\operatorname{rk}(x)=r}}
\widetilde H_{r-2}(L(x)),
\tag{4.1}
\]
whose differential consists of coatom residues.

This construction is natural for lower-ideal inclusions and their pairs.

For a new top \(x\), all proper lower intervals have already been processed. Its top homology is the integral kernel of the highest differential in (4.1). Checking exactness in every lower degree then verifies the induction hypothesis for \(x\). Thus the computation does not assume Lemmas 2 or 3.

Orient signed cones so that their boundary is the prescribed link cycle. This fixes the signs used below.

### 4.2. Bases used in the computation

**Triple bases.** These are the round-2 coatom-path/tiling bases, with branches in the order displayed there. Flagged intervals use the residue isomorphism at their flagless counterpart.

**Source bases.** Use the following ordered residue normalizations:

| Source | Ordered coatom residues defining its basis |
|---|---|
| \(Q_{k,0}\) | \(D(0,i,k-i)\), increasing \(i\) |
| \(Q_{k,1}\) | \(J(k,0)\) |
| \(Q_{k,l}\), \(k\le2,\ l\ge2\) | \(J(k,l-1)\) |
| \(Q_{k,l}\), \(l\ge k\), except \((3,3)\) | \(J(k,l-1)\) |
| \(Q_{k,2}\), \(3\le k\le6\) | \(J(k-1,2)\), then \(D(0,2,k)\) |
| \(Q_{3,3}\) | \(J(3,2)\), then \(D(0,3,3)\) |

Zero summands are omitted.

For the remaining \(Q_{k,l}\), use the recursively constructed integral kernel basis. Order elements by
\[
(\operatorname{rank},\ \text{number of blue-containing blocks},\
\text{block tuple},\ \text{flag}),
\]
using \(J(k,l)=((k,2),(l,1))\). Within a lower-interval summand, retain its already defined basis order.

The kernel algorithm repeatedly chooses the leftmost column containing a unit among the unprocessed rows, takes the first such row, normalizes the pivot to \(1\), and clears its column. The free columns in increasing order define the kernel basis. Exact Euclidean/Smith reduction handles a residual without an immediately available unit.

Every saved kernel basis was independently checked for saturation. Rational nullspaces were not substituted for integral bases.

## 5. NUMERICAL, EXACT: the matrices of \(\partial_{\ge2}\)

### 5.1. Row and column blocks

Columns are grouped by increasing \(l\), with the source bases from §4.2. Rows are grouped by lexicographically increasing target triple, with its recursive basis order.

| \(a\) | Source block dimensions, \(l=2,\ldots,a-4\) | Target blocks and dimensions |
|---|---|---|
| 6 | \(5\) | \(222:1\) |
| 7 | \(7,7\) | \(223:3\) |
| 8 | \(9,10,7\) | \(224:3,\ 233:3\) |
| 9 | \(13,13,12,7\) | \(225:3,\ 234:8,\ 333:1\) |
| 10 | \(17,20,17,12,7\) | \(226:3,\ 235:8,\ 244:5,\ 334:6\) |

Here \(234\), for example, means \(D(2,3,4)\).

The complete matrices follow in sparse row notation. In a row, `c:v` means entry \(v\) in column \(c\). Indices are one-based; every unlisted entry is zero.

### \(a=6\): \(1\times5\)

```text
1 | 1:3  4:1  5:1
```

### \(a=7\): \(3\times14\)

```text
1 | 1:-1  2:-1  5:-1  6:1  12:1
2 | 3:-2  7:2  13:1
3 | 1:-2  2:1  4:-1  6:-1  14:1
```

### \(a=8\): \(6\times26\)

```text
1 | 1:1  4:-1  5:1  8:1  24:-1
2 | 5:-2  9:2  25:-1
3 | 1:2  4:2  8:-1  26:-1
4 | 3:-1  5:-1  7:1  9:1  17:1
5 | 2:1  4:1  6:-1  8:-1  18:1
6 | 3:1  5:1  7:-1  9:-1  19:1
```

### \(a=9\): \(12\times45\)

```text
 1 | 6:1  43:1
 2 | 2:-2  44:1
 3 | 7:1  45:1
 4 | 8:1  20:1  32:1
 5 | 11:2  22:2  27:-4  28:2  31:-2  33:2  35:-2  36:-1  38:-1
 6 | 9:1  21:1  24:1  33:1
 7 | 10:1  21:1  34:1
 8 | 11:1  22:1  35:1
 9 | 13:-1  23:1  36:1
10 | 12:1  24:1  37:1
11 | 13:1  25:1  38:1
12 | 26:1
```

### \(a=10\): \(22\times73\)

```text
 1 | 6:1  71:-1
 2 | 2:-2  72:-1
 3 | 7:1  73:-1
 4 | 8:1  26:1  60:-1
 5 | 11:2  29:2  55:4  56:-2  59:2  61:-2  63:2  64:1  66:1
 6 | 9:1  27:1  61:-1
 7 | 10:1  28:1  62:-1
 8 | 11:1  29:1  63:-1
 9 | 13:-1  30:1  64:-1
10 | 12:1  31:1  65:-1
11 | 13:1  32:1  66:-1
12 | 14:1  46:1
13 | 15:1  47:1
14 | 16:1  38:2  39:8  40:2  42:-4  47:2  48:-2  49:1
15 | 15:-2  48:1
16 | 17:1  49:1
17 | 33:1  50:1
18 | 34:1  51:1
19 | 52:1
20 | 35:1  54:-1
21 | 36:1  53:1
22 | 37:1  54:1
```

### 5.2. Explicit unitriangular minors and right inverses

For each matrix \(M_a\), the following ordered rows \(\rho\) and ordered columns \(C\) make
\[
L_a=M_a[\rho,C]
\]
lower triangular with diagonal entries in \(\{1,-1\}\).

| \(a\) | Ordered rows \(\rho\) | Ordered columns \(C\) |
|---|---|---|
| 6 | \(1\) | \(4\) |
| 7 | \(1,2,3\) | \(1,13,4\) |
| 8 | \(1,2,3,5,6,4\) | \(1,25,26,2,3,17\) |
| 9 | \(1,2,3,4,6,7,8,5,10,11,9,12\) | \(6,44,7,8,9,10,11,36,12,13,23,26\) |
| 10 | \(1,2,3,4,6,7,8,5,10,11,9,12,13,15,14,16,17,18,19,20,21,22\) | \(6,72,7,8,9,10,11,64,12,13,30,14,15,48,16,17,33,34,52,35,36,37\) |

Changing the signs of selected columns makes these unitriangular.

Let \(P_\rho\) reorder target coordinates by \(\rho\), and let \(E_C\) insert coordinates into source positions \(C\). Then the explicit formula
\[
\boxed{R_a=E_C\,L_a^{-1}P_\rho}
\tag{5.1}
\]
is an integer right inverse:
\[
M_aR_a=I.
\]

The maximum absolute entries in these right inverses are respectively
\[
1,\ 2,\ 2,\ 2,\ 4.
\]

The same construction succeeded at \(a=11,12\), with matrix sizes \(40\times116\) and \(67\times183\). Their complete matrices, row/column orders, and right inverses are included in the saved artifacts.

### 5.3. The observed pattern and the attempted proof

**CONJECTURE — greedy triangular-minor pattern.** With the recursive bases and ordering above, select pivot columns by the deterministic unit-elimination rule. The resulting square submatrix admits complete peeling: repeatedly take the first remaining row with exactly one remaining nonzero entry, equal to \(\pm1\).

This was verified for every \(6\le a\le12\). It supplies signed unitriangular minors in the original source and target bases.

The data require interleaving different source summands. For example, at \(a=9\), row 2 has coefficient \(-2\) in the \(l=2\) source and coefficient \(1\) in the \(l=5\) source. Assigning that coordinate solely to the smallest entry of its target triple loses integral surjectivity.

The largest-coordinate lemma supplies a provable triangular filtration for the lowest map of the flag complex below. I have not extended that argument to \(\partial_{\ge2}\) itself, nor found a closed description of its selected columns in path/tiling labels. Thus the all-parameter triangular-minor claim remains a conjecture.

## 6. PROVED: one surjectivity condition covering both lemmas

### 6.1. The three-term flag complex

Let \(x=J(k,l)\), or \(x=\{(a,3)\}\), and write \(R=\operatorname{rk}(x)\). Assume concentration for its proper lower intervals, as an induction hypothesis.

Let \(W(x)\) be the flag exceptions in \(L(x)\). Its complement is a contractible lower ideal. The relative version of (4.1) therefore computes \(\widetilde H_*(L(x))\) using only the elements of \(W(x)\).

For \(J(k,l)\), a flag exception has red deficit at most two. Its possible ranks are
\[
R-1,\ R-2,\ R-3.
\]
For the global top \(\{(a,3)\}\), flag exceptions have red deficit at most one; the different blue-block types again give those same three ranks.

Consequently the relative complex is
\[
F_0(x)\xrightarrow{A_x}F_1(x)\xrightarrow{B_x}F_2(x),
\tag{6.1}
\]
where
\[
F_j(x)=
\bigoplus_{\substack{w\in W(x)\\\operatorname{rk}(w)=R-1-j}}
\widetilde H_{R-3-j}(L(w)).
\tag{6.2}
\]
Its degrees are \(R-2,R-3,R-4\).

Every entry of \(A_x,B_x\) is a coatom residue in the same recursive bases as §4.

### 6.2. The lowest map is always onto

**PROVED:** \(B_x\) is onto over \(\mathbb Z\).

Every summand of \(F_2(x)\) is indexed by a triple \(w=(p,q,r)\). Increase its largest entry:
\[
w^\uparrow=(p,q,r+1).
\]
This is an admissible element of \(W(x)\) one rank higher.

For a local \(J(k,l)\), the deficit-two exceptional assignment has one unit of slack in each target block. Increasing any one coordinate, in particular the largest, preserves feasibility. Since \(W(x)\) is an upper set, \(w^\uparrow\) remains exceptional. The global case is immediate.

The component
\[
\widetilde H_*(L(w^\uparrow))
\longrightarrow\widetilde H_{*-1}(L(w))
\]
is onto by §3.

Every other flagless coatom of \(w^\uparrow\) is lexicographically smaller than \(w\). Thus, in lexicographic order on the \(F_2\)-triples, integral lifts through these summands give a triangular system with identity diagonal blocks. This proves surjectivity.

In particular, \(F_2(x)\) can be split off integrally. The sole remaining condition for concentration is
\[
\boxed{A_x:F_0(x)\twoheadrightarrow\ker B_x.}
\tag{6.3}
\]

**Unified conjecture.** In the rank induction, (6.3) holds for every \(J(k,l)\) and every global top \(\{(a,3)\}\).

Proving this one statement would establish both Lemma 2 and global concentration, hence Lemma 3. Flagged lower intervals are handled by their suspension isomorphisms. The lowest-map surjectivity is already proved; the middle exactness in (6.3) remains open.

### 6.3. The pair obtained by deleting two \(J\)-coatoms

For the open region, put
\[
P=Q_{k,l},\qquad
M=\{J(k-1,l),J(k,l-1)\},\qquad
K=P\setminus M.
\]
Only the two unflagged \(J\)-coatoms are removed.

Their links are \(Q_{k-1,l}\) and \(Q_{k,l-1}\). Under the induction hypothesis, the pair sequence gives
\[
\widetilde H_{a-1}(P)
\longrightarrow
\widetilde H_{a-2}(Q_{k-1,l})\oplus
\widetilde H_{a-2}(Q_{k,l-1})
\xrightarrow{\alpha_{k,l}}
\widetilde H_{a-2}(K)
\longrightarrow
\widetilde H_{a-2}(P)
\longrightarrow0.
\tag{6.4}
\]

Deleting these maximal vertices leaves the lowest flag differential unchanged. By §6.2, \(K\) has no homology below degree \(a-2\). Hence
\[
\boxed{\text{Lemma 2 at }(k,l)\iff \alpha_{k,l}\text{ is onto}.}
\tag{6.5}
\]

Here is the explicit matrix description. Let \(Z\) be an integral basis matrix for cycles in degree \(a-2\) of the rank-filtration complex. Express the boundaries of the remaining top generators and the removed generators in this basis:
\[
ZC_{\rm keep}=D_{\rm keep},\qquad
ZC_M=D_M.
\]
Then
\[
\widetilde H_{a-2}(K)
=
\mathbb Z^{\operatorname{cols}Z}/\operatorname{im}C_{\rm keep},
\]
and
\[
\boxed{\alpha_{k,l}(v)=[C_Mv].}
\tag{6.6}
\]
Thus this pair map and \(\partial_{\ge2}\) use the same residue matrices. The pair target is a quotient of the cycle module.

### 6.4. Exact local computations

All targets in the following table were free, and all maps were integrally onto. Columns list
\[
\dim F_0,\ \dim F_1,\ \dim F_2,\qquad
\operatorname{rank}\widetilde H_{a-2}(K),\qquad
\text{size of }\alpha_{k,l}.
\]

| \((k,l)\) | Flag dimensions | Pair target rank | Pair matrix size |
|---|---:|---:|---:|
| \((4,2)\) | \(11,6,0\) | 2 | \(2\times6\) |
| \((3,3)\) | \(7,4,1\) | 1 | \(1\times4\) |
| \((5,2)\) | \(16,9,0\) | 3 | \(3\times9\) |
| \((4,3)\) | \(16,9,0\) | 3 | \(3\times9\) |
| \((6,2)\) | \(22,13,0\) | 4 | \(4\times12\) |
| \((5,3)\) | \(23,16,3\) | 5 | \(5\times14\) |
| \((7,2)\) | \(31,19,1\) | 5 | \(5\times16\) |
| \((6,3)\) | \(34,23,2\) | 7 | \(7\times19\) |
| \((5,4)\) | \(32,21,1\) | 7 | \(7\times17\) |
| \((8,2)\) | \(42,28,3\) | 7 | \(7\times22\) |
| \((7,3)\) | \(46,31,5\) | 9 | \(9\times26\) |
| \((6,4)\) | \(46,32,3\) | 10 | \(10\times25\) |
| \((9,2)\) | \(57,38,5\) | 9 | \(9\times29\) |
| \((8,3)\) | \(67,45,5\) | 13 | \(13\times37\) |
| \((7,4)\) | \(70,48,7\) | 13 | \(13\times37\) |
| \((6,5)\) | \(59,44,2\) | 12 | \(12\times29\) |
| \((10,2)\) | \(75,52,8\) | 12 | \(12\times39\) |
| \((9,3)\) | \(95,67,10\) | 17 | \(17\times51\) |
| \((8,4)\) | \(108,73,6\) | 20 | \(20\times56\) |
| \((7,5)\) | \(94,67,10\) | 17 | \(17\times46\) |

For example, \(\alpha_{7,2}\) has source blocks \(Q_{6,2}\) and \(Q_{7,1}\), of dimensions \(9\) and \(7\). In the saved quotient basis, its complete matrix is:

```text
1 | 7:-1  9:-1  11:1  13:1
2 | 1:1  5:3  9:-4  10:2  11:2  12:-1  13:2  15:-1  16:2
3 | 3:-1  5:-1  7:1  9:1  14:-1
4 | 5:1  9:-1  13:1  16:1
5 | 9:1  10:-1  11:-1
```

The saved \(Z\) and quotient-coordinate matrices specify this target basis exactly.

This complement is not contractible: the computation gives
\[
\widetilde H_8(K)=\mathbb Z^2,\qquad
\widetilde H_7(K)=\mathbb Z^5.
\]
The pair-boundary approach therefore remains useful after a small-coatom wedge decomposition fails.

### 6.5. What happens to the lower \(B3\)-type removal attempt

There is a concrete obstruction to a simple weak-point deletion already in \(Q_{7,2}\).

Take
\[
w=D(1,3,3).
\]
Its strict upper interval has the three intermediate elements
\[
J(6,1),\quad D(1,3,4),\quad D(2,3,3),
\]
and the three maximal elements
\[
J(7,1),\quad J(6,2),\quad D(2,3,4).
\]
The incidences form a six-cycle:
\[
\begin{aligned}
J(6,1)&<J(7,1),J(6,2),\\
D(1,3,4)&<J(7,1),D(2,3,4),\\
D(2,3,3)&<J(6,2),D(2,3,4).
\end{aligned}
\]
Thus its upper link is \(S^1\), while \(L(w)\simeq S^5\). Its full vertex link is \(S^7\). This vertex cannot be discarded by the contractible-link rule.

The flag complex retains this interaction. Its lowest differential has one row; its only nonzero entries are \(-1\) at:

- basis coordinate 5 of \(J(6,1)\);
- basis coordinate 1 of \(D(1,3,4)\);
- basis coordinate 1 of \(D(2,3,3)\).

This gives the desired integral cancellation, but it does not supply a geometric collapse onto the part above one selected \(z\). I did not obtain a general two-stage geometric removal rule.

## 7. NUMERICAL, EXACT: \(a=11,12\)

The rank-filtration computation was inexpensive enough to extend through \(a=12\).

| \(a\) | Global flag dimensions \((F_0,F_1,F_2)\) | \(\operatorname{rank}B\) | \(\operatorname{rank}A\) | Top homology rank |
|---|---:|---:|---:|---:|
| 11 | \(218,180,47\) | 47 | 133 | 85 |
| 12 | \(320,268,73\) | 73 | 195 | 125 |

The images are saturated, and
\[
\operatorname{im}A=\ker B
\]
over \(\mathbb Z\). Therefore
\[
\boxed{
\widetilde H_i(\bar V_{11,3};\mathbb Z)=
\begin{cases}
\mathbb Z^{85},&i=11,\\
0,&i\ne11,
\end{cases}}
\]
and
\[
\boxed{
\widetilde H_i(\bar V_{12,3};\mathbb Z)=
\begin{cases}
\mathbb Z^{125},&i=12,\\
0,&i\ne12.
\end{cases}}
\]

In particular, neither case refutes Lemma 3.

For reference, the newly computed \(Q\)-ranks, ordered by \(l=0,\ldots,a\), are
\[
\begin{aligned}
a=11:\;&20,15,24,27,29,17,12,7,4,1,1,1,\\
a=12:\;&25,20,31,38,41,37,17,12,7,4,1,1,1.
\end{aligned}
\]
Every corresponding lower homology group vanishes, and the top groups are free.

These computations use integral rank-filtration reduction and algebraic cancellations. No simplicial discrete Morse matching certificate is claimed.

## 8. Verification, artifacts, and remaining gap

The independent replay completed successfully:

- **48,162** order comparisons reconstructed by packing actual source blocks into actual target blocks;
- **327** lower intervals replayed;
- **2,544** integral differential checks;
- every saved top kernel checked for saturation;
- all seven global matrices, integer right inverses, and triangular minors replayed;
- all **20** local pair maps replayed;
- agreement with **148** applicable successful records from the supplied tables.

Additional checks verified:

- the dominant-regime set identities and beat deletions in **31** cases, \(3\le k\le10\), \(k\le l\le k+3\), excluding \((3,3)\);
- largest-coordinate residue surjectivity in all **72** nonzero target cases with total red count at most \(11\).

These finite checks support the hand arguments; they are not used to extrapolate the proofs.

The artifacts were:

- `cellular.py`: recursive integral construction.
- `cellular_12.json`: complete basis coordinates and labels.
- `matrices_12.json` and `right_inverses.json`: global matrices and certificates.
- `local_pair_maps.json`: local matrices, cycle bases, and quotient coordinates.
- `global_flag_complexes.json`: global three-term complexes.
- `verify_artifacts.py` and `verify_local.py`: independent arithmetic replay.

The final verification status was read at **2026-12-12 15:41:27 JST**.

The main computations ran sequentially. No Lean was used.

The remaining mathematical gap is specific: **prove \(A_x\twoheadrightarrow\ker B_x\) in the common flag complex for arbitrary parameters.** The dominant regime and its exception are resolved, the lowest differential is universally onto, and the required middle exactness is verified integrally through \(a=12\). The unrestricted middle-surjectivity statement remains open.

---

*Editorial note (added on publication; not part of the report; lines 805–812, 814 and 816 were neutralized: links into a local working folder and resource settings).* Source version sha256 87c87dc3782b9eeadaa4cb8ad401bc1e646708bdd4819a6f910abf081204cecd (817 lines). This report is by OpenAI Codex. **§§1–3 were refereed** in `reviews/ANS-167-codex-referee-round3-and-119.md` (Document 1: ACCEPT, no errors found) by OpenAI Codex, the same model as the author, in a separate session. That referee accepts the proofs "using the stated established inputs"; the inputs from round 1 (ANS-158, Codex; the k ≤ 2 punctures and Q_{3,2} ≃ ⋁_3 S^4, used in §§2.5–2.6) are in `reviews/ANS-158-codex-b3-lemmas-2-3.md`, which is not refereed. **§§4–8 are not refereed:** they are NUMERICAL (exact computations over ℤ), a REDUCTION (§6, which the author labels PROVED) and a CONJECTURE (§§5.3, 8); the unitriangular-minor conjecture is false at a = 13 in its specified bases (ANS-166). The programs, data and logs named in the report are not part of this repository. See `proofs/results_2026-12-12g.md` §§1–2. No human has checked this report.
