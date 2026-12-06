PROVED: If a partition \(z\) consists of at most \(j\ge1\) exceptional parts and copies of one repeated size, then \(\lvert\mu(z)\rvert\le [j(j+1)]^{\ell(z)-1}\), uniformly in all part sizes.

- **PROVED:** For distinct positive integers \(r,s\) and \(a,b\ge1\),
  \[
  \sum_{t=0}^{\min(a,b)}
  \mu\!\left(r^{a-t},s^{b-t},(r+s)^t\right)=0.
  \]
  This is an exact simultaneous cancellation identity for two repeated sizes.
- **PROVED:** There is an exact survivor recursion closed within partitions having at most \(j\) exceptional parts and one repeated size. It includes explicit tests for arithmetic collisions and duplicate endpoints.
- **PROVED:** For fixed \(j\), the exponential growth rate in the repeated multiplicity is at most
  \[
  \rho_j=\frac1{2^{1/j}-1},
  \]
  uniformly in the sizes. Rationality is not needed for this conclusion.
- **PROVED:** A substantial family with two repeated sizes and exceptional parts has rational generating function proportional to \((1+x+y)^{-j}\), under an explicit residue condition.
- **PROVED:** Constants measured per part cannot remain bounded as the number \(d\) of distinct sizes grows: necessarily \(C_d\ge d-1\), even for fixed terminal size sets and even if multiplicative prefactors are allowed.
- **PROVED:** Any bound \(T_0(n)\le D^n\) must have \(D\ge4^{1/5}\).
- **NUMERICAL:** Fresh definition-based computations cover all 1,596 partitions of integers \(1\le n\le18\). The survivor recursion passed 1,477 cases; the two-size identity passed 440 cases.
- **NUMERICAL:** Using the existing exact columns through \(37\), a normalized rational expression for the \((2^a,3^b)\) generating function with numerator and denominator each of bidegree at most \((6,6)\) is excluded by exact rank calculations.
- **EXACT REMAINING GAP:** I do not prove a constant \(C\) with \(\lvert\mu(r^a,s^b)\rvert\le C^{a+b}\) for unrestricted \(a,b\), even for \(r=2,s=3\). Nor do I establish rationality, algebraicity, or D-finiteness of that full bivariate series. The general bound \(T_0(n)\le D^n\) remains unproved here.

## 1. Definitions

For a nonempty integer partition \(z\), write
\[
\mu(z)=\mu_{P_{|z|}}\bigl(z,(|z|)\bigr),
\]
where \(P_n\) is ordered by grouping parts and replacing each group by its sum. Thus
\[
\mu((n))=1,\qquad
\mu(z)=-\sum_{w>z}\mu(w).
\tag{1.1}
\]
Every endpoint in this sum is counted once, regardless of how many groupings produce it.

Write \(\ell(z)\) for the number of parts, and \(U(z)\) for its upper set, including \(z\).

A basic cancellation used below is
\[
x<A<(|x|)
\quad\Longrightarrow\quad
\sum_{z\in U(x)\setminus U(A)}\mu(z)=0.
\tag{1.2}
\]
Indeed, both upper-set sums being subtracted are zero.

All proofs below are ordinary mathematical proofs, not Lean formalizations.

## 2. An exact identity for two repeated sizes

**Theorem 2.1.** For all distinct positive integers \(r,s\) and all \(a,b\ge1\),
\[
\boxed{
\mu(r^a,s^b)=
-\sum_{t=1}^{\min(a,b)}
\mu\!\left(r^{a-t},s^{b-t},(r+s)^t\right).
}
\tag{2.1}
\]

The important ingredient is an intersection identity for upper sets.

### 2.1. Simultaneous monochromatic merges

Suppose first that \(a,b\ge2\). Set
\[
\begin{aligned}
x&=(r^a,s^b),\\
A&=(2r,r^{a-2},s^b),\\
B&=(2s,r^a,s^{b-2}),\\
C&=(2r,2s,r^{a-2},s^{b-2}).
\end{aligned}
\]
Then
\[
\boxed{U(A)\cap U(B)=U(C).}
\tag{2.2}
\]

*Proof.* Assume \(r<s\), and put
\[
g=\gcd(r,s),\qquad R=r/g,\qquad S=s/g.
\]
Then \(S\ge2\).

A grouping of \(x\) into a target partition \(z=(z_1,\ldots,z_k)\) is described by
\[
z_i=r u_i+s v_i,\qquad
\sum_i u_i=a,\quad \sum_i v_i=b.
\tag{2.3}
\]

Suppose one such representation has \(u_i\le1\) for every \(i\). For another representation, equality of the bin sums gives
\[
u_i'-u_i=S q_i
\]
for integers \(q_i\). Since \(S\ge2\), \(u_i\in\{0,1\}\), and \(u_i'\ge0\), every \(q_i\ge0\). Summing over the bins forces every \(q_i=0\). The corresponding \(v_i\) are then also unchanged.

Consequently, if any representation has a bin containing two \(r\)-parts, **every** representation has such a bin.

Now let \(z\in U(A)\cap U(B)\). Choose a representation witnessing \(B\le z\), so that some bin contains two \(s\)-parts. Because \(A\le z\), that representation also contains two \(r\)-parts in some bin. The two selected pairs are disjoint, even if they occupy the same bin. They therefore witness \(C\le z\).

The reverse inclusion is immediate. ∎

### 2.2. Classification of the simultaneous survivors

The same argument proves
\[
\boxed{
U(x)\setminus\bigl(U(A)\cup U(B)\bigr)
=
\left\{
(r^{a-t},s^{b-t},(r+s)^t):
0\le t\le\min(a,b)
\right\}.
}
\tag{2.4}
\]

Indeed, a surviving grouping has at most one part of each original size in each block. Its blocks are therefore \(r\), \(s\), or \(r+s\).

Conversely, a grouping of this form has at most one \(r\)-part per bin. The uniqueness argument above shows that it has no alternative representation containing either prohibited pair.

All four partitions \(x,A,B,C\) are strictly below the top. Inclusion–exclusion and (2.2) give
\[
\sum_{z\in U(x)\setminus(U(A)\cup U(B))}\mu(z)=0,
\]
which proves (2.1) when \(a,b\ge2\).

If one multiplicity is one and the other is at least two, apply (1.2) to the available monochromatic merge. Its survivors are precisely the two terms \(t=0,1\). If \(a=b=1\), the identity is simply \(-1+1=0\). ∎

### 2.3. What this does—and does not—close

The identity is uniform in \(r,s,a,b\), but introduces a third size.

For example,
\[
\mu(2^2,3^2)+\mu(2,3,5)+\mu(5^2)=0.
\]
The last two values are \(2\) and \(-1\), so \(\mu(2^2,3^2)=-1\).

Thus the first nontrivial application already leaves the two-size family. Iterating (2.1) is not, by itself, a finite transfer matrix in \((a,b)\).

## 3. Arithmetic collisions and the two-color model

There is a useful region where dependence on the numerical sizes disappears.

Let \(Q_{a,b}\) be the coarsening poset starting from \(a\) copies of \((1,0)\) and \(b\) copies of \((0,1)\). Its elements retain the two color counts of every block.

**Proposition 3.1.** With \(R=r/g\), \(S=s/g\) as above, if
\[
\boxed{a<S\quad\text{or}\quad b<R,}
\tag{3.1}
\]
then
\[
[(r^a,s^b),(ar+bs)]\cong Q_{a,b}.
\]

*Proof.* On the rectangle \(0\le u\le a,\ 0\le v\le b\), the map
\[
(u,v)\longmapsto ru+sv
\]
is injective under (3.1): a nonzero collision requires coordinate differences of magnitudes at least \(S\) and \(R\). Apply this map to every block. It preserves grouping, and injectivity also reflects grouping, giving the asserted order isomorphism. ∎

Outside this region, arithmetic identifications can change the answer. Fresh exact computations give
\[
\mu(2^3,3^3)=-3,\qquad
\mu(2^3,4^3)=-4.
\tag{3.2}
\]
Both are terminal partitions, with the same multiplicity pattern.

Therefore a universal two-color generating function cannot simply be substituted for every integer-size pair.

## 4. A closed survivor recursion for \(j\) exceptional parts

Fix \(s\ge1\), and write
\[
x=(p_1,\ldots,p_j,s^m),\qquad p_i\ne s.
\]
Assume \(j\ge1,\ m\ge2\), and set
\[
A=(p_1,\ldots,p_j,2s,s^{m-2}).
\tag{4.1}
\]

For a set partition \(\pi\) of \(\{1,\ldots,j\}\), and a choice
\[
\varepsilon_B\in\{0,1\}\quad(B\in\pi),
\qquad t=\sum_{B\in\pi}\varepsilon_B\le m,
\]
form the integer partition
\[
z(\pi,\varepsilon)=
\left(
\left\{\sum_{i\in B}p_i+\varepsilon_Bs:B\in\pi\right\},
s^{m-t}
\right).
\tag{4.2}
\]
Let \(\mathcal E(p,s,m)\) be the **set of distinct resulting integer partitions**.

**Theorem 4.1.**
\[
\boxed{
\mu(x)=
-\sum_{\substack{z\in\mathcal E(p,s,m)\\z\ne x,\ A\not\le z}}\mu(z).
}
\tag{4.3}
\]

*Proof.* In any surviving grouping, a block cannot contain two original \(s\)-parts, since those would witness \(A\le z\). Every block containing no exceptional part must therefore be a singleton \(s\). Every other block consists of a nonempty group of exceptional parts and zero or one \(s\)-part.

These are exactly the candidates (4.2). A candidate survives precisely when it has no alternative grouping witnessing \(A\le z\). Equation (1.2), with duplicate endpoints removed, proves (4.3). ∎

### 4.1. An explicit arithmetic membership test

For a candidate \(z=(z_1,\ldots,z_k)\), introduce variables \(u_1,\ldots,u_j,v,w\), and define
\[
K_z=
\prod_{\nu=1}^{k}
\left(
\sum_{\substack{
I\subseteq[j],\ e\in\{0,1\},\ h\ge0\\
\sum_{i\in I}p_i+2se+sh=z_\nu
}}
u_Iw^ev^h
\right),
\qquad u_I=\prod_{i\in I}u_i.
\tag{4.4}
\]
Then
\[
\boxed{
A\le z
\iff
[u_1\cdots u_j\,w\,v^{m-2}]K_z>0.
}
\tag{4.5}
\]

The coefficient counts assignments of the individually labeled exceptional occurrences, the single \(2s\)-part, and the remaining \(s\)-parts to the target bins. Only its positivity is used.

This makes the recursion explicit even when exceptional parts coincide or sums of exceptional parts create additional collisions.

### 4.2. Closure and termination

If \(\pi\) has \(l\) blocks, the candidate has
\[
\ell(z)=l+m-t.
\tag{4.6}
\]
After absorbing any block of size exactly \(s\) into the repeated multiplicity, there are at most \(l\le j\) exceptional parts.

Every strict candidate has fewer total parts than \(x\). Hence (4.3) is a terminating recursion within the class “at most \(j\) exceptional parts plus one repeated size.”

The state includes the exceptional values. As \(m\) grows, their offsets can grow without bound. Closure of this class therefore does **not** establish a finite-state transfer matrix or rationality.

## 5. Uniform exponential bounds for fixed \(j\)

### 5.1. A general bound by the number of parts

For any partition \(z\) with \(N\) parts,
\[
\boxed{|\mu(z)|\le N!(N-1)!.}
\tag{5.1}
\]

To see this, expand the inverse incidence matrix as an alternating sum over strict chains. Every chain of integer coarsenings lifts to a chain in the set-partition lattice on \(N\) labeled original occurrences.

That lattice has
\[
\prod_{k=2}^{N}\binom{k}{2}
=\frac{N!(N-1)!}{2^{N-1}}
\]
maximal chains. Every chain extends to one of these, and a maximal chain has at most \(2^{N-1}\) subchains containing the endpoints. This bounds the number of chains, and hence the absolute Möbius value, by (5.1).

### 5.2. An explicit bound without a prefactor

**Theorem 5.1.** Fix \(J\ge1\). For every partition consisting of at most \(J\) exceptional parts and copies of one repeated size,
\[
\boxed{
|\mu(z)|\le [J(J+1)]^{\ell(z)-1}.
}
\tag{5.2}
\]

*Proof.* Put \(C=J(J+1)\), and induct on the total number of parts.

Pure repeated partitions have values \(1,-1,0,0,\ldots\), so they satisfy the bound. If the repeated multiplicity is zero or one, then \(N\le J+1\), and (5.1) gives
\[
N!(N-1)!
=\prod_{k=2}^{N}k(k-1)\le C^{N-1}.
\]

Otherwise apply (4.3). Suppose there are \(j\le J\) exceptional parts. A candidate indexed by \(l\) blocks and \(t\) bumps loses \(j-l+t\) parts. Let \(S(j,l)\) denote a Stirling number of the second kind, and
\[
B_j(X)=\sum_lS(j,l)X^l.
\]
Overcounting duplicate and excluded candidates is harmless for an upper bound. The induction hypothesis yields
\[
|\mu(x)|
\le C^{N-1}
\left(
C^{-j}B_j(C+1)-1
\right).
\tag{5.3}
\]
The subtraction removes the unique representation of \(x\) itself.

For each set partition into \(l\) blocks, join the smallest label in each block to its other labels. This injects such partitions into sets of \(j-l\) edges on \(j\) vertices. Therefore
\[
S(j,l)\le\binom{\binom j2}{j-l}.
\]
Consequently,
\[
\begin{aligned}
C^{-j}B_j(C+1)
&=\sum_lS(j,l)C^{-(j-l)}(1+C^{-1})^l\\
&\le(1+C^{-1})^{j+\binom j2}\\
&\le \exp\!\left(\frac{J(J+1)}{2C}\right)
=e^{1/2}<2.
\end{aligned}
\]
The factor in parentheses in (5.3) is less than one, completing the induction. ∎

In particular, for two sizes, with \(h=\min(a,b)\ge1\),
\[
\boxed{
|\mu(r^a,s^b)|\le[h(h+1)]^{a+b-1}.
}
\tag{5.4}
\]
This controls every fixed-multiplicity strip uniformly in the numerical sizes, but its base grows with \(h\).

### 5.3. A sharper growth-rate bound in the repeated multiplicity

Define
\[
\rho_j=\frac1{2^{1/j}-1}\qquad(j\ge1).
\]

**Theorem 5.2.** For every \(c>\rho_j\), there is an explicit constant \(A_j(c)\), independent of all part sizes, such that
\[
\boxed{
|\mu(p_1,\ldots,p_j,s^m)|\le A_j(c)c^m.
}
\tag{5.5}
\]
Thus the associated one-variable series converges absolutely whenever
\[
\boxed{|t|<2^{1/j}-1.}
\tag{5.6}
\]

*Proof.* Fix \(c>\rho_J\), and prove the claim for \(0\le j\le J\). Put \(A_0=1\), and define
\[
q_j=(1+c^{-1})^j-1<1.
\]
For \(j\ge1\), set
\[
R_j=
\sum_{l=1}^{j-1}
S(j,l)(1+c^{-1})^l
\max_{0\le h\le l}\bigl(A_{l-h}c^h\bigr),
\tag{5.7}
\]
and take
\[
A_j=
\max\left\{
(j+1)!j!,
\frac{R_j}{1-q_j}
\right\}.
\tag{5.8}
\]

The initial multiplicities \(m=0,1\) follow from (5.1).

In (4.3), candidates with \(l=j\) have no exceptional merges. Every strict one uses at least one bump, and their combined majorant is
\[
A_jc^m\sum_{t=1}^{j}\binom jt c^{-t}
=A_jc^mq_j.
\]
For a candidate with \(l<j\), let \(h\) exceptional blocks become ordinary \(s\)-parts. Its normalized parameters are
\[
j'=l-h<j,\qquad m'=m-t+h.
\]
Induction on \(j\) bounds its contribution by
\[
A_{l-h}c^{m-t+h}.
\]
Summing the overcounted candidates gives at most \(c^mR_j\). Equation (5.8) now closes induction on \(m\). ∎

The rate bound satisfies
\[
\rho_j\sim\frac{j}{\log2}.
\]
It is not claimed to be sharp. In particular, the two-exceptional formulas in ANS-075 give a substantially better rate for \(j=2\).

## 6. Two repeated sizes plus exceptional parts: a rational subclass

There is a useful exact family with arbitrarily many repeated sizes.

**Pointed residue lemma.** Suppose a partition contains exactly one part not divisible by \(q\), and its other parts have multiplicities \(c_1,\ldots,c_h\). If there are \(M=\sum c_i\) other parts, then
\[
\boxed{\mu(z)=(-1)^M\frac{M!}{c_1!\cdots c_h!}.}
\tag{6.1}
\]

This is the residue version of the pointed-coarsening theorem of [Mirzavaziri–Yaqubi, Theorem 6](https://arxiv.org/html/2611.18194v1).

*Proof.* The exceptional residue identifies one marked block in every coarsening. Subtract the original marked part from that block, deleting a zero remainder. For an unmarked coarsening with \(k\) parts and multiplicities \(d_i\), its fiber consists of leaving the marker separate or attaching it to one part of each distinct size. Their proposed signed contributions sum to
\[
(-1)^k\frac{k!}{\prod_i d_i!}
+
(-1)^{k-1}
\sum_i
\frac{(k-1)!}{(d_i-1)!\prod_{\nu\ne i}d_\nu!}
=0.
\]
The singleton value is one. Induction using (1.1) proves the formula. ∎

### 6.1. One exceptional part and two repeated sizes

If \(q\mid r,s\), \(q\nmid p\), and \(r\ne s\), then
\[
\mu(p,r^a,s^b)=(-1)^{a+b}\binom{a+b}{a}.
\]
Hence
\[
\boxed{
\sum_{a,b\ge0}\mu(p,r^a,s^b)x^ay^b
=\frac1{1+x+y}.
}
\tag{6.2}
\]
In particular,
\[
|\mu(p,r^a,s^b)|\le2^{a+b}.
\]

For example, this completely solves the terminal family
\[
(3,2^a,4^b)
\]
with both multiplicities unbounded.

### 6.2. More exceptional parts

Suppose there are \(j\) fixed exceptional parts, exactly one not divisible by \(q\). Let the other \(j-1\) exceptional parts have multiplicities \(e_1,\ldots,e_h\), and suppose their sizes differ from \(r,s\), both divisible by \(q\). Then
\[
\boxed{
\sum_{a,b\ge0}
\mu(p_1,\ldots,p_j,r^a,s^b)x^ay^b
=
\frac{(-1)^{j-1}(j-1)!}{\prod_i e_i!}
(1+x+y)^{-j}.
}
\tag{6.3}
\]

The analogous formula for any number of repeated sizes replaces \(x+y\) by their variable sum.

These are proved rational families. They do not establish rationality for arbitrary exceptional parts, or for the unpointed family \((2^a,3^b)\).

## 7. Uniformity in the number of distinct sizes

The distinction between a bound per part and a bound per unit of total size is essential.

### 7.1. Per-part growth constants necessarily diverge

For \(d\ge2\), consider the fixed terminal size set
\[
z_{d,m}=
\left(3,2^m,4^m,\ldots,(2d-2)^m\right).
\]
It has exactly \(d\) distinct sizes. By (6.1),
\[
\boxed{
|\mu(z_{d,m})|
=\frac{((d-1)m)!}{(m!)^{d-1}}.
}
\tag{7.1}
\]
Its length and mass are
\[
N=1+(d-1)m,\qquad n=3+d(d-1)m.
\]

Put \(q=d-1\). The balanced multinomial coefficient satisfies
\[
\frac{q^{qm}}{(qm+1)^q}
\le\frac{(qm)!}{(m!)^q}
\le q^{qm}.
\tag{7.2}
\]
For the lower bound, sum all multinomial coefficients with total \(qm\), use at most \((qm+1)^q\) possible count vectors, and note that the balanced coefficient is maximal.

Taking roots gives
\[
\lim_{m\to\infty}|\mu(z_{d,m})|^{1/N}=d-1.
\]
Therefore any per-part bound
\[
|\mu(z)|\le A\,C_d^{\ell(z)}
\]
covering all partitions with \(d\) distinct sizes must satisfy
\[
\boxed{C_d\ge d-1.}
\tag{7.3}
\]
This remains true if \(A\) depends on the fixed size set.

Thus boundedness of the per-part constants as \(d\to\infty\) is **false**, not merely unsupported by the data.

### 7.2. Consequence for the mass-based target

The same family gives
\[
\lim_{m\to\infty}|\mu(z_{d,m})|^{1/n}
=(d-1)^{1/d}.
\]
Taking \(d=5\),
\[
\boxed{T_0(n)\le D^n\ \Longrightarrow\ D\ge4^{1/5}.}
\tag{7.4}
\]

This is compatible with a uniform mass-based bound.

### 7.3. Why a constant insertion factor fails

The inequality
\[
|\mu(z\cup\{s\})|\le K|\mu(z)|
\]
already fails when \(\mu(z)=0\); for example, \(z=(2^3)\) and \(s=3\).

Adding \(1\) to the absolute values does not repair a universal constant-per-insertion claim. For
\[
z_d=(2,4,8,\ldots,2^d),
\]
all subset sums are distinct, so its upper interval is the set-partition lattice on \(d\) elements. Thus
\[
|\mu(z_d)|=(d-1)!,
\]
and
\[
\frac{1+|\mu(z_{d+1})|}{1+|\mu(z_d)|}
=\frac{1+d!}{1+(d-1)!}
\]
is unbounded.

These examples exclude an unweighted insertion principle. They do not exclude a principle that charges for the numerical size or includes an ordering factor.

## 8. Exact numerical evidence

### 8.1. Fresh computations

The independent program `exact.py`:

1. enumerates integer partitions;
2. generates distinct binary merges;
3. constructs upper sets by transitive closure;
4. evaluates (1.1) using exact integers.

It imports no previous project computation code.

Fresh complete columns were generated for \(1\le n\le18\), totaling **1,596 values**. Every value agrees with the corresponding existing column.

The bounded verification program gave:

| Check | Range | Cases | Failures |
|---|---|---:|---:|
| General survivor classification | \(n\le18,\ 1\le j\le4,\ m\ge2\) | 1,477 | 0 |
| Survivor zero-sum recurrence | Same range | 1,477 | 0 |
| Candidate packing tests used in those classifications | Same range | 22,845 | 0 |
| Two-size identity (2.1) | All \(r<s,\ a,b\ge1,\ ra+sb\le18\) | 440 | 0 |
| Common-upper-set identity (2.2) | Same range, \(a,b\ge2\) | 136 | 0 |
| Bound (5.2) | Selected repeated size present, \(1\le j\le4,\ n\le18\) | 2,982 | 0 |
| Pointed formula | Every partition with exactly one odd part, \(n\le18\) | 187 | 0 |

Independent vector-coarsening computations also gave:

| \(b\) | Elements of \(Q_{3,b}\) | Bottom-to-top Möbius value |
|---:|---:|---:|
| 1 | 7 | \(-1\) |
| 2 | 16 | \(2\) |
| 3 | 31 | \(-3\) |
| 4 | 57 | \(5\) |
| 5 | 97 | \(-8\) |
| 6 | 162 | \(13\) |
| 7 | 257 | \(-20\) |
| 8 | 401 | \(29\) |

The tempting Fibonacci continuation already fails at \(b=7\). The \(b=9\) computation reached its deliberately imposed small-check limit and is not counted as completed.

### 8.2. Existing exact data through \(37\)

The following values were extracted from the existing definition-based columns, not freshly regenerated above \(18\):
\[
\mu(2^a,3^b).
\]

| \(a\backslash b\) | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | \(-1\) | 2 | \(-3\) | 4 | \(-5\) | 7 |
| 3 | 2 | \(-3\) | 5 | \(-8\) | 13 | \(-20\) |
| 4 | \(-3\) | 5 | \(-8\) | 13 | \(-22\) | 37 |
| 5 | 4 | \(-8\) | 13 | \(-18\) | 23 | \(-31\) |
| 6 | \(-5\) | 13 | \(-22\) | 23 | \(-4\) | \(-57\) |
| 7 | 7 | \(-20\) | 37 | \(-31\) | \(-57\) | 343 |
| 8 | \(-9\) | 29 | \(-60\) | 47 | 181 | \(-1016\) |

In particular, sign normalization by \((-1)^{a+b-1}\) does not make the general two-size array nonnegative.

### 8.3. Rational-function tests

Define
\[
F_{2,3}(x,y)=
\sum_{\substack{a,b\ge0\\a+b>0}}
\mu(2^a,3^b)x^ay^b,
\]
with constant coefficient zero.

There are 133 known coefficients, including that constant, in the triangle \(2a+3b\le37\).

I tested expressions
\[
F_{2,3}=\frac{P}{Q},\qquad Q(0,0)=1,
\]
with both \(P\) and \(Q\) supported in \(0\le i,j\le D\). Outside the permitted numerator support, \(QF=P\) gives a linear system for the nonconstant coefficients of \(Q\).

Exact elimination modulo \(1{,}000{,}000{,}007\) gave:

| \(D\) | Unknowns | Equations | Coefficient rank | Augmented rank |
|---:|---:|---:|---:|---:|
| 1 | 3 | 129 | 3 | 4 |
| 2 | 8 | 124 | 8 | 9 |
| 3 | 15 | 117 | 15 | 16 |
| 4 | 24 | 108 | 24 | 25 |
| 5 | 35 | 97 | 35 | 36 |
| 6 | 48 | 84 | 48 | 49 |

Full column rank together with the larger augmented rank excludes a rational solution over \(\mathbb Q\), not just over the finite field.

At \(D=7\), the ranks were both \(48\), with \(63\) unknowns. That test is inconclusive.

These calculations exclude small rational expressions of the specified form. They do **not** establish nonrationality.

For the section
\[
(-1)^{m+2}\mu(2^3,1^m),
\]
the existing table supplies 32 terms, \(0\le m\le31\). A modular recurrence fitted to the first 21 terms failed at every remaining index; the full finite-prefix linear complexity was 16. No rational, algebraic, or D-finite formula is inferred from this.

### 8.4. Observed dependence on \(d\)

For terminal partitions of mass at most \(37\), the maxima over partitions with **exactly** \(d\) distinct sizes were:

| \(d\) | Largest observed \(|\mu(z)|^{1/\ell(z)}\) | Largest observed \(|\mu(z)|^{1/|z|}\) |
|---:|---:|---:|
| 1 | 1.000000 | 1.000000 |
| 2 | 1.586987 | 1.205778 |
| 3 | 1.850244 | 1.260668 |
| 4 | 2.179861 | 1.260706 |
| 5 | 2.399077 | 1.278053 |
| 6 | 2.508711 | 1.269881 |
| 7 | 2.611905 | 1.230702 |

These are finite-range maxima, not estimates of limiting constants. The analytic family in §7 already forces a larger eventual mass-root lower bound than those observed through \(37\).

## 9. The exact remaining obstruction

### 9.1. Where the fixed-\(j\) proof loses uniformity

The decisive majorant in (5.3) is
\[
C^{-j}B_j(C+1)-1.
\]
For fixed \(C\), even its contribution from merging exactly one pair of exceptional parts is
\[
\binom j2\,C^{-1}(1+C^{-1})^{j-1}.
\tag{9.1}
\]
This is unbounded as \(j\to\infty\).

Thus the attempted line
\[
C^{-j}B_j(C+1)-1\le1
\qquad\text{for all }j
\tag{9.2}
\]
is false for every fixed \(C\).

This identifies the precise failure of the absolute-value survivor argument. Uniformity requires cancellation between candidates, or a different majorant.

### 9.2. Where a rationality argument would need more

The survivor recursion is exact, but its state contains unbounded exceptional offsets. The simultaneous two-size identity introduces new sizes.

The missing step is therefore a proof that these evolving states admit a finite reduction, or some other structure implying algebraicity or D-finiteness. Neither follows merely from a fixed number of initial sizes.

### 9.3. A concrete sufficient replacement for the failed ordering bound

Let
\[
\operatorname{ord}(z)=
\frac{\ell(z)!}{\prod_v m_v(z)!}.
\]
A useful unresolved statement is
\[
\boxed{
\exists K\ge1\quad
|\mu(z)|\le K^{\ell(z)}\operatorname{ord}(z)
\quad\text{for every terminal }z.
}
\tag{9.3}
\]

This allows an exponential loss over the ordering bound disproved in ANS-075.

It would imply the desired mass bound. Every ordering of a terminal partition of \(n\) is a composition of \(n\) into parts at least two. There are \(F_{n-1}\) such compositions. Since \(\ell(z)\le n/2\),
\[
|\mu(z)|
\le K^{n/2}F_{n-1}
\le(\varphi\sqrt K)^n.
\tag{9.4}
\]
Thus (9.3) would prove \(T_0(n)\le D^n\) with \(D=\varphi\sqrt K\).

For two-size partitions alone, the same type of estimate would give
\[
|\mu(r^a,s^b)|
\le K^{a+b}\binom{a+b}{a}
\le(2K)^{a+b}.
\]

**CONJECTURE/RESEARCH TARGET:** Equation (9.3) is a sufficient candidate estimate, not a theorem proved here.

As a numerical diagnostic, over all 120,769 existing values through \(37\),
\[
\max
\left(
\frac{|\mu(z)|}{\operatorname{ord}(z)}
\right)^{1/\ell(z)}
=1.2083823027\ldots,
\]
attained at
\[
z=(1^{21},2^8),\qquad
\mu(z)=-1{,}038{,}964{,}517,\qquad
\operatorname{ord}(z)=4{,}292{,}145.
\]
This finite check does not establish (9.3).

## 10. Prior work, artifacts, and limitations

The search record is bounded by the observed times **2026-12-06 20:19:07 JST** and **2026-12-06 20:29:00 JST**, both read using the prescribed clock command.

I read ANS-075 as requested and did not read `the private project state file`. External searches covered A369713, integer-partition refinement, multiset-partition Möbius functions, arXiv, the specified GitHub repository, and Left to Solve pull requests.

Relevant inspected sources were:

- the [Left to Solve A369713 page](https://lefttosolve.com/p/oeis-a369713);
- the [pointed-coarsening paper](https://arxiv.org/html/2611.18194v1);
- [Hersh–Kleinberg’s discussion of multiset-partition Möbius functions](https://plhersh.math.ncsu.edu/muquestions.pdf);
- the [registered sign-counterexample issue](https://github.com/the-omega-institute/trureturing/issues/31640);
- Left to Solve pull requests [81528](https://github.com/lefttosolve2/open-math-agents/pull/81528), [142845](https://github.com/lefttosolve2/open-math-agents/pull/142845), and [152491](https://github.com/lefttosolve2/open-math-agents/pull/152491).

Direct OEIS retrieval failed. The literature search is therefore incomplete, and no literature-first claim is made.

The work folder contains the independent enumeration and checking programs `exact.py`, `verify.py`, `analyze.py`, and `series_tests.py`, the fresh columns through \(18\), and JSON records of the verification, series tests, and numerical summaries.

The attempted larger fresh computation was blocked by
`nice: setpriority: Operation not permitted`.
Its priority guard aborted before enumeration began. Only the bounded small checks and analysis of existing tables were subsequently performed. No Lean process or outward write was used.

The unrestricted two-size exponential bound and the full mass-based exponential bound are the remaining mathematical gaps; the identities, fixed-exception bounds, pointed rational families, and obstructions above do not close them.