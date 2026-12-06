PROVED: The proposed cancellation and residue identities have an explicit infinite-dimensional kernel that leaves every \(\mu(2^a,3^b)\), \(a,b\ge3\), undetermined. The residue identity extends to a class of numerical semigroups with arbitrarily many generators. Any bound \(T_0(n)\le D^n\) necessarily has \(D\ge\sqrt2\).

## Executive summary

- **PROVED:** The two-generator residue identity is correct, but its transform is a noninjective specialization, not an invertible triangular change of basis.
- **PROVED:** An explicit eight-term perturbation, and all its multiples by \(z_2^i z_3^j\), preserve:
  1. every two-size cancellation identity;
  2. every coprime two-generator residue identity;
  3. every base-\(b\) identity, including those involving ones;
  4. all known values with at most two exceptional parts and all pointed residue formulas.
- **PROVED:** These perturbations permit arbitrary changes to the coefficients at \((2^a,3^b)\) for every \(a,b\ge3\). Thus those identities and explicit subclasses alone cannot imply the requested exponential bound.
- **PROVED:** The smallest affected \((2^a,3^b)\) after retaining the known two-exception values is \((2^3,3^3)\), of mass \(15\).
- **PROVED:** All joint floor statistics determine a partition explicitly. The known separate generating-function identities do not determine their joint distribution.
- **PROVED:** For pairwise coprime \(d_1,\ldots,d_h\ge2\), put \(L=\prod_i d_i\), \(g_i=L/d_i\). A descending closure operator on \(\langle g_1,\ldots,g_h\rangle\) gives
  \[
  \sum_\lambda\mu(\lambda)\prod_i x_i^{R_i(\lambda)}w^{T(\lambda)}
  =\sum_i x_i+w-\sum_i x_i^{d_i}.
  \]
  An exact packing criterion also extends.
- **PROVED:** The pointed family \((3,2\lambda)\) implies
  \[
  \limsup_{n\to\infty}T_0(n)^{1/n}\ge\sqrt2.
  \]
- **NUMERICAL:** Fresh definition-based calculations cover all \(5,603\) no-ones partitions of masses \(2\) through \(30\), plus two three-generator semigroups through mass \(60\). All checks reported below passed.
- **EXACT REMAINING GAP:** No unrestricted exponential upper bound is proved here, even for \((2^a,3^b)\). No full bivariate formula or growth rate is obtained. The obstruction proved here concerns the information supplied by the proposed identities; it is not a counterexample to the exponential conjecture.

## 1. Definitions and the two identities

Let \(P_n\) be the integer partitions of \(n\), ordered by merging parts. Write
\[
\mu(\lambda)=\mu_{P_{|\lambda|}}(\lambda,(|\lambda|)).
\]
Thus
\[
\mu((n))=1,\qquad
\sum_{\nu\succeq\lambda}\mu(\nu)=0
\quad\text{if }\lambda\ne(n).
\tag{1.1}
\]
Each distinct coarsening occurs once, regardless of the number of packings producing it.

All generating series below exclude the empty partition. Their completions use the grading \(\deg z_k=k\), so every homogeneous component is finite.

### 1.1 The closure pushforward

Suppose \(P\) is a finite poset with maximum \(1\), and \(f:P\to P\) is order preserving, idempotent, and satisfies \(f(x)\le x\). Put \(Q=f(P)\). For \(u\in Q\), define
\[
A(u)=\sum_{f(x)=u}\mu_P(x,1).
\]
For fixed \(u\),
\[
u\le f(x)\iff u\le x.
\]
Indeed, one direction follows from \(f(x)\le x\); the other follows by applying \(f\) and using \(f(u)=u\). Therefore
\[
\sum_{\substack{v\in Q\\v\ge u}}A(v)
=\mathbf1_{\{u=1\}}.
\]
Triangular inversion on \(Q\) gives
\[
A(u)=
\begin{cases}
0,&1\notin Q,\\
\mu_Q(u,1),&1\in Q.
\end{cases}
\tag{1.2}
\]

This proves the closure lemma used in ANS-086.

### 1.2 Two-generator normalization and packing

Let \(p,q\ge2\) be coprime. Define
\[
0\le r(k)<q,\quad pr(k)\equiv k\pmod q,
\]
\[
0\le s(k)<p,\quad qs(k)\equiv k\pmod p,
\qquad
t(k)=\frac{k-pr(k)-qs(k)}{pq}.
\]
Every nonnegative representation \(k=pi+qj\) has the form
\[
i=r(k)+qu,\qquad j=s(k)+pv,\qquad u,v\ge0,\quad u+v=t(k).
\tag{1.3}
\]
Consequently \(k\in\langle p,q\rangle\) exactly when \(t(k)\ge0\).

For a partition with parts in this semigroup, let
\[
R=\sum r(\lambda_i),\quad S=\sum s(\lambda_i),\quad T=\sum t(\lambda_i),
\]
and put
\[
f(\lambda)=(p^R,q^S,(pq)^T).
\]
This is descending and idempotent. Under a merge, the residue sums produce carries
\[
r(k)+r(l)=r(k+l)+q\epsilon,\qquad
s(k)+s(l)=s(k+l)+p\delta,
\]
where \(\epsilon,\delta\in\{0,1\}\). Hence
\[
t(k+l)=t(k)+t(l)+\epsilon+\delta.
\]
The normalized merge replaces \(q\) copies of \(p\), or \(p\) copies of \(q\), by a \(pq\). Thus \(f\) preserves order.

Applying (1.2) gives
\[
\boxed{
\sum_{\lambda_i\in\langle p,q\rangle\setminus\{0\}}
\mu(\lambda)x^{R(\lambda)}y^{S(\lambda)}w^{T(\lambda)}
=x+y+w-x^q-y^p.
}
\tag{1.4}
\]
At mass \(pq\), the fixed-point poset consists of
\((p^q),(q^p),(pq)\), explaining the last three terms.

For \(|\lambda|=pa+qb\), the packing criterion is
\[
\boxed{
(p^a,q^b)\preceq\lambda
\iff
\lambda_i\in\langle p,q\rangle,\quad R(\lambda)\le a,\quad S(\lambda)\le b.
}
\tag{1.5}
\]
For sufficiency, the weight equality forces
\[
a-R=qU,\qquad b-S=pV,\qquad U,V\ge0,\quad U+V=T.
\]
Distribute \(U\) among the bin capacities \(t(\lambda_i)\); their possible sums fill every integer from \(0\) to \(T\). Equation (1.3) then supplies the required packing.

For arbitrary distinct positive sizes, dividing by their gcd preserves the entire upper interval. If the reduced pair is \((1,q)\), the corresponding identity is instead
\[
\sum_\lambda\mu(\lambda)
u^{\sum_i(\lambda_i\bmod q)}
v^{\sum_i\lfloor\lambda_i/q\rfloor}
=u+v-u^q.
\tag{1.6}
\]
It follows by the same carry argument, using normalization into ones and \(q\)'s.

### 1.3 Two-size cancellation

For distinct positive \(r,s\) and \(a,b\ge1\),
\[
\boxed{
\sum_{t=0}^{\min(a,b)}
\mu(r^{a-t},s^{b-t},(r+s)^t)=0.
}
\tag{1.7}
\]

Here is the essential argument, including arithmetic collisions. Assume \(r<s\), and set \(g=\gcd(r,s)\). If one packing into fixed bins has at most one \(r\) in each bin, any other packing has
\[
u_i'-u_i=(s/g)h_i.
\]
Since \(s/g\ge2\), \(u_i\in\{0,1\}\), and \(u_i'\ge0\), every \(h_i\ge0\). Equality of the total number of \(r\)'s forces every \(h_i=0\). The \(s\)-counts are then also unchanged.

When \(a,b\ge2\), let \(A\) perform one \(r+r\) merge and \(B\) one \(s+s\) merge. A target above both admits both disjoint pairs in one packing: otherwise a packing with at most one \(r\) per bin would contradict the uniqueness just proved. Thus
\[
U(A)\cap U(B)=U(C),
\]
where \(C\) performs both merges. Inclusion–exclusion and (1.1) show that the total Möbius sum over targets avoiding both merges is zero.

Those targets are exactly
\[
(r^{a-t},s^{b-t},(r+s)^t).
\]
When one multiplicity equals one, subtract only the available monochromatic-merge upper set. When both equal one, the identity is \(-1+1=0\). This proves (1.7).

## 2. Why the residue transform has no inverse

Introduce
\[
F_{p,q}(\mathbf z)
=\sum_{\lambda_i\in\langle p,q\rangle\setminus\{0\}}
\mu(\lambda)\prod_i z_{\lambda_i}.
\]
The residue transform is the ring homomorphism
\[
\Phi_{p,q}(z_k)=x^{r(k)}y^{s(k)}w^{t(k)}.
\tag{2.1}
\]
It is surjective because \(z_p,z_q,z_{pq}\) map to \(x,y,w\).

Its kernel is the closed homogeneous ideal
\[
\boxed{
\ker\Phi_{p,q}
=
\overline{\left(
z_k-z_p^{r(k)}z_q^{s(k)}z_{pq}^{t(k)}
:\ k\notin\{p,q,pq\}
\right)}.
}
\tag{2.2}
\]
To prove this, replace every noncanonical variable in each monomial by its canonical monomial. Successive replacements express the difference as a sum of multiples of the displayed generators. The remaining series involves only \(z_p,z_q,z_{pq}\), on which \(\Phi_{p,q}\) is injective.

Thus (1.4) says precisely
\[
F_{p,q}
-\bigl(z_p+z_q+z_{pq}-z_p^q-z_q^p\bigr)
\in\ker\Phi_{p,q}.
\tag{2.3}
\]
It does not specify the kernel component.

For \((p,q)=(2,3)\), the first loss of information occurs at mass \(4\):
\[
\Phi_{2,3}(z_4-z_2^2)=0.
\]
At mass \(6\), the coefficient of \(x^3\) is
\[
\mu(2^3)+\mu(2,4)=0-1=-1.
\]
Reading that coefficient as \(\mu(2^3)\) would therefore be wrong.

For every coprime \(p,q\ge2\),
\[
\Phi_{p,q}(z_{p+q}-z_pz_q)=0.
\tag{2.4}
\]
This already identifies a two-size term with a mixed-merge term. The next section shows that adding all the cancellation identities does not repair this loss.

## 3. An explicit kernel preserving both approaches

### 3.1 The mass-\(15\) witness

Define a finitely supported perturbation \(\Delta\) by the following table. The last column contains freshly computed actual Möbius values; the perturbation itself is defined by the middle column.

| Index | Partition \(\lambda_i\) | \(\Delta(\lambda_i)\) | Actual \(\mu(\lambda_i)\) |
|---:|---|---:|---:|
| 1 | \((1^9,2^3)\) | \(-1\) | \(-67\) |
| 2 | \((1^8,2^2,3)\) | \(+1\) | \(124\) |
| 3 | \((1^7,2^2,4)\) | \(+1\) | \(-63\) |
| 4 | \((1^6,2^2,5)\) | \(-1\) | \(34\) |
| 5 | \((1^3,2^6)\) | \(+1\) | \(17\) |
| 6 | \((1^3,2^4,4)\) | \(-1\) | \(-44\) |
| 7 | \((2^3,3^3)\) | \(-1\) | \(-3\) |
| 8 | \((2^2,3^2,5)\) | \(+1\) | \(6\) |

Let
\[
D(\mathbf z)=\sum_{i=1}^8\Delta(\lambda_i)z_{\lambda_i},
\qquad
z_\lambda=\prod_jz_{\lambda_j}.
\tag{3.1}
\]

**Theorem.** Replacing \(\mu\) by \(\mu+c\Delta\), for arbitrary \(c\), preserves:

- every identity (1.7), for all distinct positive \(r,s\);
- every identity (1.4), for all coprime \(p,q\ge2\);
- every identity (1.6), for all bases \(q\ge2\);
- every explicitly known value with at most two exceptional parts;
- every pointed formula based on exactly one part nondivisible by some modulus.

**Proof for the residue identities.** The first six partitions contain ones, so they belong to none of the semigroups in (1.4). Each of the last two contains both \(2\) and \(3\). A semigroup generated by two integers at least \(2\) contains both only when its generators are \(2,3\).

For this pair, both partitions have \((R,S,T)=(3,3,0)\), and their perturbations cancel.

For the base identities, the following are the groups of indices with equal statistics. Every displayed group has perturbation sum zero:

| Base | Groups |
|---:|---|
| \(2\) | \(\{1,2\},\ \{3,4\},\ \{5,6,7,8\}\) |
| \(3\) | \(\{1,5\},\ \{2,3,4,6\},\ \{7,8\}\) |
| \(4\) | \(\{1,2,5,7\},\ \{3,4,6,8\}\) |
| \(5\) | \(\{1,2,3,5,6,7\},\ \{4,8\}\) |
| \(q\ge6\) | \(\{1,2,3,4,5,6,7,8\}\) |

For \(q\ge6\), all parts are smaller than the base, so every support element has statistics \((15,0)\). This proves preservation of all residue identities.

**Proof for cancellation.** Only three cancellation rows meet the support:

| \((r,s;a,b)\) | Support indices |
|---|---|
| \((1,2;9,3)\) | \(1,2\) |
| \((1,2;3,6)\) | \(5,7\) |
| \((2,3;3,3)\) | \(7,8\) |

Their perturbation sums are zero. The other support elements cannot have the required size set contained in \(\{r,s,r+s\}\). This proves preservation of (1.7).

Every support partition has at least three parts outside any one repeated size. None has exactly one part nondivisible by any modulus: the first six contain at least three ones, and this is checked directly for the last two. Hence none of the stated explicit formulas is changed. \(\square\)

The particularly relevant cancellation is
\[
\mu(2^3,3^3)+\mu(2^2,3^2,5)+\mu(2,3,5^2)+\mu(5^3)=0,
\]
whose actual values are
\[
-3+6-3+0=0.
\tag{3.2}
\]
The perturbation changes the first two values by opposite amounts.

### 3.2 The obstruction persists for every \(a,b\ge3\)

For \(a,b\ge3\), define
\[
D_{a,b}=z_2^{a-3}z_3^{b-3}D.
\tag{3.3}
\]
Thus every support partition in the table receives \(a-3\) additional twos and \(b-3\) additional threes.

**Theorem.** Every \(D_{a,b}\) preserves all the identities and explicit subclasses listed above.

For residue identities, this follows from multiplicativity of the specializations and the previous theorem.

For cancellation, the only nonzero support contributions occur in these three rows:

| Cancellation row | Cancelling support indices |
|---|---|
| \((1,2;\ b+6,\ a+b-3)\) | \(1,2\) |
| \((1,2;\ b,\ a+b)\) | \(5,7\) |
| \((2,3;\ a,b)\) | \(7,8\) |

This follows by counting how many \(1+2\) or \(2+3\) merges produced each support element. The terms containing both ones and a \(4\) or \(5\), together with twos, cannot occur in another two-size cancellation row.

Adding parts cannot decrease the number of parts outside a fixed repeated size, or decrease the number nondivisible by a fixed modulus. Therefore the exclusion from the known explicit subclasses also persists. \(\square\)

Consequently, for arbitrary coefficients \(c_{a,b}\),
\[
F'(\mathbf z)
=
F(\mathbf z)+
\sum_{a,b\ge3}c_{a,b}D_{a,b}(\mathbf z)
\tag{3.4}
\]
satisfies all these same identities. Its coefficient at \((2^a,3^b)\) is
\[
\boxed{
[z_2^az_3^b]F'=\mu(2^a,3^b)-c_{a,b}.
}
\tag{3.5}
\]
These coefficients can therefore be prescribed independently.

For example, they can be prescribed to grow faster than every exponential. This proves that the listed identities, even together with the stated explicit subclasses, do not logically imply an exponential bound.

The perturbed arrays are **not** alternative Möbius functions: they need not satisfy the full recurrence (1.1). The result identifies exactly which information the proposed combination fails to supply.

### 3.3 Minimality

There are three different minimality statements:

1. **Unrefined residue transform:** noninjectivity first occurs at mass \(4\), through \(z_4-z_2^2\).
2. **Adding length:** the first collision is at mass \(7\):
   \[
   (2,5),\ (3,4)
   \]
   have the same \((R,S,T,\ell)=(2,1,0,2)\).
3. **The target family after retaining known two-exception values:** mass \(15\) is minimal. If \(a,b\ge1\) and \(2a+3b<15\), then \(\min(a,b)\le2\), so \(\mu(2^a,3^b)\) is among the retained explicit values. The witness above changes the first remaining target, \((2^3,3^3)\).

## 4. Enough statistics recover partitions, but the marginal identities do not

For a partition \(\lambda\vdash n\), define
\[
Q_b(\lambda)=\sum_i\left\lfloor\frac{\lambda_i}{b}\right\rfloor,
\qquad
N_b(\lambda)=\#\{i:\lambda_i\ge b\}.
\]
Then
\[
Q_b=\sum_{j\ge1}N_{jb}.
\]
Let \(\mu_{\mathrm{arith}}\) denote the ordinary number-theoretic Möbius function. Finite divisibility inversion gives
\[
\boxed{
N_b=\sum_{j\ge1}\mu_{\mathrm{arith}}(j)Q_{jb}.
}
\tag{4.1}
\]
Indeed, after substitution, the coefficient of \(N_{kb}\) is
\(\sum_{j\mid k}\mu_{\mathrm{arith}}(j)\), which is \(1\) for \(k=1\) and \(0\) otherwise.

The multiplicities are consequently
\[
\boxed{m_b=N_b-N_{b+1}.}
\tag{4.2}
\]
For no-ones partitions, \(b\ge2\) recovers all parts. Thus the joint vector
\[
(Q_2,\ldots,Q_n)
\]
is injective on no-ones partitions of mass \(n\).

However, (1.6) gives only separate sums for each \(Q_b\), since
\[
\sum_i(\lambda_i\bmod b)=n-bQ_b.
\]
It does not provide their joint distribution. The perturbation in §3 is an explicit nonzero array invisible to every one of those separate distributions.

Nor can an extra marking simply be inserted while retaining the old polynomial right-hand side. Marking length by \(h\), the mass-\(4\) contribution to the \((2,3)\) residue fiber \(x^2\) is
\[
h\mu(4)+h^2\mu(2,2)=h-h^2,
\]
which is not zero.

Therefore:

- sufficient joint statistics exist, with explicit reconstruction;
- the known polynomial identities do not determine the joint generating series;
- no coefficient bound for an inverse follows from them.

## 5. Extension to arbitrarily many semigroup generators

The following extends the actual closure construction, rather than merely its notation.

**Theorem.** Let \(h\ge2\), and let \(d_1,\ldots,d_h\ge2\) be pairwise coprime. Put
\[
L=\prod_{i=1}^h d_i,\qquad g_i=L/d_i,\qquad
\mathcal S=\langle g_1,\ldots,g_h\rangle.
\]
For every integer \(k\), define
\[
0\le r_i(k)<d_i,\qquad g_i r_i(k)\equiv k\pmod{d_i},
\]
and
\[
t(k)=\frac{k-\sum_i g_ir_i(k)}L.
\tag{5.1}
\]
Then:

1. \(k\in\mathcal S\) exactly when \(t(k)\ge0\).
2. With \(R_i(\lambda)=\sum_jr_i(\lambda_j)\) and \(T(\lambda)=\sum_jt(\lambda_j)\),
   \[
   f(\lambda)=\bigl(g_1^{R_1},\ldots,g_h^{R_h},L^T\bigr)
   \]
   is a descending closure operator.
3. With \(\deg x_i=g_i,\deg w=L\),
   \[
   \boxed{
   \sum_{\lambda_j\in\mathcal S\setminus\{0\}}
   \mu(\lambda)\prod_i x_i^{R_i(\lambda)}w^{T(\lambda)}
   =\sum_i x_i+w-\sum_i x_i^{d_i}.
   }
   \tag{5.2}
   \]
4. If \(|\lambda|=\sum_i g_i a_i\), then
   \[
   \boxed{
   (g_1^{a_1},\ldots,g_h^{a_h})\preceq\lambda
   \iff
   \lambda_j\in\mathcal S,\quad R_i(\lambda)\le a_i\ \text{for every }i.
   }
   \tag{5.3}
   \]

**Proof.** The numerator in (5.1) is divisible by each \(d_i\), hence by \(L\).

If \(k=\sum_i g_i c_i\), reduction modulo \(d_i\) gives
\[
c_i=r_i(k)+d_i u_i,\qquad u_i\ge0.
\]
Substitution yields
\[
\sum_i u_i=t(k).
\tag{5.4}
\]
Conversely, if \(t(k)\ge0\), distribute it among nonnegative \(u_i\)'s and obtain a representation. This proves the first assertion.

Under a merge,
\[
r_i(k)+r_i(l)=r_i(k+l)+d_i\epsilon_i,
\qquad \epsilon_i\in\{0,1\},
\]
so
\[
t(k+l)=t(k)+t(l)+\sum_i\epsilon_i.
\]
Each carry merges \(d_i\) copies of \(g_i\) into \(L\). This proves monotonicity. Descendingness and idempotence follow directly from the representation.

The fixed parts are \(g_1,\ldots,g_h,L\). The one-part maximum is fixed only at these masses. At mass \(g_i\), the fixed-point poset contains only \((g_i)\): reduction modulo \(d_i\) forces at least one \(g_i\), already exhausting the mass.

At mass \(L\), any generator-only partition satisfies \(d_i\mid a_i\) for every \(i\), and
\[
\sum_i a_i/d_i=1.
\]
Thus the fixed-point poset consists precisely of
\[
(g_1^{d_1}),\ldots,(g_h^{d_h}),(L).
\]
Its upper Möbius values are \(-1,\ldots,-1,1\). Equation (1.2) proves (5.2).

Finally, necessity in (5.3) follows bin by bin. Conversely, congruences and the mass equality give
\[
a_i-R_i=d_iU_i,\qquad U_i\ge0,\qquad \sum_iU_i=T.
\]
Distribute \(T\) tokens, with color totals \(U_i\), among bins with capacities \(t(\lambda_j)\). Equation (5.4) supplies each bin’s representation. \(\square\)

For example, \(\mathcal S=\langle6,10,15\rangle\) gives
\[
\sum_\lambda\mu(\lambda)x^{R_6}y^{R_{10}}z^{R_{15}}w^T
=x+y+z+w-x^5-y^3-z^2.
\tag{5.5}
\]
The coefficient \(-1\) of \(x^5\) is a fiber sum, not \(\mu(6^5)\), which is zero.

This theorem covers numerical semigroups with arbitrarily many minimal generators. It is not a theorem for every numerical semigroup.

A naive normalization into only the generators already fails for \(\langle3,4,5\rangle\) at mass \(8\). Both \((3,5)\) and \((4,4)\) must be fixed, while their only common coarsening is \((8)\). Monotonicity therefore forces \((8)\) to be fixed too. Adding further fixed parts may help, but requires an additional construction.

## 6. An unconditional necessary base: \(D\ge\sqrt2\)

**Theorem.**
\[
\boxed{
\limsup_{n\to\infty}T_0(n)^{1/n}\ge\sqrt2.
}
\tag{6.1}
\]

For a partition \(\lambda\vdash m\), let
\[
z_\lambda=(3,2\lambda_1,\ldots,2\lambda_\ell).
\]
Exactly one part is odd. The pointed formula gives
\[
\mu(z_\lambda)=(-1)^\ell
\frac{\ell!}{\prod_jm_j(\lambda)!}.
\tag{6.2}
\]

For completeness, the formula follows directly from (1.1). In any coarsening there is one marked odd bin, of size \(3+w\). Consider a coarsening together with an ordering of its unmarked bins. If \(w>0\), split the marked bin into \(3\) and \(w\), appending \(w\) to the ordered unmarked list. If \(w=0\), absorb the last unmarked bin into the marked bin. These operations are inverse, preserve coarsening of the original partition, and reverse the sign. The upper sum of the proposed values is therefore zero except at the top, proving (6.2).

Summing their absolute values counts compositions of \(m\):
\[
\sum_{\lambda\vdash m}|\mu(z_\lambda)|=2^{m-1}.
\]
There are \(p(m)\) summands, all of mass \(2m+3\), so
\[
\boxed{
T_0(2m+3)\ge\frac{2^{m-1}}{p(m)}.
}
\tag{6.3}
\]

An elementary subexponential estimate suffices. Taking \(t=e^{-1/\sqrt m}\),
\[
p(m)t^m\le\prod_{j\ge1}(1-t^j)^{-1},
\]
and
\[
\log\prod_{j\ge1}(1-t^j)^{-1}
=\sum_{r\ge1}\frac1{r(e^{r/\sqrt m}-1)}
\le\sqrt m\sum_{r\ge1}\frac1{r^2}
\le2\sqrt m.
\]
Hence \(p(m)\le e^{3\sqrt m}\). Taking \((2m+3)\)-rd roots in (6.3) proves (6.1).

This is a deduction from the existing pointed mechanism, not a claim of a new pointed formula.

## 7. The additional estimate that would close the problem

For the two-size family, (1.7) shows that the exact missing estimate is
\[
\boxed{
\left|
\sum_{t=1}^{\min(a,b)}
\mu(p^{a-t},q^{b-t},(p+q)^t)
\right|
\le C^{a+b}
}
\tag{7.1}
\]
with an absolute \(C\). A mass-based version replaces the right side by \(C^{pa+qb}\).

Equation (7.1) is equivalent to the desired two-size bound, not a proof of it. It identifies the signed sum needing control. Section 3 proves that the residue identities do not supply that control.

A single concrete, stronger statement sufficient for the whole problem is:

> **CONJECTURAL additional lemma.** There exists an absolute \(A\ge1\) such that every no-ones partition satisfies
> \[
> |\mu(\lambda)|\le A^{\ell(\lambda)}
> \frac{\ell(\lambda)!}{\prod_jm_j(\lambda)!}.
> \tag{7.2}
> \]

Its sufficiency has an explicit sharp composition majorant. Put
\[
R=\frac{1+\sqrt{1+4A}}2.
\]
The sum of the right side of (7.2) over no-ones partitions of mass \(n\) counts ordered compositions with parts at least two, weighted by \(A\) per part. Its generating function is
\[
\frac1{1-A(t^2+t^3+\cdots)}
=\frac{1-t}{1-t-At^2}.
\]
The coefficients satisfy
\[
c_0=1,\quad c_1=0,\quad c_n=c_{n-1}+Ac_{n-2},
\]
so induction gives \(c_n\le R^n\). Thus
\[
T_0(n)\le R^n.
\tag{7.3}
\]

Dilation by two preserves upper intervals, giving
\[
S(k)\le p(k)T_0(2k)\le(2R^2)^k.
\tag{7.4}
\]
For two-size partitions, (7.2) also gives
\[
|\mu(p^a,q^b)|
\le A^{a+b}\binom{a+b}{a}
\le(2A)^{a+b}.
\]

The missing lemma is (7.2), or a weaker cancellation estimate sufficient for (7.1) and its general-partition analogue. Neither is proved here.

## 8. Exact computations and reproducibility

All values were computed from (1.1). The principal program generates distinct binary-merge children, takes their transitive upper-set union, and counts each resulting partition once. No existing computation program was imported.

| Check | Range | Cases | Failures |
|---|---|---:|---:|
| Complete no-ones Möbius columns | \(2\le n\le30\) | 5,603 values | 0 |
| Independent bin packing versus merge reachability | All ordered no-ones pairs, \(2\le n\le16\) | 7,374 | 0 |
| Two-generator residue fiber sums | All coprime \(2\le p<q\le n\le30\) | 1,570 fibers | 0 |
| Two-size cancellation | All \(2\le r<s\), \(a,b\ge1\), \(ra+sb\le30\) | 868 | 0 |
| Two-generator packing criterion | All coprime two-size bottoms of mass at most \(30\), against every no-ones target of that mass | 208,264 | 0 |
| Joint-statistic reconstruction | All computed no-ones partitions | 5,603 | 0 |
| Pointed formula (6.2) | Every \(\lambda\vdash m\), \(1\le m\le13\) | 372 | 0 |
| Independent direct-packing column | All partitions of \(15\) | 176 values; 13,692 order tests | 0 |
| Generalized kernel \(D_{a,b}\) | \(3\le a,b\le8\) | 36 instances; 5,095 cancellation rows; 432 residue fibers | 0 |
| Three-generator transform | \(\langle6,10,15\rangle\), mass at most \(60\) | 1,429 values; 99 fibers | 0 |
| Three-generator packing criterion | Same range | 3,985 | 0 |
| Three-generator transform | \(\langle6,14,21\rangle\), mass at most \(60\) | 597 values; 53 fibers | 0 |
| Three-generator packing criterion | Same range | 1,035 | 0 |

The kernel-family residue tests used \(1\le p<q\le6\), with \(p\le5\), and coprime pairs. The proof in §3 covers all larger parameters.

Selected actual two-size values are:

| \(a\backslash b\) | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|
| 3 | \(-3\) | \(5\) | \(-8\) | \(13\) |
| 4 | \(5\) | \(-8\) | \(13\) | \(-22\) |
| 5 | \(-8\) | \(13\) | \(-18\) | \(23\) |
| 6 | \(13\) | \(-22\) | \(23\) | \(-4\) |

Selected no-ones maxima are
\[
T_0(15)=6,\quad T_0(20)=35,\quad
T_0(25)=195,\quad T_0(30)=899.
\]
These are finite computations, not growth-rate estimates.

The working folder contains:

- `exact.py`, `exact.json`, `exact.log`;
- `rank_probe.py`, `rank_probe.log`, `full_rank.py`, `full_rank.log`;
- `kernel_check.py`, `kernel_check.json`, `kernel_check.log`;
- `kernel_family.py`, `kernel_family.json`;
- `more_checks.py`, `more_checks.json`, `more_checks.log`;
- `final_checks.py`, `final_checks.json`, `final_checks.log`;
- `witness_direct.py`, `witness_direct.json`.

The initial `nice -n 15` commands reported `setpriority: Operation not permitted` but executed. Subsequent commands ran without `nice`, as authorized by the request. No Lean process or outward write was performed.

## 9. Source audit and prior-work search

The relevant source claims have these dispositions:

| Source and location | Verdict |
|---|---|
| ANS-086, lines 45–73, closure pushforward | **CORRECT.** Reproved in §1.1. |
| ANS-086, lines 101–143, representations and packing criterion | **CORRECT.** Reproved in §1.2 and generalized in §5. |
| ANS-086, lines 149–208, closure operator and polynomial transform | **CORRECT.** The coefficients are fiber sums. |
| ANS-086, lines 233–246, recurrence introducing extra sizes | **CORRECT.** It does not close the two-size family. |
| ANS-081, lines 51–132, two-size cancellation | **CORRECT.** Reproved in §1.3. |
| ANS-081, lines 425–467, pointed rational subclasses | **CORRECT within their stated hypotheses.** The perturbations in §3 do not alter any of these values. |
| Proposed inference that combining the transforms yields an invertible coefficient system | **WRONG.** Equations (3.3)–(3.5) give an explicit infinite kernel. |
| Proposed exponential upper bound | **GAP.** The necessary additional cancellation estimate remains unproved. |

The literature search began at **2026-12-06 20:58:05 JST**; final verification was recorded at **2026-12-06 21:05:09 JST**, both read using the prescribed clock command.

I searched for A369713 and Möbius growth bounds, arXiv:2611.18194, the trureturing issue, and Left to Solve pull requests. The [pointed-coarsening paper](https://arxiv.org/html/2611.18194v1) and the [Left to Solve problem page](https://lefttosolve.com/p/oeis-a369713) were accessible. The paper supplies the prior pointed mechanism; the problem page still separates the prime-power and multiple-prime hypotheses. Direct retrieval of OEIS A369713, trureturing issue 31640, and the attempted GitHub pull-request listing failed.

This search does not establish worldwide novelty. The results above establish a specific obstruction to the proposed inversion, a many-generator extension, and a necessary exponential base. They do not establish the requested exponential upper bound.