PROVED: For all distinct positive integers \(r,s\) and every \(j\ge0\), \(\mu((r^2,s^{2j}),(2r+2js))=1-2F_{j+1}\) and \(\mu((r^2,s^{2j+1}),(2r+(2j+1)s))=F_{j+3}-1\), where \(F_0=0,F_1=1\).

- **PROVED:** More generally, every value \(\mu((p,q,s^m),(p+q+ms))\), with \(p,q\ne s\), has an explicit rational generating function given below. Uniformly in \(p,q,s\), its absolute value is at most \(5\varphi^{m/2}\), where \(\varphi=(1+\sqrt5)/2\).
- **PROVED:** This solves the terminal families \((2^2,3^b)\), \((2^a,3^2)\), \((1,3,2^a)\), and \((1,2,3^b)\), including arbitrarily large multiplicities.
- **PROVED:** The proposed terminal ordering bound is false: \(|\mu((3^2,2^{22}),(50))|=287>\binom{24}{2}=276\).
- **PROVED:** Its one-one refinement fails already at \((1,3,2^{17})\): \(176>342/2=171\).
- **PROVED:** A uniform exponential bound on terminal values **alone**, even restricted to partitions without ones, is equivalent to \(S(k)\le C^k\). Explicitly, \(B_k\le S(k)\le p(k)T_0(2k)\), where \(T_0(n)\) is the largest absolute top value on partitions without ones.
- **PROVED:** The merge corrections satisfy a finite, exact matrix recursion. Its mass-preserving part is the strict refinement zeta matrix; cancelling that part requires ordinary Möbius inversion and already includes the terminal problem.
- **PROVED:** Two explicit survivor identities hold for arbitrary \((2^a,3^b)\), but they do not close within the two-size family.
- **NUMERICAL:** Fresh definition-based computations completed every partition through \(k=37\), totaling 120,769 values. All agree with the previous complete tables.
- **NUMERICAL:** The general three-parameter formula passed all 11,651 parameter cases of total size at most 32. Additional exhaustive identity checks through size 20 had no failures.
- **NUMERICAL:** Through \(37\), the largest observed \(B_k^{1/k}\) is \(1.719419\), attained at \(37\). Existing tables give \(T_{45}=3,826,872\), with \(T_{45}^{1/45}=1.400507\).
- **EXACT REMAINING GAP:** No uniform exponential bound is proved for arbitrary terminal partitions, or for \((2^a,3^b)\) with both multiplicities unbounded. Consequently, \(B_k\le D^k\) and \(S(k)\le C^k\) remain open here.
- **COMPUTATIONAL LIMITATION:** Priority changes requested by `nice -n 15` were denied, although the launched programs continued. Once this was noticed, the long run was interrupted during size 38. Subsequent verification was limited to short checks and reading completed tables.

**1. Notation**

Let \(P_k\) be the integer partitions of \(k\), ordered by coarsening, and put
\[
\mu_k(x)=\mu_{P_k}(x,(k)),\qquad
S(k)=\sum_{x\vdash k}|\mu_k(x)|.
\]
Repeated parts are written exponentially: \(r^a\) means \(a\) copies of \(r\).

For a core \(y\), all of whose parts are at least two, write
\[
f_k(y)=\mu_k(y\cup1^{k-|y|}).
\]
Let
\[
T_k=\max_{\substack{x\vdash k\\m_1(x)\le1}}|\mu_k(x)|,\qquad
T_0(k)=\max_{\substack{x\vdash k\\m_1(x)=0}}|\mu_k(x)|.
\]
Here \(T_0(k)\) is used for \(k\ge2\).

The merge correction \(M_k(y)\), the walk coefficients \(W_k\), and \(B_k\) have the meanings in the request. All proofs below are paper proofs, not Lean formalizations.

**2. An exact formula for two exceptional parts**

Define, for positive integers \(p,q,s\) with \(p,q\ne s\),
\[
f_s(p,q;m)=\mu((p,q,s^m),(p+q+ms)).
\]

The condition \(p,q\ne s\) is essential. No lower bound such as \(p,q>s\) is required.

**Theorem 2.1.** If \(p\not\equiv q\pmod s\), then
\[
\boxed{f_s(p,q;m)=(-1)^{m+1}(m+1).}
\tag{2.1}
\]
If \(p\equiv q\pmod s\), put \(d=|p-q|/s\). Then
\[
\boxed{f_s(p,q;m)=(-1)^{m+1}u_d(m),}
\tag{2.2}
\]
where \(U_d(t)=\sum_{m\ge0}u_d(m)t^m\) is
\[
\boxed{
U_0(t)=\frac{1-t^2+t^3}{(1-t)(1-t^2-t^4)}
}
\tag{2.3}
\]
and, for \(d\ge1\),
\[
\boxed{
U_d(t)=\frac1{(1-t)^2}
+\frac{t^{d+3}}{(1-t)^2(1-t^2-t^4)}.
}
\tag{2.4}
\]
In particular,
\[
U_1(t)=\frac{1+t}{(1-t)(1-t^2-t^4)}.
\tag{2.5}
\]

*Proof.*

We first establish the cancellation that makes the recurrence close.

**Step 1: one exceptional part.** For positive \(r\ne s\),
\[
\mu((r,s^n),(r+ns))=(-1)^n.
\tag{2.6}
\]
For \(n=0,1\), this is immediate. For \(n\ge2\), apply the A-trick with
\[
A=(r,2s,s^{n-2}).
\]
In a survivor, any block made only of \(s\)-parts must be a singleton \(s\), and the block containing \(r\) may contain at most one \(s\). Otherwise the element is above \(A\).

Moreover, an \(r\)-containing block cannot equal \(s\), since \(r+ts=s\), with \(t\ge0\), would force \(r=s\). Thus the only strict survivor is
\[
(r+s,s^{n-1}).
\]
Since \(r+s\ne s\), induction proves (2.6).

**Step 2: classify the survivors with two exceptional parts.** Suppose \(m\ge2\), and apply the A-trick to
\[
x=(p,q,s^m),\qquad A=(p,q,2s,s^{m-2}).
\]
The element \(A\) is strictly between \(x\) and the top.

In any survivor grouping:

- a block containing neither exceptional part is a singleton \(s\);
- a block containing exceptional parts contains at most one additional \(s\).

Consequently, every strict survivor is one of
\[
\begin{aligned}
&(p+s,q,s^{m-1}),\\
&(p,q+s,s^{m-1}),\\
&(p+s,q+s,s^{m-2}),\\
&(p+q,s^m),\\
&(p+q+s,s^{m-1}).
\end{aligned}
\tag{2.7}
\]
The first two coincide precisely when \(p=q\).

Here are the exact membership tests.

For either single bump, \(A\) does not refine the resulting partition. For the double bump, the usual assignment of \(p,q\) leaves only one \(s\) of slack in each exceptional block. An alternative assignment can accommodate the \(2s\)-part exactly when
\[
|p-q|=s.
\]
Indeed, assuming \(p>q\), the alternative assignment requires both
\[
p\le q+s,\qquad q+2s\le p+s,
\]
with the differences filled by \(s\)-parts. These force \(p-q=s\), and then the assignment exists.

There is no omitted assignment involving an ordinary \(s\)-block. A single exceptional part cannot fill such a block because \(p,q\ne s\). Both can fill it only when \(p+q=s\); in that case the two remaining exceptional-sized bins have nonzero residues modulo \(s\), so they cannot be filled by \(s\)-parts and the \(2s\)-part.

If \(p+q\ne s\), both merged shapes in (2.7) survive. Their contributions cancel by (2.6):
\[
\mu((p+q,s^m),\mathrm{top})
+
\mu((p+q+s,s^{m-1}),\mathrm{top})
=(-1)^m+(-1)^{m-1}=0.
\tag{2.8}
\]

The exceptional case \(p+q=s\) must be treated separately. The first merged shape is \(s^{m+1}\), whose top Möbius value is zero because \(m+1\ge3\). The second merged shape is \((2s,s^{m-1})\), and it is above \(A\): merge \(p,q\) into one of its \(s\)-parts. Thus the merged contribution is again zero.

This proves the recurrence
\[
\begin{aligned}
f_s(p,q;m)
={}&-f_s(p+s,q;m-1)\\
&-[p\ne q]f_s(p,q+s;m-1)\\
&-[|p-q|\ne s]f_s(p+s,q+s;m-2).
\end{aligned}
\tag{2.9}
\]

**Step 3: initial values.** At \(m=0\), the lower partition has two parts, so its value is \(-1\). At \(m=1\), there are two distinct binary coarsenings if \(p=q\), and three if \(p\ne q\). Hence
\[
f_s(p,q;0)=-1,\qquad
f_s(p,q;1)=
\begin{cases}
1,&p=q,\\
2,&p\ne q.
\end{cases}
\tag{2.10}
\]

**Step 4: solve the recurrence.** If \(p\not\equiv q\pmod s\), this remains true after every bump. Equality and a gap of \(s\) never occur. Substitution in (2.9), followed by induction on \(m\), gives (2.1).

In the congruent case, normalize the sign by
\[
u_d(m)=(-1)^{m+1}f_s(p,q;m).
\]
Equations (2.9)–(2.10) become
\[
u_d(m)=u_{d+1}(m-1)+[d\ge1]u_{d-1}(m-1)
-[d\ne1]u_d(m-2),
\tag{2.11}
\]
with
\[
u_d(0)=1,\qquad u_0(1)=1,\qquad u_d(1)=2\quad(d\ge1).
\]
This determines every coefficient uniquely by induction on \(m\).

The corresponding formal-series equations are
\[
\begin{aligned}
(1+t^2)U_0-tU_1&=1,\\
U_1-tU_0-tU_2&=1,\\
(1+t^2)U_d-tU_{d-1}-tU_{d+1}&=1\qquad(d\ge2).
\end{aligned}
\tag{2.12}
\]
The rational functions (2.3)–(2.4) satisfy these equations and the initial coefficients. For \(d\ge2\), this follows immediately by separating the constant-in-\(d\) term \((1-t)^{-2}\) from the term proportional to \(t^d\); the first two equations follow by substitution over the common denominator \((1-t)^2(1-t^2-t^4)\). Uniqueness proves the formulas. ∎

**Corollary 2.2: explicit Fibonacci values.** For every \(j\ge0\),
\[
\begin{array}{ll}
u_0(2j)=2F_{j+1}-1,&
u_0(2j+1)=F_{j+3}-1,\\[2mm]
u_1(2j)=F_{j+4}-2,&
u_1(2j+1)=2(F_{j+3}-1).
\end{array}
\tag{2.13}
\]

Indeed,
\[
\frac1{1-t^2-t^4}=\sum_{j\ge0}F_{j+1}t^{2j},
\]
and
\[
U_0(t)=\frac1{1-t}+t^3U_1(t).
\]
Taking coefficients in (2.5) and using
\(\sum_{i=1}^nF_i=F_{n+2}-1\) gives (2.13). The first-line theorem follows by setting \(p=q=r\).

**Corollary 2.3: a uniform exponential bound.** For all parameters of Theorem 2.1,
\[
\boxed{|f_s(p,q;m)|\le u_1(m)\le5\varphi^{m/2}.}
\tag{2.14}
\]

To justify the first inequality, all coefficients of \(U_d\) are nonnegative. For \(d\ge2\),
\[
U_1-U_d
=\frac{t^4(1+t+\cdots+t^{d-2})}
{(1-t)(1-t^2-t^4)},
\]
which has nonnegative coefficients. Also
\[
U_1-U_0
=\frac{t(1+t)}{1-t^2-t^4}
+\frac{t^2}{(1-t)(1-t^2-t^4)},
\]
and
\[
U_1-\frac1{(1-t)^2}
=\frac{t^4}{(1-t)^2(1-t^2-t^4)}.
\]
The second inequality follows from (2.13) and \(F_n\le\varphi^{n-1}\).

For every fixed \(d\ge0\), the coefficient growth rate is exactly \(\sqrt\varphi\). This also follows from (2.3)–(2.4): their noncancelled positive real singularity is at \(t=\varphi^{-1/2}\), and the Fibonacci coefficient expressions give matching exponential upper and lower bounds.

**Consequences for this request.**

The following terminal families are now explicit:
\[
\begin{aligned}
\mu((2^2,3^b),(4+3b))&=(-1)^{b+1}u_0(b),\\
\mu((3^2,2^a),(6+2a))&=(-1)^{a+1}u_0(a),\\
\mu((1,3,2^a),(4+2a))&=(-1)^{a+1}u_1(a),\\
\mu((1,2,3^b),(3+3b))&=(-1)^{b+1}(b+1).
\end{aligned}
\tag{2.15}
\]

For \(s=1\), the proof gives
\[
\boxed{M_k((p,q))=0\qquad(p,q\ge2,\ k\ge p+q+2).}
\tag{2.16}
\]
Thus the large-part condition in `proofs/two_large_parts.md`, line 5, is unnecessary. Its recurrence at lines 9–18 is **CORRECT** on the stated domain; Theorem 2.1 extends it and evaluates its generating function. The two-part bound \(28224\cdot6^m\) in `proofs/walk_bound.md`, line 154, can consequently be replaced by (2.14).

These results do **not** cover \((2^a,3^b)\) when both \(a,b\) are unbounded.

**3. The terminal ordering majorants are false**

Write
\[
\operatorname{ord}(x)=\frac{\ell(x)!}{\prod_v m_v(x)!}.
\]
The candidate in `the original private terminal-bound note`, lines 637–645, is
\[
|\mu_k(x)|\le\frac{\operatorname{ord}(x)}{m_1(x)+1}
\qquad(m_1(x)\le1).
\tag{3.1}
\]

**WRONG.** The exact formulas above give:

| Partition \(x\) | \(k\) | \(\mu_k(x)\) | Proposed upper bound |
|---|---:|---:|---:|
| \((1,3,2^{17})\) | 38 | \(176\) | \(\operatorname{ord}(x)/2=171\) |
| \((1,3,2^{22})\) | 48 | \(-608\) | Even \(\operatorname{ord}(x)=552\) is too small |
| \((3^2,2^{22})\) | 50 | \(-287\) | \(\operatorname{ord}(x)=276\) |

For example,
\[
u_1(17)=2(F_{11}-1)=176,\qquad
u_1(22)=F_{15}-2=608,\qquad
u_0(22)=2F_{12}-1=287.
\]

The first row was also independently found in the existing complete size-38 column. Exhaustive comparison finds no nontrivial failure of (3.1) for \(2\le k\le37\), and exactly one at \(k=38\). The diagonal partition \((1)\) is a separate trivial exception if (3.1) is read literally at \(k=1\).

This is an infinite obstruction, not an isolated numerical accident. For fixed distinct \(r,s\),
\[
|\mu((r^2,s^m),\mathrm{top})|
\asymp\varphi^{m/2},
\qquad
\operatorname{ord}(r^2s^m)=\binom{m+2}{2}.
\]
Hence their ratio is unbounded. Even multiplying the ordering count by a fixed constant cannot repair that majorant.

This does not contradict an exponential bound in total size.

**4. Terminal values alone are equivalent to the original problem**

**Theorem 4.1.** For every integer \(r\ge1\), scaling all parts by \(r\) gives an order isomorphism
\[
[x,(k)]\cong[rx,(rk)].
\tag{4.1}
\]
Consequently,
\[
\mu_{rk}(rx)=\mu_k(x).
\tag{4.2}
\]

*Proof.* Every coarsening of \(rx\) has all parts divisible by \(r\). Dividing its parts by \(r\) gives a coarsening of \(x\). Scaling and division preserve and reflect grouping of parts and are mutually inverse. ∎

Taking \(r=2\) removes all ones. Therefore
\[
\max_{x\vdash k}|\mu_k(x)|\le T_0(2k),
\]
and
\[
\boxed{B_k\le S(k)\le p(k)T_0(2k)\qquad(k\ge3).}
\tag{4.3}
\]
The first inequality holds because each merge correction is a sum over a subset of the upper Möbius column.

It follows that the following assertions are equivalent:

1. \(S(k)\le C^k\) for some absolute \(C\);
2. \(B_k\le D^k\) for some absolute \(D\);
3. \(T_k\le E^k\) for some absolute \(E\);
4. \(T_0(k)\le F^k\) for some absolute \(F\).

In particular, if \(T_0(n)\le D^n\) for all \(n\ge2\), with \(D\ge1\), then
\[
S(k)\le p(k)D^{2k}\le(2D^2)^k.
\tag{4.4}
\]
The converse implications follow from \(T_0(k)\le T_k\le S(k)\) and the established assembly bound.

Thus `proofs/walk_bound.md`, lines 145–157, is **CORRECT**, but its reduction can be strengthened: **(T) is already sufficient by itself.** The walk theorem is not needed for this qualitative implication.

There is a related warning about the fixed-distinct-size proposal. A terminal bound
\[
|\mu_k(x)|\le C_2^k
\]
for all partitions without ones having at most two distinct sizes would imply
\[
|\mu((2^a,1^m),(2a+m))|
=
|\mu((4^a,2^m),(4a+2m))|
\le C_2^{4a+2m}.
\tag{4.5}
\]
Thus it would prove (U2), with \(A=C_2^4\), \(B=C_2^2\). Controlling every two-size terminal family is substantially stronger than controlling the multiplicity-two boundary solved in §2.

**5. An exact recursion for the merge corrections, and the obstruction to a mass-only contraction**

Fix \(k\ge3\). Let \(\mathcal R_k(y)\) be the merged-survivor set defining \(M_k(y)\), so
\[
M_k(y)=\sum_{z\in\mathcal R_k(y)}f_k(z).
\tag{5.1}
\]

For nonterminal cores \(y,u\), and terminal cores \(t\), define
\[
K_k(y,u)=\sum_{z\in\mathcal R_k(y)}W_k(z,u),
\qquad
H_k(y,t)=\sum_{z\in\mathcal R_k(y)}W_k(z,t).
\tag{5.2}
\]

**Proposition 5.1.** The exact closed system is
\[
\boxed{(I+K_k)M_k=H_kT_k^{\mathrm{vec}},}
\tag{5.3}
\]
where \(T_k^{\mathrm{vec}}(t)=f_k(t)\).

*Proof.* Substitute the assembly identity
\[
f_k(z)=
-\sum_{u\text{ nonterminal}}W_k(z,u)M_k(u)
+\sum_{t\text{ terminal}}W_k(z,t)f_k(t)
\]
into (5.1), then interchange the finite sums. ∎

Every nonzero \(K_k(y,u)\) has
\[
\ell(u)<\ell(y):
\]
a merged survivor has fewer parts, and unit-bump walks preserve the number of parts. Hence \(K_k\) is nilpotent, and
\[
\boxed{
M_k=\sum_{j\ge0}(-K_k)^jH_kT_k^{\mathrm{vec}},
}
\tag{5.4}
\]
with a finite sum.

This is an exact self-recursion, but it does not by itself give a bounded norm.

**Proposition 5.2.** If \(|u|=|y|\le k-2\), then
\[
\boxed{
K_k(y,u)=
\begin{cases}
1,&u\text{ is a proper coarsening of }y,\\
0,&\text{otherwise}.
\end{cases}}
\tag{5.5}
\]

*Proof.* A merged survivor \(z\) has \(|z|\ge|y|\), and a walk from \(z\) to \(u\) cannot decrease mass. Equality \(|u|=|y|\) therefore forces \(z=u\) and an empty walk.

Every proper coarsening \(u\) of \(y\) at the same mass is a merged survivor: \(y\sqcup2\) has larger mass and cannot pack into \(u\). ∎

For \(y=2^a\), there are \(p(a)-1\) such proper coarsenings. Thus any weight depending only on mass and remaining slack assigns the same weight to all these endpoints, and the corresponding absolute row norm is at least
\[
p(a)-1.
\tag{5.6}
\]
This is unbounded.

The smallest strict-contraction obstruction is \(y=(2,2)\), \(k=6\), where the mass-preserving coefficient to \((4)\) is one. The smallest row with mass-preserving norm greater than one is
\[
y=(2,2,2),\quad k=8,\quad
K_8(y,(6))=K_8(y,(4,2))=1.
\tag{5.7}
\]

Cancellation nevertheless occurs for the actual Möbius column. For example, the merged survivors of \(y=2^3\) at \(k=8\), with their values \(f_8\), are
\[
\begin{array}{c|rrrrrr}
z&(7)&(6)&(5,3)&(5,2)&(4,3)&(4,2)\\ \hline
f_8(z)&-1&1&-1&2&2&-3
\end{array}
\]
and their sum is zero.

By contrast, the first nonzero correction in the exhaustive calculation is
\[
M_9(2,2,3)
=(-1)+1+2+2+1-3-3=-1,
\tag{5.8}
\]
from \(z=(8),(7),(6,2),(5,3),(4,4),(5,2),(4,3)\).

There is an exact interpretation of the missing cancellation. At fixed mass \(s\), let \(\mathcal C_s\) be the partitions of \(s\) without ones. Equation (5.5) says
\[
I+K_k^{(0)}=\zeta_{\mathcal C_s}.
\]
Therefore
\[
(I+K_k^{(0)})^{-1}=\mu_{\mathcal C_s}.
\tag{5.9}
\]
Every upper interval of \(\mathcal C_s\) is the same interval in \(P_s\). In particular, the entries with upper endpoint \((s)\) are precisely the terminal values defining \(T_0(s)\).

**The exact failing line** in a mass-only contraction argument is therefore the attempted uniform estimate
\[
\sum_u|K_k(y,u)|\,\frac{h(u)}{h(y)}<1.
\]
For weights \(h\) depending only on mass and slack, its left side is already at least \(p(a)-1\) on \(y=2^a\). Pre-cancelling the mass-preserving part is possible algebraically, but its inverse contains the uncontrolled terminal Möbius values. This does not exclude a more informative weight or a different cancellation argument.

**6. Two survivor identities for arbitrary \((2^a,3^b)\)**

These identities apply with both multiplicities large. They give exact restrictions on the surviving endpoints, but not an exponential estimate.

Let \(x=(2^a,3^b)\), \(k=2a+3b\).

For a partition \(z\) without ones, define
\[
L(z)=\#\{i:z_i\text{ odd}\},
\]
and let \(h(n)\) be the largest integer \(v\ge0\) satisfying
\[
3v\le n,\qquad v\equiv n\pmod2.
\]
Put \(H(z)=\sum_i h(z_i)\).

**Packing criterion.**
\[
\boxed{x\le z
\iff L(z)\le b\le H(z),\quad b\equiv L(z)\pmod2.}
\tag{6.1}
\]

Indeed, in a representation \(z_i=2u_i+3v_i\), the possible \(v_i\) form the arithmetic progression
\[
z_i\bmod2,\ z_i\bmod2+2,\ldots,h(z_i).
\]
Their possible sums form the corresponding uninterrupted progression from \(L(z)\) to \(H(z)\). The total number of twos is then forced by total mass.

**Proposition 6.1: avoid merging two twos.** Suppose \(a\ge2\) and \(a+b\ge3\), and set
\[
A=(4,2^{a-2},3^b).
\]
Then
\[
\boxed{
\{z\ge x:z\not\ge A\}
=
\left\{
z\vdash k:
\begin{array}{l}
z_i\ge2,\ z_i\not\equiv1\pmod3,\\
\#\{i:z_i\equiv2\pmod3\}=a
\end{array}
\right\}.
}
\tag{6.2}
\]
Consequently,
\[
\boxed{
\sum_{\substack{z\vdash k,\ z_i\ge2\\
z_i\not\equiv1\ (3)\\
\#\{i:z_i\equiv2\ (3)\}=a}}
\mu_k(z)=0.
}
\tag{6.3}
\]

*Proof.* The condition \(A\le z\) is equivalent to a representation of \(z\) using the prescribed twos and threes in which some bin contains at least two twos.

The minimum possible number of twos in a bin of size \(n\ge2\) is respectively \(0,1,2\) when \(n\equiv0,2,1\pmod3\). Every other possible number differs from this minimum by a nonnegative multiple of three.

Thus no representation can have two twos in a bin precisely when every minimum is at most one and their sum is already \(a\). These are exactly the conditions in (6.2). Conversely, those conditions explicitly supply a representation with the required total numbers of twos and threes. Since \(A\) is strictly below the top, the A-trick gives (6.3). ∎

**Proposition 6.2: avoid merging two threes.** Suppose \(b\ge2\) and \(a+b\ge3\), and set
\[
C=(6,2^a,3^{b-2}).
\]
Then
\[
\boxed{
\{z\ge x:z\not\ge C\}
=
\{z\vdash k:z_i\ge2,\ L(z)=b\}.
}
\tag{6.4}
\]
Hence
\[
\boxed{
\sum_{\substack{z\vdash k,\ z_i\ge2\\L(z)=b}}\mu_k(z)=0.
}
\tag{6.5}
\]

*Proof.* In any representation of \(z_i\), its minimum number of threes is its parity. If \(b=L(z)\), every bin contains zero or one three, in every representation. If \(b>L(z)\) and a representation exists, some bin contains at least two threes. Finally, every partition without ones having exactly \(b\) odd parts admits a representation: put one three in each odd part and fill the remainder with twos. Apply the A-trick. ∎

The unresolved step is concrete: the surviving partitions in (6.2) and (6.4) can have arbitrarily many different part sizes. Neither identity expresses their values in terms of already bounded two-size values. Replacing these signed sums by sums of absolute values does not close the argument.

**7. Numerical verification**

The fresh program `exact_check.py` constructs \(P_k\) from the definition:

1. Enumerate integer partitions.
2. Generate every distinct binary merge.
3. Form strict upper sets by transitive closure using bitsets.
4. Compute
   \[
   \mu_k(x)=-\sum_{x<z}\mu_k(z),\qquad \mu_k((k))=1.
   \]
5. Compute merge corrections directly from upper-set membership and the A-trick survivor definition.

No previous project computation code is imported.

Fresh computations completed all \(120,769\) partitions of \(1\le k\le37\). Every resulting value agrees with the previous complete columns. The formulas of §2 were tested on all 11,651 parameter cases with total size at most 32, including cases where exceptional parts are smaller than \(s\), and the case \(p+q=s\).

The additional program `verify_identities.py` gave:

| Check | Exhaustive range | Cases | Failures |
|---|---|---:|---:|
| Unrolled assembly identity | Every core, \(3\le k\le20\) | 2,710 | 0 |
| Merge-kernel recursion (5.3) | Every nonterminal core, \(3\le k\le20\) | 1,596 | 0 |
| Mass-preserving kernel (5.5) | All applicable equal-mass pairs, \(k\le20\) | 49,188 | 0 |
| Two-part \(M_k=0\) | All applicable cores, \(k\le20\) | 372 | 0 |
| General survivor classification (2.7) | All applicable \((p,q,s,m)\), total \(\le20\) | 695 | 0 |
| General merged-contribution cancellation | Same range | 695 | 0 |
| Two-twos survivor criterion (6.2) | Every target partition, \(k\le20\) | 6,989 | 0 |
| Two-threes survivor criterion (6.4) | Every target partition, \(k\le20\) | 6,099 | 0 |
| Corresponding zero-sum identities | Every applicable \((a,b)\), \(k\le20\) | 52 | 0 |
| Dilation of complete upper intervals | All \(r\ge2\) with \(rk\le20\) | 224 | 0 |
| Rational-series coefficients | \(0\le d\le20,\ 0\le m\le40\) | 861 | 0 |
| Coefficient majorant \(u_d(m)\le u_1(m)\) | Same range | 861 | 0 |
| Each Fibonacci formula pair | \(0\le m\le40\) | 41 | 0 |

The fresh maxima are:

| \(k\) | \(\max_y|M_k(y)|\) | Its \(k\)-th root | \(T_k\) | \(T_k^{1/k}\) |
|---:|---:|---:|---:|---:|
| 10 | 1 | 1.000000 | 6 | 1.196231 |
| 14 | 10 | 1.178769 | 22 | 1.247060 |
| 18 | 97 | 1.289366 | 64 | 1.259921 |
| 20 | 390 | 1.347576 | 192 | 1.300664 |
| 24 | 8,671 | 1.459104 | 714 | 1.314934 |
| 28 | 319,382 | 1.572471 | 2,428 | 1.320997 |
| 32 | 9,648,143 | 1.652966 | 8,918 | 1.328758 |
| 36 | 238,118,896 | 1.708790 | 76,722 | 1.366760 |
| 37 | 511,823,275 | 1.719419 | 146,977 | 1.379289 |

At \(k=37\), a merge maximizer is \(y=(2^7,3^2,4)\).

Reading the existing complete columns, rather than regenerating them, gives:

| \(k\) | \(T_k\) | \(T_k^{1/k}\) |
|---:|---:|---:|
| 38 | 229,594 | 1.383815 |
| 40 | 550,223 | 1.391597 |
| 42 | 1,081,154 | 1.392079 |
| 44 | 1,703,206 | 1.385542 |
| 45 | 3,826,872 | 1.400507 |

The increasing observed roots do not establish superexponential growth. They also do not establish a uniform exponential bound. The explicitly solved families in §2 have rigorously exponential growth.

The working folder contains:

- `exact_check.py` and the completed `column_*.json` files through 37;
- `check_two_exceptional.py` and `two_exceptional_results.json`;
- `verify_identities.py`, `verification.log`, and `identity_results.json`;
- `completed_numerics.json`;
- `existing_terminal_33_45.json`;
- `column_comparison.json`.

The long-run logs record `nice: setpriority: Operation not permitted`. The programs nevertheless executed; no claim is made that they ran at the requested priority. After noticing the error, I interrupted the ongoing run during size 38. Process inspection with `ps` was also denied; the tool’s session interrupt succeeded. Size 38 was not counted as freshly completed. No Lean process was run.

**8. Prior work and the remaining claim**

The prior-work search was recorded on **2026-12-06, 20:14:08 JST**, using the prescribed clock command.

I searched the supplied proofs and notes, web queries combining “integer partition refinement”, “Möbius”, “A369713”, “multiset”, “two”, and “Fibonacci”, and the coefficient prefix \(1,1,1,2,3,4,5,7,9,12\). The direct OEIS entry retrieval failed, so that part of the literature check remains incomplete.

The inspected external material includes the pointed-coarsening theorem in [Mirzavaziri–Yaqubi, arXiv:2611.18194v1](https://arxiv.org/html/2611.18194v1), the sign-counterexample registration in [trureturing issue #31640](https://github.com/the-omega-institute/trureturing/issues/31640), and the A369713 pull-request search results [#81528](https://github.com/lefttosolve2/open-math-agents/pull/81528), [#142845](https://github.com/lefttosolve2/open-math-agents/pull/142845), and [#152491](https://github.com/lefttosolve2/open-math-agents/pull/152491). The latter search exposed the registered recurrence and reductions, including a reduction that leaves the prime-power bound as a hypothesis.

The supplied `two_large_parts.md` already contains the gap recurrence under a large-part hypothesis. The contribution here is its unrestricted two-exceptional-part extension, treatment of the \(p+q=s\) case, explicit rational and Fibonacci evaluations, and the resulting terminal-majorant counterexamples. I make no literature-first claim.

The smallest single remaining assertion sufficient to finish the requested exponential bound is
\[
\boxed{
\exists D\ge1\ \forall n\ge2\
\forall x\vdash n\text{ with no ones}:
\quad |\mu_n(x)|\le D^n.
}
\tag{8.1}
\]
By §4, this alone implies both \(S(k)\le(2D^2)^k\) and \(B_k\le(2D^2)^k\).

Neither the ordering majorant, the mass-only contraction, nor the two residue identities proves (8.1). The general exponential bound remains unproved.