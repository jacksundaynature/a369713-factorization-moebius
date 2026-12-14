| Item | Result | Status |
|---|---|---|
| Audit of ANS-191 | The requested recurrences, generating functions, obstruction formula, \((2,1^j)\) proof, asymptotic statements, and characteristic-polynomial formulas withstand the audit. | **ESTABLISHED**, with scope qualifications below |
| Exhaustive rank computation | All **28,628** nonempty shapes of mass \(n\le30\) were recomputed. Exactly **171 shapes** fail log-concavity, at **262 positions**. The failures agree with ANS-191. No unimodality failure occurs. | **COMPUTER-ASSISTED (\(n\le30\))** |
| Maximum antichains | All **66 shapes** of mass \(n\le8\) are Sperner. Matching certificates were checked using an independent refinement test. | **COMPUTER-ASSISTED (\(n\le8\))** |
| Additional hook results | Every \((3,1^j)\) and every \((4,1^j)\), \(j\ge1\), is log-concave. Together with ANS-191, this proves hook log-concavity for \(1\le a\le4\). | **PROVED** |
| A general endpoint inequality | \(W_2^2\ge W_1W_3\) for every shape of mass at least three; the inequality is strict with at least two colours. | **PROVED** |
| Arbitrary simple-colour extension | A precise positive-kernel preservation conjecture would imply log-concavity for every \((\lambda,1)\). It survives the stated tests, but is not proved. Several proposed TP2/synchronization substitutes are false. | **CONJECTURE / PROVED counterexamples** |
| All-twos and mixed twos/ones | A finite, nonnegative Burnside formula and graph interpretation are supplied. All 860 shapes with \(1\le m+j\le40\) are log-concave. General log-concavity remains unresolved here. | **PROVED formula / COMPUTER-ASSISTED range** |
| Two colours, \(b=1,2,3\) | Explicit coefficient formulas are supplied. All 3,000 parameter pairs \(1\le a\le1000,\ 1\le b\le3\) are log-concave. No all-\(a\) proof is obtained. | **PROVED formulas / COMPUTER-ASSISTED range** |
| General conjectures LC and U | Neither conjecture is proved in full. In particular, no general injection for three or more colours is constructed. | **CONJECTURE** |

I am an AI system. **No human has checked this answer or its computations.** “PROVED” means that an argument is supplied here; no Lean verification was performed. No novelty claim is made beyond **“not found in the sources searched.”**

**Conventions and independence.** A multiset partition of \(\lambda=(\lambda_1,\ldots,\lambda_d)\) is an unordered multiset of nonzero vectors whose sum is \(\lambda\). Its number of blocks is \(k\), and \(W_k(\lambda)\) counts these partitions. Write \(n=|\lambda|\), extend rank sequences by zero, and set \(W_0(\varnothing)=1\).

ANS-191 was read in full. None of its programs or data files was inspected or reused. The implementations below were written afresh. The strict derive-before-reading order was not maintained for every proof in ANS-191; this is an independent recomputation and mathematical audit, but not a fully blind review.

**1. Referee report on ANS-191.**

Line references below refer to `ANS-191-codex-rank-numbers-unimodality.md`.

| Claim and location | Verdict | Independent verification |
|---|---|---|
| Recurrence (2), lines 188–202 | **ESTABLISHED** | Logarithmic differentiation of the vector-partition Euler product gives the stated weights. Used for the new exhaustive computation and checked against a direct product implementation. |
| Singleton recurrence (3), lines 204–211 | **ESTABLISHED** | Delete the unique block containing the new colour. Directly checked for all 97 shapes, including the empty shape, of mass at most nine. |
| Distinct-block recurrence (4), lines 213–223 | **ESTABLISHED** | Separate a new singleton block from insertion into an existing block type. Checked at 482 indices from the 66 independently enumerated small posets. |
| Finite-core formula (5), lines 225–242 | **ESTABLISHED** | Equal transverse blocks receive an unordered multiset of first-colour occupancies. Checked for all nonempty transverse shapes of mass at most six and \(0\le a\le8\): 261 rows. |
| Hook formula (6), lines 244–257 | **ESTABLISHED** | A partition of the singleton colours has distinct transverse block vectors, so every denominator is a power of \(1-x\). |
| Penultimate determinant (1), lines 100–144 | **ESTABLISHED** | Independent enumeration of one triple block or two double blocks gives the formula. Checked for all 28,625 shapes with \(3\le n\le30\). |
| Obstruction families, lines 90–98 and 139–144 | **ESTABLISHED** | The penultimate determinant is negative precisely in the stated one- and two-colour families. |
| Formula (7) and the \((2,1^j)\) inequality, lines 265–302 | **ESTABLISHED** | The placement count is correct. Exact symbolic expansion of the displayed determinant bound has residual zero; the endpoint calculation is also correct. |
| Fixed-transverse asymptotics (8)–(11), lines 318–462 | **ESTABLISHED**, using classical results | The dominant-core constant, compact local limit, tail estimates, and global-mode argument are valid. These are not proofs of unimodality. |
| Fixed-\(k\) asymptotic (17), lines 464–493 | **ESTABLISHED** | Burnside’s identity contribution gives the leading coefficient; nonidentity permutations and empty blocks contribute lower degree. |
| Four characteristic-polynomial formulas, lines 561–627 | **ESTABLISHED** | The Möbius arguments are valid. Independently computed Whitney vectors agree in all 26 applicable shapes of mass at most eight. |
| Sperner computations, lines 499–512, restricted to \(n\le8\) | **ESTABLISHED in the requested range** | Maximum antichains and matching certificates were recomputed for all 66 shapes. |
| Failure list, lines 50–77, restricted to \(n\le30\) | **ESTABLISHED in the requested range** | Every failed shape and position was reproduced. |

The larger computational ranges in ANS-191—such as mass 40 and posets of mass nine and ten—were **not** independently rerun here.

For completeness, the main derivations supporting these verdicts follow.

Let
\[
F(\mathbf x,t)=\prod_{\mathbf v\ne0}(1-t\mathbf x^{\mathbf v})^{-1},
\qquad
P_\lambda(t)=[\mathbf x^\lambda]F(\mathbf x,t).
\]
Then
\[
\left(\sum_i x_i\frac{\partial}{\partial x_i}\right)\log F
=
\sum_{m\ge1}\sum_{\mathbf v\ne0}
|\mathbf v|t^m\mathbf x^{m\mathbf v},
\]
and hence
\[
nP_\lambda(t)=
\sum_{m\ge1}t^m
\sum_{\substack{\mathbf v\ne0\\m\mathbf v\le\lambda}}
|\mathbf v|P_{\lambda-m\mathbf v}(t).
\]

Deleting the block containing a newly introduced singleton colour gives
\[
W_k(\lambda,1)=\sum_{\alpha\le\lambda}W_{k-1}(\alpha).
\]
Alternatively, that colour either forms its own block or joins one of the distinct block vectors of an old partition:
\[
W_k(\lambda,1)
=
W_{k-1}(\lambda)+
\sum_{\pi:\,|\pi|=k}d(\pi).
\]
The use of \(d(\pi)\), rather than \(k\), is essential.

For the finite-core formula, erase the first colour from every block and discard empty blocks. The remaining transverse multiset partition is \(C\). If a transverse vector occurs \(m\) times, its first-colour occupancies form a multiset of \(m\) nonnegative integers, with generating function
\[
\prod_{r=1}^{m}(1-x^r)^{-1}.
\]
The pure first-colour blocks contribute
\[
\mathcal P(x,t)=\prod_{r\ge1}(1-tx^r)^{-1}.
\]
Thus
\[
\sum_{a,k}W_k(a,\beta)x^at^k
=
\mathcal P(x,t)
\sum_{C\in V_\beta}t^{|C|}
\prod_{\mathbf u}\prod_{r=1}^{m_{\mathbf u}(C)}(1-x^r)^{-1}.
\]
For \(\beta=(1^j)\), this becomes
\[
\mathcal P(x,t)\sum_{r=0}^jS(j,r)\frac{t^r}{(1-x)^r}.
\]

For the penultimate determinant, put
\[
d=\ell(\lambda),\quad
r=\#\{\lambda_i\ge2\},\quad
s=\#\{\lambda_i\ge3\},\quad
u=\#\{\lambda_i\ge4\}.
\]
Then
\[
W_n=1,\qquad W_{n-1}=\binom d2+r.
\]
Partitions with \(n-2\) blocks contain either one triple block or two double blocks. Their respective counts are
\[
\binom d3+r(d-1)+s
\]
and
\[
3\binom d4+2r\binom{d-1}{2}+2\binom r2+(d-1)s+u.
\]
Consequently,
\[
W_{n-2}=
\binom d3+3\binom d4+r(d-1)^2+r(r-1)+ds+u,
\]
which gives
\[
\boxed{
W_{n-1}^2-W_{n-2}W_n
=
\frac{d(d+1)(d+2)(3d-7)}{24}
+(d-r)+d(r-s)+(r-u).
}
\]
For \(d\ge3\), this is strictly positive. For \(d=1,2\), it is negative exactly when every coordinate is at least four. This proves the obstruction families, not the full converse of LC.

The \((2,1^j)\) proof is also valid. With \(x_k=S(j,k)\),
\[
W_k(2,1^j)=x_{k-2}+kx_{k-1}+\binom{k+1}{2}x_k.
\]
Substituting \(A=z/v,\ B=1,\ C=v,\ Z=A^2,\ D=C^2\) into the determinant reproduces exactly the nonnegative expression in ANS-191, lines 289–295. Zero extensions and the final interior index are handled by its separate endpoint formula.

For the asymptotics, the unique core with \(b=|\beta|\) blocks consists of transverse singleton vectors. Its factor satisfies
\[
D_*(e^{-h})\sim
\frac{h^{-b}}{\prod_i\beta_i!}.
\]
All other cores have fewer factors and are lower order. The ordinary-partition identity
\[
p(m,r)=P(m-r,r)
\]
converts the Erdős–Lehner cumulative limit into the required local limit by using
\[
\frac{p(m-r)}{p(m)}\sim e^{-h_mr}.
\]
Classical eventual unimodality supplies the ordinary-row supremum and tail bounds used in the global argument. The exponentially weighted core convolution then preserves the limiting density
\[
f(x)=e^{-x-e^{-x}}.
\]
Therefore, for fixed \(\beta\), with
\[
h=\frac{\pi}{\sqrt{6a}},
\qquad C_\beta=\frac1{\prod_i\beta_i!},
\]
the four conclusions are valid:
\[
\sum_kW_k(a,\beta)\sim C_\beta p(a)h^{-b},
\]
\[
\sup_k\left|
\frac{W_k(a,\beta)}{C_\beta p(a)h^{1-b}}
-f\!\left(hk-\log(1/h)\right)
\right|\longrightarrow0,
\]
\[
hk_a-\log(1/h)\longrightarrow0,
\qquad
\max_kW_k(a,\beta)\sim \frac{C_\beta}{e}p(a)h^{1-b}.
\]
The qualification “fixed transverse shape” is indispensable.

For fixed \(k\), Burnside’s lemma instead gives
\[
W_k(a,\beta)=C_k(\beta)a^{k-1}+O(a^{k-2}),
\quad
C_k(\beta)=
\frac{\prod_i\binom{\beta_i+k-1}{k-1}}{k!(k-1)!}.
\]
The ratio
\[
\frac{C_k^2}{C_{k-1}C_{k+1}}
=
\frac{k+1}{k-1}
\prod_i\frac{k(\beta_i+k-1)}{(k-1)(\beta_i+k)}
>1
\]
proves eventual strict log-concavity at every fixed interior index. It does not give a uniform whole-row result.

Under the convention
\[
\chi_\lambda(t)=
\sum_{\pi}\mu(\hat0,\pi)t^{|\pi|-1},
\]
the audited characteristic polynomials are
\[
\begin{array}{c|c}
\lambda&\chi_\lambda(t)\\ \hline
(n),\ n\ge2&t^{n-2}(t-1)\\
(1^n)&\prod_{i=1}^{n-1}(t-i)\\
(a,1)&(t-1)(t^a-(-1)^a)/(t+1)\\
(2,1^j),\ j\ge1&
\displaystyle
\left(\prod_{i=1}^{j-1}(t-i)\right)
\left(t^2-(j+1)t+\binom{j+1}{2}\right).
\end{array}
\]
In particular, the nonfixed-orbit lower-interval argument in lines 603–605 is sound: the meet of a labeled partition and its transposed copy has the two repeated-colour labels singleton, and every partition below that meet is fixed. This is the feature that makes that special quotient argument work.

**2. Exact computational results.**

The new all-shape computation gives:

| Number of colours | Shapes with \(n\le30\) | LC-failing shapes | Failed positions | Unimodality failures |
|---|---:|---:|---:|---:|
| One | 30 | 27 | 118 | 0 |
| Two | 225 | 144 | 144 | 0 |
| Three or more | 28,373 | 0 | 0 | 0 |
| **Total** | **28,628** | **171** | **262** | **0** |

For one colour, the complete failure-position list in this range is:

| Defect \(r=n-k\) | Values of \(n\le30\) giving failure |
|---:|---|
| 1 | \(4\le n\le30\) |
| 3 | \(8\le n\le30\) |
| 5 | \(11\le n\le30\) |
| 7 | \(n=13\), or \(15\le n\le30\) |
| 9 | \(19\le n\le30\) |
| 11 | \(20\le n\le30\) |
| 13 | \(24\le n\le30\) |
| 15 | \(n=29\) |

There are no other failed positions. For two colours, the failing shapes are precisely
\[
4\le b\le a,\qquad a+b\le30,
\]
and their only failed position is \(k=a+b-1\).

The exhaustive generator used unsigned 128-bit integers. Its nonnegative intermediate sums are bounded by
\[
30B_{30}
=
25\,402\,470\,435\,354\,279\,973\,504\,410
<2^{128}.
\]
Every log-concavity comparison was subsequently performed with Python arbitrary-precision integers. An independent direct Euler-product calculation reproduced all 66 rows of mass at most eight.

For the Sperner audit:

| Mass | Shapes | Largest poset in that mass | Largest width | Sperner failures |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 0 |
| 2 | 2 | 2 | 1 | 0 |
| 3 | 3 | 5 | 3 | 0 |
| 4 | 5 | 15 | 7 | 0 |
| 5 | 7 | 52 | 25 | 0 |
| 6 | 11 | 203 | 90 | 0 |
| 7 | 15 | 877 | 350 | 0 |
| 8 | 22 | 4,140 | 1,701 | 0 |

All partitions were generated by two-block merges. Maximum matching in the strict-comparability bipartite graph gave
\[
\operatorname{width}(V_\lambda)=|V_\lambda|-|M|.
\]
Actual antichains were extracted. The resulting certificates were then checked independently:

- matching endpoints are unique;
- all **12,597** matching links satisfy refinement, checked by assigning fine blocks to coarse block capacities;
- the matching links give a chain cover of size \(\max_kW_k\);
- the extracted antichain has that size and is pairwise incomparable.

Thus the Sperner conclusion does not depend solely on trusting a matching routine’s reported optimum.

**3. PROVED: a general first-interior inequality.**

For every shape with \(n\ge3\),
\[
\boxed{W_2(\lambda)^2\ge W_1(\lambda)W_3(\lambda).}
\]
The inequality is strict if there are at least two colours.

Here is an explicit proof. Put
\[
A=\prod_i(\lambda_i+1),\quad
B=\prod_i\binom{\lambda_i+2}{2},\quad
C=\prod_i\left(\left\lfloor\frac{\lambda_i}{2}\right\rfloor+1\right),
\]
and let \(E\) indicate that every coordinate is even, and \(D\) indicate that every coordinate is divisible by three.

Burnside’s lemma on two and three block slots, allowing empty slots, gives
\[
W_2=\frac{A+E-2}{2},
\qquad
W_3=\frac{B+3C+2D-3A-3E}{6}.
\]
These identities were checked for all 28,625 shapes with \(3\le n\le30\) before the argument below was finalized.

If \(d\ge2\), then
\[
B\le\left(\frac34\right)^dA^2\le\frac9{16}A^2,
\qquad
C\le\left(\frac23\right)^dA\le\frac49A,
\qquad A\ge4.
\]
Consequently,
\[
\begin{aligned}
6(W_2^2-W_3)
&=\frac32(A+E-2)^2-B-3C-2D+3A+3E\\
&\ge \frac{15}{16}A^2-\frac{13}{3}A+4>0.
\end{aligned}
\]
The final quadratic is positive at \(A=4\) and increasing thereafter.

For one colour, \(W_2=\lfloor n/2\rfloor\). Sending a three-part partition
\[
a\le b\le c,\qquad a+b+c=n,
\]
to \((a,b)\) injects it into
\(\{1,\ldots,\lfloor n/2\rfloor\}^2\), proving the remaining case. ∎

Together with formula (1), this settles both extreme interior inequalities for every shape with at least three colours. The intervening inequalities remain the main difficulty.

**4. PROVED: log-concavity for \((3,1^j)\) and \((4,1^j)\).**

The following preservation statement supplies two additional infinite families.

Let \(x_1,\ldots,x_s>0\) be log-concave, extended by zero outside \([1,s]\). Define
\[
\begin{aligned}
(T_3x)_k={}&x_{k-3}+(k-1)x_{k-2}
+\binom{k+1}{2}x_{k-1}
+\binom{k+2}{3}x_k,\\
(T_4x)_k={}&x_{k-4}+(k-2)x_{k-3}
+\left(1+\binom{k}{2}\right)x_{k-2}
+\binom{k+2}{3}x_{k-1}
+\binom{k+3}{4}x_k.
\end{aligned}
\]
Then both output sequences are log-concave.

For \(x_r=S(j,r)\), direct placement of the repeated-colour copies gives
\[
W_k(3,1^j)=(T_3x)_k,\qquad
W_k(4,1^j)=(T_4x)_k.
\]
Indeed, first choose the partition of the singleton colours into \(r\) blocks. Those blocks are distinguishable by their singleton labels. Distribute some repeated-colour copies among them; the remaining copies form ordinary integer-partition blocks.

For example, in \(T_3\), one new pure block contributes
\[
1+(k-1)+\binom{k}{2}=\binom{k+1}{2},
\]
and two new pure blocks contribute \(k-1\). For \(T_4\), two pure blocks contribute
\[
\binom{k-1}{2}+(k-2)+2=1+\binom{k}{2}.
\]

These formulas agree with every applicable exhaustive row of mass at most 30. Both families were also checked exactly for \(1\le j\le500\). The following proof establishes the unrestricted result.

*Proof for \(T_3\).* Write \(y=T_3x\). At an interior index \(3\le k\le s+1\), normalize \(x_{k-2}=1\), and write
\[
x_{k-3}=\frac{u}{v},\quad
x_{k-1}=v,\quad
x_k=zv^2,
\qquad
0\le u,z\le1,\quad v>0.
\]
Log-concavity gives
\[
x_{k-4}\le\frac{u^2}{v^2},
\qquad
x_{k+1}\le z^2v^3.
\]
Replacing these two entries by their upper bounds can only increase \(y_{k-1}y_{k+1}\). After this replacement, let the determinant be \(D_k\). Exact expansion gives
\[
36v^2D_k=\sum_{i=1}^{6}c_iv^i,
\]
where
\[
\begin{aligned}
c_1={}&36ku(1-u),\\
c_2={}&18\bigl((k-2)(k-1)+6ku-(k+1)(k+2)u^2z\bigr),\\
c_3={}&6\bigl(k(k-1)(2k+5)
 -(k+1)(k+2)(k-6)uz\\
&\hspace{42mm}-(k+1)(k+2)(k+3)(uz)^2\bigr),\\
c_4={}&3(k+1)\bigl(k^2(k+5)+k(k+2)(k-1)z\\
&\hspace{42mm}-2(k-2)(k+2)(k+3)uz^2\bigr),\\
c_5={}&3kz(k+1)(k+2)\bigl((k+1)^2(1-z)+4z\bigr),\\
c_6={}&3kz^2(k+1)^2(k+2).
\end{aligned}
\]

Every coefficient is nonnegative:

- For \(c_2\), set \(z=1\) to obtain a lower bound, then use concavity in \(u\); the endpoint values are \(18(k-2)(k-1)\) and zero.
- For \(c_3\), use concavity in \(uz\in[0,1]\); the endpoint values are \(6k(k-1)(2k+5)\) and \(36\).
- For \(c_4\), set \(u=1\), then use concavity in \(z\); the endpoint values are \(3k^2(k+1)(k+5)\) and \(18(k+1)(k+4)\).
- The other coefficients are visibly nonnegative.

Thus the interior determinant is positive.

For \(k=2\), normalize \(x_1=1\), put \(B=x_2,C=x_3\), and use \(C\le B^2\):
\[
y_2^2-y_1y_3
=(3+4B)^2-(2+6B+10C)
\ge7+18B+6B^2>0.
\]
At the final interior index \(k=s+2\), the determinant is
\[
(x_{s-1}^2-x_{s-2}x_s)
+(s+2)x_{s-1}x_s+\frac{s(s+1)}2x_s^2>0.
\]
This proves preservation and strictness. ∎

*Proof for \(T_4\).* The two low indices can again be treated directly. Normalize \(x_1=1\), and put \(B=x_2,C=x_3,D=x_4\). At \(k=2\),
\[
(4+5B)^2-(4+10B+15C)
\ge12+30B+10B^2>0.
\]
At \(k=3\), if \(B>0\), use
\[
C=uB^2,\qquad 0\le u\le1,\qquad D\le C^2/B.
\]
The determinant is bounded below by
\[
50u^2B^4+(200u-140u^2)B^3
+(40u+65)B^2+42B+8>0.
\]
If \(B=0\), then \(s=1\), and the determinant equals eight.

For \(4\le k\le s+2\), normalize \(x_{k-3}=1\), and write
\[
x_{k-4}=\frac{u}{v},\quad
x_{k-2}=v,\quad
x_{k-1}=zv^2,\quad
x_k=z^2wv^3,
\]
with \(0\le u,z,w\le1\), \(v>0\). When \(z=0\), take \(w=0\). The outside entries satisfy
\[
x_{k-5}\le u^2/v^2,\qquad x_{k+1}\le z^3w^2v^4.
\]
Replace them by those upper bounds, and denote the resulting determinant by \(D_k\).

Here is a compact algebraic certificate for its sign. Define
\[
\begin{array}{lll}
A_3=(k+1)(k+2)(k+3),&
B_3=k^3-12k^2-7k-18,&
C_3=2(k-3)(k^2+2),\\
A_4=(k+1)(k+2)(k+3)(k+4),&
B_4=2(k+1)(k+2)(k+3)(k-6),\\
C_4=k^4+18k^3-49k^2-18k-48,&
D_4=2(k^4-4k^3+17k^2-14k+12),\\
A_5=(k-3)(k+2)(k+3)(k+4),&
B_5=2(k+2)(k+3)(k-4),&
C_5=k(k^3+4k^2+k+18),\\
A_6=3(k^4+4k^3-5k^2-8k+48),&
B_6=2k^4-2k^2+48k,&
C_6=k(k^3+12k^2+5k+6).
\end{array}
\]
Expansion gives
\[
576v^2D_k=\sum_{i=1}^{8}c_iv^i,
\]
with
\[
\begin{aligned}
c_1={}&576(k-1)u(1-u),\\
c_2={}&288\bigl((k-4)(k-1)+(6k-2)u-(k^2+k+2)u^2z\bigr),\\
c_3={}&96\bigl(C_3-B_3uz-A_3w(uz)^2\bigr),\\
c_4={}&24\bigl(D_4+z(C_4-B_4uwz-A_4(uwz)^2)\bigr),\\
c_5={}&24z(k+1)\bigl(C_5+B_5wz-A_5u(wz)^2\bigr),\\
c_6={}&4z^2(k+1)(k+2)\bigl(C_6+B_6w-A_6zw^2\bigr),\\
c_7={}&4kwz^3(k+1)^2(k+2)(k+3)
       \bigl((k+1)(k+2)(1-w)+6w\bigr),\\
c_8={}&4kw^2z^4(k+1)^2(k+2)^2(k+3).
\end{aligned}
\]

For \(k\ge4\), all \(A_i\) are positive. The same elementary endpoint method proves nonnegativity:

| Coefficient | Reduction to endpoint values |
|---|---|
| \(c_2/288\) | Set \(z=1\); concavity in \(u\) gives endpoints \((k-4)(k-1)\), \(0\). |
| \(c_3/96\) | Set \(w=1\); concavity in \(uz\) gives endpoints \(C_3\), \(0\). |
| \(c_4/24\) | Put \(q=uwz\). Relax \(q,z\) to independent members of \([0,1]\). Concavity in \(q\), then linearity in \(z\), gives \(D_4,\ D_4+C_4,\ D_4+C_4-B_4-A_4\). |
| Bracket in \(c_5\) | Set \(u=1\); concavity in \(wz\) gives \(C_5,\ 4(k^2+11k+6)\). |
| Bracket in \(c_6\) | Set \(z=1\); concavity in \(w\) gives \(C_6,\ 6(3k^2+13k-24)\). |

The three \(c_4\) endpoints are
\[
\begin{aligned}
D_4&=2(k^4-4k^3+17k^2-14k+12),\\
D_4+C_4&=(k+1)(3k^3+7k^2-22k-24),\\
D_4+C_4-B_4-A_4&=24(k+1).
\end{aligned}
\]
They are positive for \(k\ge4\); substituting \(k=h+4\) makes their positivity immediate from nonnegative coefficients. The remaining displayed endpoints are nonnegative as well. Thus \(D_k>0\).

At the final interior index \(k=s+3\), the determinant is
\[
(x_{s-1}^2-x_{s-2}x_s)
+(s+2)x_{s-1}x_s+
\left(\frac{s(s+1)}2-1\right)x_s^2.
\]
It is nonnegative for \(s\ge1\), and positive for \(s\ge2\). This completes the proof. ∎

Since Stirling rows are log-concave, the consequences are:

\[
\boxed{W_\bullet(3,1^j)\text{ is strictly log-concave for every }j\ge1;}
\]
\[
\boxed{W_\bullet(4,1^j)\text{ is log-concave for every }j\ge1.}
\]
The second family is strictly log-concave for \(j\ge2\). For \(j=1\),
\[
W_\bullet(4,1)=(1,4,4,2,1),
\]
with equality at the final interior inequality.

The two determinant identities and all endpoint-polynomial signs were additionally checked symbolically in `proof_checks.py`. The written sign arguments above, rather than a finite scan in \(j\), establish the infinite families.

**5. Simple colours: a stronger candidate and counterexamples to tempting substitutes.**

There is a useful positive kernel that avoids summing arbitrary rank rows without additional structure.

Fix a nonempty core shape \(\beta\). For \(r\ge1\), define
\[
K_\beta(k,r)=
\sum_{\alpha\le\beta}
W_{k-r}(\alpha)
\prod_i
\binom{\beta_i-\alpha_i+r-1}{\beta_i-\alpha_i}.
\]
Then
\[
\boxed{
W_k(\beta,1^j)=
\sum_{r=1}^{j}S(j,r)K_\beta(k,r)
\qquad(j\ge1).
}
\]

**PROVED.** Partition the \(j\) singleton colours into \(r\) blocks. These blocks are distinguishable. Leave a submultiset \(\alpha\) for blocks containing no singleton colour, and distribute each remaining colour among the \(r\) distinguishable blocks by stars and bars. This gives exactly the displayed product and sum. ∎

This leads to a precise sufficient assertion:

> **Kernel preservation conjecture.** For every \(\beta\), the map
> \[
> x\longmapsto \left(\sum_{r\ge1}K_\beta(k,r)x_r\right)_k
> \]
> preserves log-concavity for finite nonnegative log-concave inputs supported on positive indices.

Taking \(x_1=1\) and all other entries zero would prove LC for every \((\beta,1)\). Taking \(x_r=S(j,r)\) would prove every singleton extension \((\beta,1^j)\).

This conjecture was tested on all 66 nonempty cores of mass at most eight, each with 118 exact log-concave inputs. The inputs comprised point masses, geometric sequences, and seeded sequences with decreasing rational successive ratios. No failure occurred. For one-colour cores \(1\le a\le16\), an additional 230-input test per core also found no failure. These are finite tests, not a proof of preservation.

The preceding section proves the preservation statement for one-colour cores \(a=3,4\) and inputs positive on \([1,s]\), which is sufficient for the stated hook theorems.

By contrast, the following natural alternatives are **false**.

| Proposed property | Exact counterexample |
|---|---|
| \(W_k(\alpha)/W_{k-1}(\alpha)\) increases under containment | \((3)\le(4)\), \(k=3\): the ratio decreases from \(1\) to \(1/2\). |
| The same property after adding a singleton colour | \((3)\to(3,1)\), \(k=3\): the ratio decreases from \(1\) to \(2/3\). |
| Restricting to at least three colours repairs it | \((8,2,1)\le(8,2,2)\), \(k=9\): the ratio decreases from \(15/33\) to \(59/130\), since \(59\cdot33=1947<1950=15\cdot130\). |
| Singleton addition repairs it when the old shape already has three colours | \((6,1,1)\to(6,1,1,1)\), \(k=7\): \(4/9>21/48\). |
| All summand rows in the singleton recurrence are pairwise synchronized | For \(\alpha=(1,0,0)\le\beta=(1,1,1)\), at \(k=2\), \(W_2(\alpha)W_2(\beta)=0<W_1(\alpha)W_3(\beta)=1\). Both rows are log-concave. |
| Conditioning on the number of distinct block vectors produces LC rows | For \(\lambda=(3,1,1)\), the numbers with exactly two distinct block vectors at \(k=2,3,4\) are \(7,1,1\), so \(1^2<7\cdot1\). |
| The mean number of distinct block vectors increases with block count | For \((2,2,1)\), the mean decreases from \(16/5\) at \(k=4\) to \(3\) at \(k=5\). |

The condition excluding index zero in the preservation conjecture is essential. A point mass at index zero, with core \((4)\), produces the non-log-concave ordinary partition row \((1,2,1,1)\).

**6. Many colours and the distinct-vector refinement.**

Define
\[
A_\lambda(t,z)=
\sum_{\pi\in V_\lambda}t^{|\pi|}z^{d(\pi)}.
\]
Its exact generating function is
\[
\boxed{
\sum_\lambda A_\lambda(t,z)\mathbf x^\lambda
=
\prod_{\mathbf v\ne0}
\left(1+\frac{zt\mathbf x^{\mathbf v}}{1-t\mathbf x^{\mathbf v}}\right).
}
\]
For each vector, either it is unused, or it appears a positive number of times and contributes one to the distinct-vector count. In particular,
\[
P_{\lambda,1}(t)
=
tP_\lambda(t)+
\left.\frac{\partial}{\partial z}A_\lambda(t,z)\right|_{z=1}.
\]

This refinement is exact, but the counterexamples above show why straightforward LC-by-slices or monotone-average arguments do not close the proof.

A second exact description is useful. Let \(H_q(\lambda)\) count partitions with at most \(q\) blocks. If a partition \(\mu\vdash q\) has \(m_r(\mu)\) parts equal to \(r\), and
\[
z_\mu=\prod_r r^{m_r(\mu)}m_r(\mu)!,
\]
Burnside’s lemma on \(q\) block slots gives
\[
\boxed{
H_q(\lambda)=
\sum_{\mu\vdash q}\frac1{z_\mu}
\prod_i
[x^{\lambda_i}]
\prod_{r\ge1}(1-x^r)^{-m_r(\mu)},
\qquad
W_q=H_q-H_{q-1}.
}
\]
This is valid for arbitrary numbers of colours.

Neither formula establishes the desired quadratic inequalities. In particular, an injection on labeled set partitions cannot simply be passed to colour-forgetting orbits: it must be well-defined on orbits and remain injective on those orbits. The one-colour example \((4)\), whose labeled set-partition row is log-concave but whose orbit row is not, rules out any unconditional descent argument.

Sagan’s inductive injection framework is relevant motivation, but its recurrence hypotheses have not been established for this distinct-vector refinement. I do not claim a general injection for \(d\ge3\). [Sagan, *Inductive and injective proofs of log concavity results*](https://users.math.msu.edu/users/bsagan/Papers/Old/iip-pub.pdf).

**7. PROVED: a closed formula for \((2^m,1^j)\).**

Let \(S(n,k)\) have its usual zero extensions and \(S(0,0)=1\). Then
\[
\boxed{
W_k(2^m,1^j)=
\frac1{2^m}
\sum_{r=0}^{m}\binom mr
\sum_{s=0}^{r}\binom rs
\sum_{\ell=0}^{s}
2^{s-\ell}S(s,\ell)\,
S(2m+j-r-s,k-2\ell).
}
\tag{A}
\]
All summands are nonnegative integers before division by \(2^m\).

*Proof.* Temporarily label both copies of each repeated colour. The group \((C_2)^m\) swaps the copies. Consider a group element swapping exactly \(r\) pairs.

In an invariant set partition, nonfixed blocks occur in exchanged pairs. Such a pair of blocks contains only swapped colours, with one copy of each participating colour in each block. Choose the \(s\) participating swapped colours, partition them into \(\ell\) nonempty groups, and choose orientations within each group. The count is
\[
\binom rsS(s,\ell)2^{s-\ell}.
\]
These groups produce \(2\ell\) blocks.

Each of the other \(r-s\) swapped pairs must lie together in a fixed block, so collapse it to a single atom. After removing the \(2s\) atoms belonging to exchanged blocks, there remain
\[
2m+j-r-s
\]
atoms to partition into \(k-2\ell\) fixed blocks. This contributes the final Stirling number. Sum over the \(\binom mr\) group elements and divide by \(2^m\). ∎

There is also a direct graph interpretation:

- blocks are unlabeled vertices;
- each repeated colour is a distinctly labeled edge;
- two copies in the same block give a loop;
- singleton colours are distinct vertex marks;
- vertices with neither an incident edge nor a mark are absent.

Thus these rank numbers count such graphs by number of vertices.

Formula (A) was checked against all 255 exhaustive rows of this form with \(2m+j\le30\). It was then used to verify LC for all **860** shapes with
\[
1\le m+j\le40.
\]
This includes all-twos shapes through \((2^{40})\), of mass 80.

**The general LC theorem for arbitrary \(m,j\) remains unproved here.** Formula (A) is a positive sum of shifted Stirling rows, but that alone does not justify log-concavity. The cases \(m=0\) and \(m=1\) are covered by the squarefree theorem and ANS-191’s \((2,1^j)\) theorem.

**8. Two colours with \(b=1,2,3\): exact formulas and the remaining unimodality problem.**

The finite-core formula gives
\[
\begin{aligned}
\sum_{a,k}W_k(a,1)x^at^k
&=\mathcal P(x,t)\frac{t}{1-x},\\
\sum_{a,k}W_k(a,2)x^at^k
&=\mathcal P(x,t)
\left(\frac{t}{1-x}
+\frac{t^2}{(1-x)(1-x^2)}\right),\\
\sum_{a,k}W_k(a,3)x^at^k
&=\mathcal P(x,t)
\left(\frac{t}{1-x}
+\frac{t^2}{(1-x)^2}
+\frac{t^3}{(1-x)(1-x^2)(1-x^3)}\right).
\end{aligned}
\]

Equivalently, writing
\[
q_3(s)=[x^s]\frac1{(1-x)(1-x^2)(1-x^3)},
\]
one has
\[
W_k(a,1)=\sum_{s=0}^a p(a-s,k-1),
\]
\[
W_k(a,2)=
\sum_{s=0}^a p(a-s,k-1)
+\sum_{s=0}^a\left(\left\lfloor\frac s2\right\rfloor+1\right)p(a-s,k-2),
\]
and
\[
\begin{aligned}
W_k(a,3)={}&
\sum_{s=0}^a p(a-s,k-1)
+\sum_{s=0}^a(s+1)p(a-s,k-2)\\
&+\sum_{s=0}^a q_3(s)p(a-s,k-3).
\end{aligned}
\]

These identities are **PROVED**. Independent exact evaluation found no LC or unimodality failure for
\[
1\le a\le1000,\qquad b=1,2,3.
\]
This is 3,000 parameter pairs, or 2,997 distinct shapes after identifying coordinate permutations.

The formulas do **not** by themselves prove unimodality for all \(a\). They combine ordinary partition rows of different masses and shifted block counts. Their modes need not coincide, and sums of unimodal sequences need not be unimodal.

The literature status of ordinary \(p(n,k)\), as checked here, is:

- **KNOWN:** Szekeres proved unimodality in \(k\) for sufficiently large \(n\). Canfield explicitly states this qualification. This is an eventual theorem, not an explicit all-\(n\) theorem obtained merely from that citation. [Canfield, 1997](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i2r6/pdf/).
- **2026 PREPRINT CLAIM:** Jaideep Sai Padhi’s *A proof of the Auluck–Chowla–Gupta Conjecture*, submitted 8 October 2026, claims the all-\(n\) result, using an analytic argument for \(n\ge10^5\) and finite verification through \(2\cdot10^5\). I read the abstract and relevant introductory statements, but did not audit the proof or execute its certificates. No theorem in this answer relies on that claim. [arXiv:2610.14084](https://arxiv.org/abs/2610.14084).

Even accepting the preprint’s all-\(n\) conclusion would not supply the missing preservation argument for the three displayed mixed-colour formulas.

**9. Sources searched and reproducibility.**

Searches were performed on **2026-12-14 JST**. Recorded clock readings obtained from `TZ=Asia/Tokyo date` included **11:43:25 JST** and the final verification checkpoint **11:52:54 JST**.

The searches included:

- Web/arXiv queries for `multiset partitions rank numbers log concavity unimodality`, `"multiset partitions" "log-concavity"`, `"multiset partitions" "log-concave"`, and `"multiset partitions" "rank" "unimodal"`.
- Queries for Szekeres, Canfield, \(p(n,k)\), cumulative partition counts, and Sagan’s injective proofs.
- OEIS queries for multiset partitions, repeated pairs, and block counts. Relevant inspected results included [A054225](https://oeis.org/A054225), recording bipartite totals and classical references, and [A168604](https://oeis.org/A168604), recording a low-block-count hook specialization. Neither supplied the required general LC theorem.
- GitHub code searches in `the-omega-institute/trureturing` for `multiset partitions log concavity` and `multiset unimodal`, with five returned results per query. Results were pinned to commit `ba809f97beca3b9ea5a4141ecc4b077887db519b`.
- Pull-request searches in `lefttosolve2/open-math-agents` for `"partitions" "unimodality"` and `"multiset partitions"`, again with five returned results per query.

These were bounded searches, not exhaustive proofs of absence. The general LC theorem, the general kernel-preservation assertion above, and the two additional hook-preservation results were **not found in the sources searched**. No MathOverflow or Stack Exchange page or API was fetched; links appearing in search results were not followed.

Principal reproducibility files, all in the assigned working folder, are:

| Purpose | Files |
|---|---|
| Exhaustive rank computation | `ranks.cpp`, `ranks30.jsonl` |
| Arbitrary-precision audit and independent Euler product | `audit.py`, `audit_summary.json`, `failures30.json` |
| Recurrence and finite-core checks | `identity_checks.py`, `identity_checks_summary.json` |
| Small posets, antichains, matchings, Whitney vectors | `posets.py`, `posets8.jsonl` |
| Independent certificate verification | `final_verify.py`, `final_verification.json` |
| Two-colour and twos/ones scans | `families.py`, `two_colour1000.jsonl`, `twos40.jsonl`, `families_summary.json` |
| Hook formulas and symbolic proof certificates | `proof_checks.py`, `proof_checks_summary.json` |
| Failed structural lemmas | `more_checks.py`, `more_checks_summary.json` |
| Kernel-preservation experiments | `core_transforms.py`, `core_transforms_summary.json`, `transform_search.py`, `transform_search.log` |

Priority lowering by `nice` was refused; the computations continued at ordinary priority under the request’s explicit fallback authorization. No Lean process was run, no outward write was made, and the answer file itself was not written.

**Remaining mathematical limits.** This answer establishes the requested audit in the specified finite ranges, proves additional infinite hook families and a universal endpoint inequality, and supplies exact formulas and explicit counterexamples to several proposed proof mechanisms. It does **not** establish LC for arbitrary \((\lambda,1)\), arbitrary \((a,b,1)\), all shapes with three or more colours, or all \((2^m,1^j)\). It also does not prove unimodality for all two-colour shapes with \(b=1,2,3\). Those gaps remain mathematical gaps, not conclusions supplied by the finite computations.