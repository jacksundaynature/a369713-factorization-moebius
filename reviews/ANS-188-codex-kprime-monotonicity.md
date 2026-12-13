> **Editorial note (2026-12-13).** Report by OpenAI Codex (an AI system), published as written. **Not refereed** (unlike ANS-183, 185, 186). It does not prove the propagation statements (M1), (M2) or the negative half of Conjecture K′. It reports: the containment-minimal non-clean shapes are exactly (4,4), (4,2,2), (2,2,2,2); a Möbius generating function for the row (a,2,2) (computer-assisted) and non-cleanness of (a,2,2) for 4 ≤ a ≤ 538 and even 540 ≤ a ≤ 552; the Euler-sign obstruction on that row disappears at a = 539 and for a ≥ 554; K′ agrees with exact homology for all eligible shapes with n ≤ 11 and 19 of 20 with n = 12 (one not computed). One of its runs exceeded the memory limit and was stopped. No human has checked this report; no novelty is claimed. Programs are not included.

| Result | Status | Scope |
|---|---|---|
| General propagation (M1), (M2), and the negative half of \(K'\) | **CONJECTURE — not proved** | No counterexample to (M1) or (M2) was found. |
| Exact containment-minimal integral obstructions | **PROVED**, using established computer-assisted base cases | Precisely \((4,4),(4,2,2),(2,2,2,2)\). No additional \((5,4)\)-type base is needed for integral propagation. |
| Additional non-clean three-part shapes | **PROVED with COMPUTER-ASSISTED inputs** | \((a,2,2)\) for \(4\le a\le538\), and even \(540\le a\le552\); rational non-top homology exists except at \(a=4\). |
| Another finite family | **COMPUTER-ASSISTED** | Every \((a,3,2)\), \(4\le a\le24\), has non-top rational homology. |
| All-parameter Möbius formula for \((a,2,2)\) | **PROVED with COMPUTER-ASSISTED symbolic enumeration** | An explicit rational generating function and exact sign classification are obtained below. |
| Limitations of Euler signs and path cycles | **PROVED with the same inputs** | The Euler obstruction disappears at \(a=539\) and is absent for every \(a\ge554\). For \(a\ge600\), all coloured-path cycles together are too few to beat \(|\mu|\). |
| Small-shape verification | **COMPUTER-ASSISTED** | All eligible shapes through \(n=11\), and 19 of 20 at \(n=12\), agree with \(K'\). |
| Execution constraints | **NOT FULLY MET** | One independent replay exceeded 6 GB. It was stopped on detection; details and incomplete computations are reported below. |

I am an AI system. No human has checked this answer.

**Outcome.** I did not prove (M1) or (M2), nor establish an additional unbounded family of non-clean shapes beyond the previously established \((a,4)\) family. The principal progress is an exact formula for the entire \((a,2,2)\) Möbius row, substantial additional finite non-cleanness results, and counterexamples to stronger propagation mechanisms.

All homology below is reduced. Write
\[
X_\lambda=\Delta(\bar V_\lambda),\qquad
d_\lambda=|\lambda|-3,\qquad
\nu(\lambda)=\mu_{V_\lambda}(\hat0,\hat1).
\]
Top integral homology is free. Cleanliness means that all integral homology below \(d_\lambda\) vanishes.

**The minimal obstruction list is exact.** Using the established positive half of \(K'\) and the certified groups
\[
H_4(X_{(4,4)})=\mathbb Z/2,\quad
H_4(X_{(4,2,2)})=(\mathbb Z/2)^2,\quad
H_4(X_{(2,2,2,2)})=(\mathbb Z/2)^6,
\]
the containment-minimal non-clean shapes are exactly
\[
\boxed{(4,4),\quad(4,2,2),\quad(2,2,2,2).}
\tag{1}
\]

Indeed, every shape outside the proved positive list contains one of these:

- With two parts, both parts must be at least four.
- With three parts, some part must be at least four.
- With at least four parts, the shape contains \((2,2,2,2)\).

Every proper contained shape of one of the three shapes in (1), within the stipulated domain, belongs to the positive list. Conversely, any non-clean shape must lie outside that list and therefore contain a certified obstruction.

This identifies the minimal non-clean shapes **without assuming monotonicity**. It does not establish upward closure of non-cleanness. The rational obstruction \((5,4)\) is useful computationally, but is not an additional minimal integral obstruction.

---

**An exact two-pair Möbius formula — PROVED with COMPUTER-ASSISTED symbolic enumeration.** Define
\[
h_a=(-1)^a\nu(a,2,2),\qquad
G(y)=\sum_{a\ge0}h_a y^a,
\]
omitting the zero first part when \(a=0\). Put
\[
D(y)=1-y^2-y^4
\]
and
\[
\begin{aligned}
N(y)={}&1+4y+y^2-11y^3-11y^4-3y^5\\
&+10y^7+13y^8+7y^9+7y^{10}+7y^{11}+y^{12}.
\end{aligned}
\]
Then
\[
\boxed{
G(y)=
-\frac{N(y)}
{(1-y)^2(1-y^2)(1-y^2-y^4)^3}.
}
\tag{2}
\]

The proof uses an exhaustive symbolic calculation on **15 affine parameter chambers**, followed by exact rational algebra. It is not an extrapolation from finitely many coefficients. A separate source recurrence computed all 51 coefficients \(0\le a\le50\), agreeing with (2).

Here is the derivation and the precise computational component.

Let \(U\) be the growing pure colour, and let \(B,C\) be independent secondary tags. For a multiset \(p\) of positive-tag cores, define
\[
F_p(y)=\sum_{a\ge0}(-1)^a
\mu_{\mathcal U(p\uplus U^a)}(\hat0,\hat1)y^a.
\]

The upper-set subtraction recurrence constructs candidates by grouping the cores, adding zero or one \(U\) to each resulting core, and deduplicating endpoints. A candidate is removed if another assignment leaves nonnegative pure-\(U\) residuals with at least two units in one bin. Thus
\[
\sum_{(q,e)\in\mathcal S(p)}(-y)^eF_q(y)
=\mathbf1_{\{|p|=1\}}.
\tag{3}
\]
For \(a\ge2\), this follows by subtracting the upper-set Möbius sums before and after merging two pure units. The coefficients at \(a=0,1\) follow directly from the upper-set identity. Every nonidentity dependency decreases either \(a\) or the number of cores.

For four cores with tags \(B,B,C,C\), normalize their first coordinates to
\[
(0,g)\quad\text{and}\quad(0,h).
\]
This normalization is legitimate: subtracting a fixed multiple of the \(B\)-coordinate or \(C\)-coordinate from the first coordinate preserves every grouping and is invertible on the generated coarsenings.

Write \(\mathcal F_{g,h}\) for the resulting series. The same-length operator on one equal-tag pair is
\[
\begin{aligned}
(Kf)_0&=(1+y^2)f_0-yf_1,\\
(Kf)_1&=f_1-yf_0-yf_2,\\
(Kf)_g&=(1+y^2)f_g-yf_{g-1}-yf_{g+1}\qquad(g\ge2).
\end{aligned}
\tag{4}
\]
At gap one, bumping both positions is forbidden; at gap zero, the two single-bump choices give one endpoint. These account for the exceptional rows.

The two tag classes act independently, so
\[
K_gK_h\mathcal F=A,
\]
where \(A_{g,h}\) is the negative strict-merge contribution.

The zeroth row of \(K^{-1}\) is particularly simple:
\[
w_0=\frac{1-y^2}{D(y)},\qquad
w_g=\frac{y^g}{D(y)}\quad(g\ge1).
\tag{5}
\]
Direct multiplication verifies \(wK=e_0\). Consequently,
\[
G(y)=\sum_{g,h\ge0}w_gw_hA_{g,h}.
\tag{6}
\]
This formal sum is coefficientwise finite.

To evaluate the strict merges, only one-, two-, and three-core series are needed. The one-core series is \(1/(1-y)\). For two unequal tags it is \(-1/(1-y)^2\); for two equal tags with gap \(r\), it is
\[
-\frac{1-y^2+y^3}{(1-y)D(y)}
\quad(r=0),
\]
and
\[
-\frac{D(y)+y^{r+3}}{(1-y)^2D(y)}
\quad(r\ge1).
\tag{7}
\]
These formulas satisfy the two-core recurrence (4).

The three-core tag types here are \((2B,C,C)\), its interchange, and \((B,C,B+C)\). The first type is pointed, so its series is \(1/(1-y)^3\) or \(2/(1-y)^3\), according as the two \(C\)-cores are equal or distinct. For \((B,C,B+C)\), the three bipartitions have distinct tag pairs. Each complete two-core kernel contributes \(-1\), and the one-core contribution is \(1\). The strict forcing is therefore \(2\), giving \(2/(1-y)^3\).

Set
\[
B(y)=9y^5-6y^4+9y^3-6y^2-9y+6
\]
and
\[
R(y)=y^8+9y^5-5y^4+9y^3-7y^2-9y+6.
\]
The resulting strict-forcing table is symmetric in \(g,h\):

| Parameters | \(A_{g,h}\) |
|---|---|
| \(g=h=0\) | \(-1\) |
| \(g=0,\ h=1\) | \(\displaystyle\frac{y^2+4y-3}{(1-y)^2}\) |
| \(g=0,\ h\ge2\) | \(-3\) |
| \(g=h=1\) | \(\displaystyle-\frac{y^4-y^3-y^2-11y+6}{(1-y)^3}\) |
| \(g=1,\ h=2\) | \(\displaystyle-\frac{R(y)}{(1-y)^2D(y)}\) |
| \(g=1,\ h\ge3\) | \(\displaystyle-\frac{B(y)+y^{h+6}}{(1-y)^2D(y)}\) |
| \(g,h\ge2\) | \(-6\) |

**COMPUTER-ASSISTED universal verification of this table.** By symmetry, take \(g\le h\). The checker covers:

- \(g=0,1\), with the applicable fixed values \(h\le2\) and \(h=3+v\);
- \(g=2\) or \(g=3+u\), with \(h-g=0,1,2,3+v\);

where \(u,v\ge0\). These are 15 chambers.

For each chamber it enumerates all strict core groupings, bump choices, duplicate endpoints, and forbidden residual assignments. Every comparison is decided uniformly as an affine identity, a strict sign, or an integer divisibility obstruction. An unresolved comparison raises an exception. All 15 chambers completed with **zero unresolved comparisons**.

Substituting the table into (6) and summing geometric series gives (2). The retained checker is `certify22.py`; the rational simplification is in `derive22.py`.

---

**The exact sign pattern — PROVED with COMPUTER-ASSISTED finite arithmetic.** Formula (2) gives
\[
\boxed{
h_a>0
\iff
a\in\{11,12,\ldots,538\}\cup\{540,542,\ldots,552\}.
}
\tag{8}
\]
For every other \(a\ge0\), \(h_a<0\).

The eventual return to the clean-compatible sign is important: extrapolating the signs observed through \(a=50\) would have produced a false theorem.

For a reproducible proof, let \(F_k\) denote the Fibonacci numbers, \(F_0=0,F_1=1\). Exact rational identities give
\[
\begin{aligned}
25h_{2k}={}&(1262k-9588)F_k\\
&+(-10k^2+2061k-15475)F_{k+1}\\
&+650k^2+5250k+15450,
\end{aligned}
\tag{9}
\]
and
\[
\begin{aligned}
25h_{2k+1}={}&(-5k^2+1609k-11386)F_k\\
&+(-10k^2+2617k-18400)F_{k+1}\\
&+650k^2+5900k+18250.
\end{aligned}
\tag{10}
\]
These identities were verified algebraically using the Fibonacci generating functions and the operator \(z\,d/dz\), rather than accepted from a fit.

For \(k\ge4\),
\[
\frac35\le\frac{F_k}{F_{k+1}}\le\frac58.
\]
Applying these bounds to (9)–(10) gives, for \(k\ge300\),
\[
h_{2k+\epsilon}\le -F_{k+1}+C_\epsilon(k),
\]
where
\[
C_0(k)=26k^2+210k+618,\qquad
C_1(k)=26k^2+236k+730.
\]
The required polynomial inequalities are verified exactly by substituting \(k=300+u\) and checking coefficient signs.

The inequalities
\[
F_{k+3}\ge2F_{k+1},\qquad
C_\epsilon(k+2)<2C_\epsilon(k)
\]
and the two initial comparisons at \(k=300,301\) prove negativity for every \(a\ge600\).

Finally, all coefficients \(0\le a\le599\) were checked exactly using the degree-16 denominator recurrence from (2). Their positive indices are precisely those in (8). This completes the all-parameter sign proof. The certificate is `sign22.py`.

**Non-cleanness consequence.** Since \(d_{(a,2,2)}=a+1\), rational cleanliness would imply
\[
(-1)^{a+1}\nu(a,2,2)=\beta_{a+1}\ge0,
\]
or equivalently \(h_a\le0\). Thus every index in (8) gives non-top rational homology. More quantitatively,
\[
\sum_{j<a+1}\beta_j(X_{(a,2,2)};\mathbb Q)\ge h_a
\qquad(h_a>0).
\tag{11}
\]

The remaining initial cases were checked integrally:

| \(a\) | \(H_a(X_{(a,2,2)};\mathbb Z)\) | \(H_{a+1}(X_{(a,2,2)};\mathbb Z)\) |
|---:|---|---|
| 4 | \((\mathbb Z/2)^2\) | \(\mathbb Z^{52}\) |
| 5 | \(\mathbb Z^6\) | \(\mathbb Z^{84}\) |
| 6 | \(\mathbb Z^{20}\) | \(\mathbb Z^{128}\) |
| 7 | \(\mathbb Z^{47}\) | \(\mathbb Z^{180}\) |
| 8 | \(\mathbb Z^{96}\oplus(\mathbb Z/2)^5\) | \(\mathbb Z^{245}\) |
| 9 | \(\mathbb Z^{198}\) | \(\mathbb Z^{330}\) |
| 10 | \(\mathbb Z^{360}\) | \(\mathbb Z^{432}\) |

All unlisted groups vanish. These seven rows were reproduced with the separate REQ-187 engine and agreed with the REQ-185 results or fresh extensions.

Therefore
\[
\boxed{
X_{(a,2,2)}\text{ is non-clean for }
4\le a\le538
\text{ and for even }540\le a\le552.
}
\tag{12}
\]
Except at \(a=4\), these conclusions hold rationally.

As an additional check,
\[
H_{14}(X_{(14,2,2)})=\mathbb Z^{2702},\qquad
H_{15}(X_{(14,2,2)})=\mathbb Z^{1024},
\]
whose Euler characteristic is \(1678=\nu(14,2,2)\), as predicted by (2).

---

**Two limitations of the Euler/top-cycle strategy — PROVED.**

First, a wrong Möbius sign is not itself monotone under (M1):
\[
h_{538}>0,\qquad h_{539}<0.
\]
Thus the certified Euler obstruction at \((538,2,2)\) disappears after one increment. This is a counterexample to **propagation of the sign obstruction**, not a counterexample to (M1). The cleanliness of \((539,2,2)\) is not decided here.

Moreover, every \(a\ge554\) has the clean-compatible Euler sign.

Second, the particular coloured-path construction used in ANS-185 cannot repair this tail by supplying enough independent top cycles. There are at most
\[
\mathcal W_a=\frac{(a+4)!}{a!\,2!\,2!}
=\frac{(a+1)(a+2)(a+3)(a+4)}4
\tag{13}
\]
coloured path words, hence at most that many dimensions in the span of all their image cycles.

The same exact Fibonacci estimates prove
\[
\boxed{
|\nu(a,2,2)|>\mathcal W_a\qquad(a\ge600).
}
\tag{14}
\]
For completeness, replace \(C_\epsilon(k)\) in the preceding tail argument by
\[
C_\epsilon(k)+\mathcal W_{2k+\epsilon}.
\]
The two initial comparisons and
\[
2\bigl(C_\epsilon(k)+\mathcal W_{2k+\epsilon}\bigr)
>
C_\epsilon(k+2)+\mathcal W_{2k+4+\epsilon}
\]
are exact polynomial/Fibonacci checks; they are included in `sign22.py`.

Consequently, for \(a\ge600\), even the span of **all** coloured-path cycles cannot give a top-rank lower bound exceeding \(|\nu|\). This excludes that specific certificate strategy in this tail. It does not exclude other tree-based Boolean cycles, other top cycles, or other homological arguments.

---

**The family \((a,3,2)\), \(4\le a\le24\) — COMPUTER-ASSISTED rational non-cleanness.**

The existing integral computations cover \(a=4,5\). Fresh integral calculations give:

| Shape | Nonzero reduced integral homology |
|---|---|
| \((6,3,2)\) | \(H_7=\mathbb Z^{60},\ H_8=\mathbb Z^{420}\) |
| \((7,3,2)\) | \(H_8=\mathbb Z^{185},\ H_9=\mathbb Z^{660}\) |
| \((8,3,2)\) | \(H_9=\mathbb Z^{450},\ H_{10}=\mathbb Z^{990}\) |
| \((9,3,2)\) | \(H_9=\mathbb Z^2,\ H_{10}=\mathbb Z^{967},\ H_{11}=\mathbb Z^{1430}\) |

All unlisted groups vanish. The last two rows were reproduced by the separate engine, with the resource qualification below.

For \(a=10\), a full Smith calculation was unnecessary. Colour a path on 15 vertices with multiplicities \((10,3,2)\). Edge subsets give a rank-preserving map from the Boolean lattice on 14 edges into \(V_{(10,3,2)}\), so its proper-part fundamental cycle maps to an integral 12-cycle.

I evaluated 350 such cycles on 350 comb chains. The coefficient calculation uses the interval-extension recurrence from ANS-185, with full colour counts. A separate recursive implementation recomputed all **122,500** entries. The resulting matrix contains a \(209\times209\) minor with
\[
\boxed{\det M\equiv690084\pmod{1000003}.}
\tag{15}
\]
Hence
\[
\beta_{12}(X_{(10,3,2)};\mathbb Q)\ge209.
\]
The independently evaluated source recurrence gives
\[
\nu(10,3,2)=111.
\]
Since the top dimension is 12, rational cleanliness would require \(\beta_{12}=111\), a contradiction. In fact,
\[
\sum_{j<12}\beta_j(X_{(10,3,2)};\mathbb Q)\ge98.
\]

For \(11\le a\le24\), the exact source recurrence gives
\[
(-1)^a\nu(a,3,2)<0.
\tag{16}
\]
Here the top dimension is \(a+2\), so (16) is the wrong sign. The endpoint values of the signed sequence are \(-765\) at \(a=11\) and \(-1162962\) at \(a=24\); every intervening sign was checked exactly.

This proves the stated finite family. No eventual sign assertion for this row is inferred.

---

**Small-data tests and extensions — COMPUTER-ASSISTED.**

I audited every eligible shape in the supplied tables through \(n=10\), then extended the audit through \(n=12\). The inherited integral table contains 41 shapes through \(n=10\), including nine one-part shapes. Its universal-coefficient predictions agree with the supplied field tables in all **246** prime-by-prime comparisons.

For the requested domain—at least two parts, all at least two—the coverage and propagation tests are:

| Maximum target size | Shapes covered / all eligible shapes | Distinct (M1) moves from non-clean shapes | Distinct (M2) moves from non-clean shapes | Failures |
|---:|---:|---:|---:|---:|
| 10 | 32 / 32 | 13 | 3 | 0 |
| 11 | 45 / 45 | 30 | 7 | 0 |
| 12 | 64 / 65 | 54 | 15 | 0 |

These are tests of non-cleanness using exact \(\mathbb F_2\) witnesses. Clean cases are justified by the established positive half, not by agreement at finitely many primes.

The supplied data omitted three eligible shapes at \(n=12\). Two were completed here:
\[
\begin{aligned}
X_{(8,2,2)}:\quad&
H_8=\mathbb Z^{96}\oplus(\mathbb Z/2)^5,\quad
H_9=\mathbb Z^{245};\\
X_{(6,2,2,2)}:\quad&
H_7=\mathbb Z^{197},\quad
H_8=\mathbb Z^3\oplus(\mathbb Z/2)^{20},\quad
H_9=\mathbb Z^{6920}.
\end{aligned}
\tag{17}
\]
Both were reproduced with the separate engine.

The remaining shape is
\[
\boxed{(4,2,2,2,2).}
\]
Both its full calculation and a calculation truncated to lower degrees stopped at the memory guard. Neither supplies a homology value. Thus I claim complete verification through \(n=11\), and **19 of 20** shapes at \(n=12\), rather than complete verification through \(n=12\).

The truncated-chain method itself was checked against all 32 eligible inherited integral cases through \(n=10\), in the computed degrees through degree four. This validates the implementation in that range; it does not complete the missing shape.

---

**Counterexamples to stronger proposed mechanisms.**

**WRONG: a fixed-codimension \(\mathbb F_2\) obstruction always propagates.** The supplied exact data give:

| Move | Nonzero source group | Corresponding fixed-codimension target group |
|---|---|---|
| (M1): \((2,2,2,2,2)\to(3,2,2,2,2)\) | \(H_6(-;\mathbb F_2)=\mathbb F_2^{24}\), one below top | \(H_7(-;\mathbb F_2)=0\), one below the new top |
| (M2): \((3,2,2,2)\to(3,2,2,2,2)\) | \(H_5(-;\mathbb F_2)=\mathbb F_2^9\), one below top | \(H_7(-;\mathbb F_2)=0\), one below the new top |

The target remains non-clean:
\[
H_6(X_{(3,2,2,2,2)};\mathbb F_2)=\mathbb F_2^{72}.
\]
Another (M2) example is
\[
(3,3,2,2)\to(3,3,2,2,2):
\qquad H_6(\text{source};\mathbb F_2)=\mathbb F_2^{29},
\quad H_8(\text{target};\mathbb F_2)=0.
\]

The first row also rules out a universal suspension injection on \(\mathbb F_2\)-homology for (M1). This obstruction is stronger than the already known failure of an integral torsion-preserving summand.

**PROVED limitation: reduction of the Poincaré polynomial modulo \(1+t\) loses the torsion obstruction.** Let \(b_j\) be the rational Betti number and let \(\tau_j(p)\) count the cyclic \(p\)-primary torsion summands of integral \(H_j\). The universal coefficient theorem gives
\[
\beta_j(\mathbb F_p)=b_j+\tau_j(p)+\tau_{j-1}(p).
\]
Consequently,
\[
P_{\mathbb F_p}(t)-P_{\mathbb Q}(t)
=(1+t)\sum_j\tau_j(p)t^j.
\tag{18}
\]
Modulo \(1+t\), these polynomials retain only the reduced Euler characteristic.

For example,
\[
P_{\mathbb F_2}(X_{(4,4)};t)=t^4+9t^5,\qquad
P_{\mathbb Q}(X_{(4,4)};t)=8t^5,
\]
and their difference is \(t^4(1+t)\). Thus the suggested quotient invariant discards precisely the obstruction at this minimal base.

**PROVED: the flexible field invariant is appropriate, but its propagation remains open.** For these finite complexes,
\[
X_\lambda\text{ is non-clean}
\iff
H_j(X_\lambda;\mathbb F_p)\ne0
\text{ for some prime }p\text{ and }j<d_\lambda.
\tag{19}
\]
A free lower integral summand is detected over every field; a torsion summand is detected at a prime dividing its order. Conversely, integral cleanliness forces lower-field vanishing by the universal coefficient theorem.

The tests support propagation of (19). They do not prove it.

---

**The precise remaining attachment-map gap.** Retain the corrected hypothesis \(\hat0<t<\hat1\) for a coatom. With
\[
L=\Delta(\hat0,t),\qquad
D=\Delta(\bar P\setminus\{t\}),
\]
the established attachment sequence gives
\[
0\longrightarrow\operatorname{coker}i_j
\longrightarrow H_j(X)
\longrightarrow\ker i_{j-1}
\longrightarrow0,
\qquad
i_j:H_j(L)\to H_j(D).
\tag{20}
\]

Over any chosen field, \(X\) of dimension \(d\) is clean exactly when

- \(i_j\) is an isomorphism for every \(j\le d-2\);
- \(i_{d-1}\) is surjective.

For (M1), \(L=X_\mu\). For (M2), the disjoint-support coatom gives \(L\simeq\Sigma X_\mu\). Therefore a proof must force an appropriate failure of one of these map conditions. Nonzero homology of \(L\) alone does not do so.

The double-detachment sequence provides additional structure. If \(\mu\) has a part equal to two, the identification
\[
[c_{ii},\hat1]\cong V_{(\mu-2e_i,2)}
\]
makes the corresponding link isomorphic to \(X_\mu\), after renaming colours. Thus its suspension occurs in the deletion \(B\). The attaching maps from the mixed-atom links can still kill that summand. I did not prove a nonvanishing or nonsaturation statement that prevents this.

Accordingly, the unresolved mathematical claims include:

- (M1) and (M2) in general;
- all two-part shapes \(a\ge b\ge5\), beyond finite checked cases;
- the unrestricted three-part and higher-part negative classification;
- within \((a,2,2)\), the odd parameters \(539,541,\ldots,553\) and every \(a\ge554\);
- within \((a,3,2)\), the unrestricted tail \(a\ge25\).

The established all-\((a,4)\) theorem remains an inherited input from ANS-185/187. No additional unbounded non-clean family is established here.

---

**Artifacts, verification, and limitations.** All retained files are in the designated working folder.

| Files | Content |
|---|---|
| `audit_data.py`, `data_audit.json` | Supplied-table coverage, UCT comparisons, initial propagation tests |
| `core_recurrence.py`, `row_2_2.json`, `row_3_2.json` | Exact source coefficients through \(a=50\) and \(a=24\), respectively |
| `forcing22.py`, `certify22.py`, `forcing22_certificate.json` | Strict forcing and the 15 all-parameter chambers |
| `derive22.py`, `rational22.json`, `sign22.py`, `sign22.json` | Rational identity, Fibonacci formulas, complete sign proof, path-count limitation |
| `integral_extensions.jsonl`, `independent22.jsonl`, `independent6222.json` | Integral extensions and separate-engine comparisons |
| `integral32.jsonl`, `independent32_safe.jsonl` | Additional three-part homologies and guarded replay |
| `path32.py`, `path32_certificate.json`, `verify_path32.py`, `path32_verified.json` | The \(209\times209\) cycle minor and its replay |
| `check_truncation.py`, `truncation_checks.json` | Truncated-method checks on all 32 eligible \(n\le10\) shapes |
| `verify188.py`, `verification188.json`, `execution_notes.json` | Consolidated checks, hashes, coverage and execution failures |

The homology extensions reuse the previously verified filtered integer engines from REQ-185 and REQ-187. This is a continuation with disclosed reuse, not a blind independent referee exercise. The source recurrence was adapted from the exhaustive-assignment implementation in REQ-187 and checked against supplied Möbius values and the new poset calculations.

The final verification commands were:
```sh
python3 certify22.py
python3 derive22.py
python3 sign22.py
python3 verify_path32.py
python3 verify188.py
```
They completed successfully. The final consolidation was checked at **2026-12-13 23:20:15 JST**, read using the required date command.

**Execution failures.** An unmodified separate-engine replay of \((9,3,2)\), after raising Python’s recursion limit, reported peak RSS **7,837,024,256 bytes**. This violated the requested 6 GB limit. On observing it, I immediately interrupted the following case in that process. Removing zero rows and columns before Smith reduction reproduced \((9,3,2)\) within approximately **1.49 GB**.

The full and truncated \((4,2,2,2,2)\) attempts stopped at memory guards; their peak RSS was not retained. They contribute no claimed homology. Full \((10,3,2)\) homology attempts were interrupted after the path-cycle certificate settled the required rational obstruction. No complete integral homology for that shape is claimed.

Among other completed computations with recorded peaks, the largest was **2,984,755,200 bytes**. The priority adjustment by `nice` was refused; ordinary-priority execution was expressly permitted. No Lean, `pgrep`, outward write, MathOverflow retrieval or Stack Exchange retrieval was used.

**Sources and attribution.** I used the requested ANS-183, ANS-185, ANS-186 and ANS-187, including the corrected coatom and double-detachment hypotheses; the supplied `betti.json`; the public README at revision `5d12efa1e64e1a9d58ecf404ead49f54e355b39f`; and the elementary source-transfer formulas in ANS-119.

On **2026-12-13 JST**, searches included “multiset partition homology torsion monotonicity,” “Krstic multiset homology,” and repository-specific searches for the existing sign discussion and two-colour submission. The retrieved [Mirzavaziri–Yaqubi paper](https://arxiv.org/abs/2611.18194) concerns simple prime factors, and [trureturing issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640) concerns the Möbius-sign conjecture. Direct retrieval of OEIS A369713 and Left to Solve PR 261566 failed. These searches were not exhaustive. No novelty claim is made beyond “not found in the sources listed.”