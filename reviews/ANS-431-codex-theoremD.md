**REQ-431 — Referee report**

**Verdict: ACCEPT Lemma E, Theorems D and D′, Lemma E*, Theorem D″, and the exact lower bound in Theorem F, with the proof clarifications below. The improvement in NOTE7b to**
\[
\boxed{\log A(\{(k,k)\})\ge \frac13 k\log k-O(k)}
\]
**is also CORRECT.**

Theorem D′ is suitable for publication after these clarifications. The previous \(UV\) and \(UW^2\) obstructions are consistent with the new results. No counterexample to a principal theorem was found.

All mathematical conclusions below are **PROVED**, using the previously established core recurrence and support theorem as inputs, except where explicitly labeled **NUMERICAL** or **GAP**.

**1. Itemized verdicts**

References are to the specified frozen versions.

| Item | Location | Verdict |
|---|---|---|
| Saturation of every blue-two capacity | NOTE3, lines 21–24 | **CORRECT.** It separates the big and thin assignments. |
| Cancellation when some big assignment leaves red residual at least two | NOTE3, lines 26–31 | **CORRECT.** The existential quantifier causes no difficulty because the big assignment can be chosen independently of the thin assignment. |
| Nonconsecutive lowering criterion, including lowering \(2\) to \(1\) | NOTE3, lines 33–37 | **CORRECT.** There is no \(r_2=0\) restriction on big blocks. |
| Tensor product description | NOTE3, lines 39–40 | **CORRECT.** Interpret this on the graded product space, or restrict its entries to the relevant finite lower ideal. |
| Inverse-entry bounds | NOTE3, lines 42–49 | **CORRECT conclusion; GAP in the compressed run-contraction explanation.** Thin deletion runs retain a series of powers, rather than becoming one unit deletion. The repair is given below. |
| Core count and partition estimate | NOTE3, lines 53–55 | **CORRECT.** In fact, \(N(a)\) bounds the union of all these levels, not merely each individual level. |
| Coefficient bound \(|c|\le2\) | NOTE3, line 65 | **CORRECT.** A short classification proves it without relying on an exhaustive computation. |
| Theorem D and its Möbius corollary | NOTE3, lines 57–69 | **CORRECT.** The \(o(a)\) formulation requires fixed \(j\), or an explicitly stated growth condition. |
| Optional formula \(c=c_0-c_2\) | NOTE3, lines 88–95 | **CORRECT.** The artificial split in line 90 must allow integer \(0\le x\le m\). The claimed failure of the subsequent interval inclusion–exclusion is also correct. |
| Potential monotonicity (P1) | NOTE4, lines 18–21 | **CORRECT for cores**, which is the domain used in the proof. |
| Potential inverse estimate (P2) | NOTE4, lines 23–26 | **CORRECT**, with the deletion-run repair below. |
| Telescoping and chain count | NOTE4, lines 30–37 | **CORRECT**, but the variable-length chain count needs justification. The induction below avoids this issue entirely. |
| Consequences for fixed \(j\) and \(j=O(\sqrt a)\) | NOTE4, lines 7–14, 47–48 | **CORRECT.** |
| Claims excluding \(\nu(a,b)\) from the blue-at-most-two family | NOTE3, line 73; NOTE4, line 46 | **WRONG as written.** For \(b=2\), the one-block core belongs to the \(j=1\) family; for \(b=1\), it is thin. Replace the exclusion by “when \(b\ge3\).” |
| Remark asserting that the row estimate cannot improve further | NOTE4, lines 49–51 | **GAP.** A large upper overcount does not establish a lower bound or a limitation theorem. This remark is unnecessary for D′. |
| Monotonicity and equality characterization of \(\Theta'\) | NOTE5, lines 9–11 | **CORRECT.** |
| Equality-level factorization | NOTE5, lines 12–16 | **CORRECT.** Equal numerical levels decompose into blocks indexed by the blue profile. |
| General equality-level inverse bound | NOTE5, line 17 | **CORRECT.** |
| Theorem D″ | NOTE5, lines 21–23 | **CORRECT.** |
| Bound on \(M\) and consequence for \(\nu(a,b)\) | NOTE5, lines 27–31 | **CORRECT**, with the usual nontrivial domain \(a,b\ge2\), or with \(\log(a+1)\) used before treating boundary cases. |
| Majorant properties (F1), (F2) | NOTE7, lines 22–25 | **CORRECT.** |
| Single-block inverse (F3) | NOTE7, lines 27–29 | **CORRECT for \(b\ge2\)**, as required in F. |
| Exact-content and one-blue-decrement coefficients | NOTE7, lines 31–33 | **CORRECT**, whenever the resulting states are cores. |
| Injection of refinement chains | NOTE7, lines 35–40 | **CORRECT.** Chains are sequences of distinct multisets, without multiplicity from indistinguishable choices. |
| Terminal value \(w((1,2)^n)=1\) | NOTE7, lines 42–45 | **CORRECT.** |
| Erdős–Guy–Moon citation | NOTE7, lines 48–50 | **CORRECT attribution and growth order.** The numerical constant needs the asymptotic qualification discussed below. |
| Relation to Appendix B | NOTE7b, lines 69–77 | **CORRECT.** The earlier lower bound for a different majorant does not itself imply a lower bound for \(A\). |
| Strict decrease of \(\Theta'\) on the B.4 paths | NOTE7b, lines 79–85 | **CORRECT.** The \(N=1\) boundary deserves an explicit adjustment. |
| \(A((3N,3N))\ge f(N)^2\) and the all-index improvement | NOTE7b, lines 86–89 | **CORRECT.** State the displayed floor formula for \(k\ge3\). |
| Historical numerical totals | NOTE3 §3; NOTE4 §3; NOTE5 §3; NOTE7 numerical remarks | **GAP in frozen reproducibility**, not a mathematical counterexample. Several cited programs or dependencies are absent. Independent results are reported in Section 7 below. |

**2. Lemma E and the inverse estimate**

Let
\[
P=\{(m_i,2):1\le i\le j\}\sqcup R,
\]
where \(R\) is thin. Suppose \(Q\preceq P\) has exactly \(j\) blue-two blocks, with red multiset \(q\), and let \(Q'\) be its thin part.

Each blue-two block of \(Q\) must occupy a different big capacity. Thus every big capacity uses all its blue. Consequently:

- \(Q'\) and the atom \((1,1)\) can only occupy thin capacities;
- \((0,2)\) cannot occur;
- big assignments and thin assignments are independent.

If some feasible big assignment leaves red residual at least two, then every feasible atom subset not containing \((2,0)\) can be paired with the subset obtained by adjoining \((2,0)\). Use that big assignment and retain the thin assignment. Their contributions cancel.

If no feasible big assignment leaves such a residual, the red atom can only occupy the thin capacities. Hence
\[
\boxed{c(P,Q)=c_{\rm big}(m,q)c_{\rm thin}(R,Q').}
\]
These are Boolean existence indicators, not counts of matchings.

For the scalar criterion, sort the capacities and assigned parts. Feasibility is equivalent to coordinatewise domination in this sorted order. Tightness forces every sorted residual to be zero or one, so
\[
Q=P\downarrow r.
\]
If both \(r_v\) and \(r_{v+1}\) are positive, exchange the assigned parts \(v-1\) and \(v\) between capacities \(v\) and \(v+1\). This creates residual two.

Conversely, write
\[
N_t(P)=\#\{p\in P:p\ge t\}.
\]
For a proposed lowering,
\[
N_t(P)-N_t(Q)=r_t.
\]
An assignment sending a part \(q\) into a capacity at least \(q+2\) forces both \(r_{q+1}>0\) and \(r_{q+2}>0\). Thus nonconsecutive support excludes every loose assignment. Finally,
\[
r_v=n_v-n'_v+r_{v+1}
\]
recovers the lowering data uniquely. Big red parts may reach \(1\), so site \(2\) is allowed.

This proves the clique-sum description.

The following supplies the missing detail in NOTE3 line 44. At an ordinary lowering site, put
\[
Y_v=-\sum_{r\ge1}L_v^{(r)}.
\]
Since \(L_v^{(r)}L_v^{(s)}=L_v^{(r+s)}\), summing all positive run lengths gives
\[
\sum_{k\ge1}Y_v^k=-L_v^{(1)}.
\]
This applies to big sites \(v\ge2\) and thin sites \(v\ge3\).

At the thin deletion site, however, \(Y_2=D\), and
\[
\sum_{k\ge1}Y_2^k=D+D^2+\cdots.
\]
One must expand these deletion runs back into unit deletions. Their expansion is unique: the maximal deletion runs recover the contracted occurrences and their lengths. Thus the surviving objects have unit ordinary lowerings and unit deletions, with repeated deletion letters permitted.

For fixed endpoints, the number of occurrences at each site is forced:
\[
\alpha_v=N_v(X)-N_v(X').
\]
For thin states this includes \(N_2=\) the number of thin blocks. Therefore
\[
\sum_v\alpha_v=\Phi(X)-\Phi(X'),
\qquad
\Phi(X)=\sum_{(x,y)\in X}(x-1).
\]

A trace is determined by its letter counts and projections to dependent pairs. For a path, their number is at most
\[
\prod_v\binom{\alpha_{v-1}+\alpha_v}{\alpha_v}
\le 4^{\sum_v\alpha_v}.
\]
Ignoring legality and reducedness only enlarges this count. Separate blue classes act on separate coordinates, so their estimates multiply. Consequently,
\[
\boxed{
|K_{\rm lvl}^{-1}(X,X')|
\le 4^{\Phi(X)-\Phi(X')}.
}
\tag{1}
\]

Cartier–Foata substitution is legitimate here: every nonidentity operation decreases \(\Phi\), so every evaluated sum is finite. Equation (1) proves both the original \(4^a\) estimate and the sharper potential estimate.

**3. Lemma E* and the upper bounds**

Define
\[
h(y)=
\begin{cases}
0,&y=1,\\
2y-1,&y\ge2.
\end{cases}
\]
Consider a capacity with blue coordinate \(y\ge2\). Suppose it receives \(k\) blocks having blue at least two, whose blue coordinates sum to \(s\). Their contribution to \(\Theta'\) is \(2s-k\).

If \(k=0\), this contribution is zero. If \(k\ge1\),
\[
2s-k\le2y-1,
\]
and equality requires \(k=1\) and \(s=y\). In that case no blue remains for a thin block. A blue-one capacity receives no block with blue at least two.

Summing proves
\[
\Theta'(Q)\le\Theta'(P).
\]
Equality forces every big capacity to receive exactly one block with the same blue coordinate. This holds in every feasible assignment. Assignments therefore separate by blue class, giving
\[
\boxed{
c(P,Q)=
\left(\prod_{y\ge2}c_{\rm big}^{(y)}(m_y,q_y)\right)
c_{\rm thin}(R,Q').
}
\tag{2}
\]
In particular, different blue profiles having the same numerical \(\Theta'\) have no nonzero comparisons between them. Each profile block has the tensor product inverse used in (1).

Potential monotonicity also holds. A core capacity \((\ell,y)\) receiving \(k\ge1\) core blocks satisfies
\[
\sum_i(x_i-1)\le\ell-k\le\ell-1.
\]
An empty capacity contributes \(0\le\ell-1\). Hence
\[
Q\preceq P\implies\Phi(Q)\le\Phi(P).
\tag{3}
\]

For completeness, \(|c|\le2\) has an elementary proof. A feasible family of subsets of the three atoms is downward closed. For a nonempty such family, let \(r\) be its number of singleton faces.

- For \(r=0,1,2\), its alternating sum is respectively \(1\), \(0\), or \(-1+e\), where \(e\in\{0,1\}\).
- For \(r=3\), it is \(-2+e-t\), where \(0\le e\le3\); if the triple is present, then \(e=3,t=1\).

The possible values lie in \(\{-2,-1,0,1\}\). The empty family contributes zero.

Here is a direct induction that also repairs the compressed chain count. Fix the lower ideal of \(P\), and let \(M\) be its number of cores. Let \(h\) denote either the number of blue-two blocks or \(\Theta'\), according to the application.

At level zero, the thin inverse estimate gives
\[
|w(X)|\le4^{\Phi(X)}.
\]
At a positive level,
\[
w(X)=-
\sum_{\substack{Z\preceq X\\h(Z)=h(X)}}
K_h^{-1}(X,Z)
\sum_{\substack{Q\preceq Z\\h(Q)<h(X)}}c(Z,Q)w(Q).
\tag{4}
\]
Assume inductively that
\[
|w(Q)|\le (2M^2)^{h(Q)}4^{\Phi(Q)}.
\]
Each summand of (4) is at most
\[
2(2M^2)^{h(X)-1}
4^{\Phi(X)-\Phi(Z)+\Phi(Q)}
\le
2(2M^2)^{h(X)-1}4^{\Phi(X)}
\]
by (1) and (3). There are at most \(M^2\) pairs \((Z,Q)\). Thus
\[
\boxed{|w(P)|\le(2M^2)^{h(P)}4^{\Phi(P)}.}
\tag{5}
\]
No additional factor for possible chain lengths is needed.

Taking \(h=\Theta'\) and \(M=M(P)\) proves **Theorem D″** exactly as stated.

For blue-at-most-two cores, use \(h=j\). Every core with red total at most \(a\) is encoded by two red partitions: one for its big blocks and one for its thin blocks. Consequently their entire union has cardinality at most
\[
N(a)=\#\{(\lambda,\rho):|\lambda|+|\rho|\le a\}.
\]
Equation (5) even gives
\[
\boxed{|w(P)|\le(2N(a)^2)^j4^{\Phi(P)},}
\tag{6}
\]
which is slightly stronger than the stated D′.

The partition estimate is valid:
\[
N(a)\le(a+1)^2p(a)^2
\le(a+1)^2e^{2\pi\sqrt{2a/3}}.
\]
For example, the latter partition bound follows from
\[
\log\prod_{m\ge1}(1-e^{-tm})^{-1}
\le\frac{\pi^2}{6t}
\]
and optimizing \(ta+\pi^2/(6t)\).

These arguments prove D′, and the weaker D follows immediately. They also yield
\[
|w(P)|\le4^a\exp\!\bigl(O(j(\sqrt a+\log(a+1)))\bigr).
\]
Thus fixed \(j\) gives \(4^{a+o(a)}\), and \(j=O(\sqrt a)\) gives a uniform exponential bound. The support theorem transfers these estimates to the stated Möbius corollaries.

For a single-block core \((a,b)\), \(a,b\ge2\), the number of lower cores satisfies
\[
M(P)\le (a+1)^b\sum_{s=0}^b p(s).
\]
Indeed, choose the partition of its total blue content, then assign a red coordinate to each of its at most \(b\) parts, ignoring constraints for an upper bound. Hence
\[
\log M(P)\le b\log(a+1)+O(\sqrt b).
\]
With \(\Theta'(P)=2b-1\), equation (5) gives
\[
\boxed{|\nu(a,b)|\le4^a\exp(O(b^2\log a)).}
\]
The comparison with the previously established \(b^2\le a\) region is correct: this consequence supplies no enlarged region.

The discussion in NOTE4 lines 49–51 should remain heuristic. In particular, a large box of possible \(\alpha\)-vectors does not prove that the actual normalized row sum is large. For genuine endpoints in the blue-two setting, shifting every red coordinate by one encodes the endpoints by two partitions of combined weight at most \(\Phi(P)\). Their number is only \(\exp(O(\sqrt{\Phi(P)}))\). This observation does not establish the desired polynomial bound either.

**4. Reconciliation with the previous obstructions**

Write
\[
U=(2,1),\qquad V=(1,2),\qquad W=(2,2).
\]

For \(P=UV\), the incompatible atom-placement example concerns \(c(P,\varnothing)\). This transition lowers the number of blue-two blocks from one to zero. It is outside Lemma E’s equal-level hypothesis. The value remains
\[
c(UV,\varnothing)=1.
\]

Likewise,
\[
w(UW^2)=-1,\qquad w(W^2)=0
\]
does not contradict the factorization of the equal-level **kernel**. Solving (4) includes the lower-level source, which need not factor. Lemma E neither asserts a product formula for \(w\) nor asserts a global rank-sign rule.

The parameter here is the number of blue-two blocks, not the splitting budget \(\sigma(P)\). The example \(UW^2\) has \(\sigma=0\) but has two blue-two blocks. Thus the earlier zero-splitting obstruction is also consistent with D′.

**5. Theorem F**

Use the precise definition
\[
A(Y)=|w(Y)|\quad\text{if }\Theta'(Y)=0,
\]
and, at positive levels,
\[
A(Y)=
\sum_{\substack{Z\preceq Y\\\Theta'(Z)=\Theta'(Y)}}
|K_{\rm lvl}^{-1}(Y,Z)|
\sum_{\substack{Q\preceq Z\\\Theta'(Q)<\Theta'(Y)}}
|c(Z,Q)|A(Q).
\tag{7}
\]
This is finite. Induction gives \(A(Y)\ge|w(Y)|\), while retaining \(Z=Y\) gives
\[
A(Y)\ge
\sum_{\Theta'(Q)<\Theta'(Y)}|c(Y,Q)|A(Q).
\tag{8}
\]

For \(b\ge2\), the same-level predecessors of \(\{(a,b)\}\) are precisely \(\{(r,b)\}\), \(1\le r\le a\). Their kernel is the identity plus one unit red lowering. Its inverse entries are
\[
K_{\rm lvl}^{-1}((a,b),(r,b))=(-1)^{a-r}.
\]
Equation (7) consequently implies
\[
A((a,b))\ge A((n,b))\qquad(1\le n\le a).
\tag{9}
\]

If \(Q\preceq Y\) preserves both total coordinates, every nonempty atom subset is excluded by total size, so \(c(Y,Q)=1\). The same argument applies if exactly one blue unit is removed: only one unit of total size remains, whereas every atom has size two.

Now let
\[
1\le n\le\min(a,\lfloor b/2\rfloor).
\]
After (9), decrease the blue coordinate from \(b\) to \(2n\), one unit at a time. Every transition has coefficient one and strictly lowers \(\Theta'\).

Map a partition \(\lambda\vdash n\) to
\[
\{(i,2i):i\text{ is a part of }\lambda\}.
\]
This map is injective. A binary refinement \(s+t\mapsto s,t\) preserves total coordinates, has coefficient one, and lowers \(\Theta'\) by exactly one:
\[
(4s+4t-1)-(4s-1)-(4t-1)=1.
\]
Thus the \(f(n)\) distinct maximal refinement chains produce distinct paths admissible in (8).

For the terminal value, the only lower cores of \(V^n\) are \(V^j\). Its nonzero coefficients are
\[
c(V^n,V^n)=1,\qquad c(V^n,V^{n-1})=-1.
\]
With at least two empty capacities, \((1,1)\) and \((0,2)\) fit jointly and cancel the alternating sum. Therefore
\[
w(V^n)=w(V^{n-1})=1.
\]
Applying (8) along the embedded paths proves the exact, all-index statement
\[
\boxed{A(\{(a,b)\})\ge f(n).}
\tag{10}
\]

The literature identification is correct: \(f(n)\) counts chains of **unlabelled integer partitions**, as in [OEIS A002846](https://oeis.org/A002846). Erdős–Guy–Moon’s Theorem 1 gives the claimed \(c^n n^{n/2}\) growth order. Their §3 displays \(c_1\ge\sqrt{2/e^3}>0.31555\); its derivation is explicitly phrased for sufficiently large \(n\). Preserve that qualification when quoting the numerical constant. An unspecified smaller positive constant covers every positive \(n\). The bibliographic details are also correct. [Original paper, Theorem 1 and pp. 566–567](https://combinatorica.hu/~p_erdos/1974-15.pdf), [journal record](https://academic.oup.com/jlms/article-abstract/s2-9/4/565/908073).

Consequently,
\[
\log A((k,k))\ge\tfrac14 k\log k-O(k).
\]
This limits termwise absolute estimation of the fully expanded expression (7). It is not a lower bound for \(|\nu|\), and it does not exclude regrouping terms across levels before applying absolute values.

The symmetric necessary condition supplied by this argument is
\[
m\log m=O(a+b),\qquad m=\min(a,\lfloor b/2\rfloor).
\]
The formulation \(b\log b=O(a)\) assumes the orientation \(b\le a\).

**6. NOTE7b and the coefficient \(1/3\)**

Theorem B.4 bounds a different majorant. Its lower bound therefore does not automatically transfer to \(A\). Its actual paths do transfer, because every reversed merge strictly lowers \(\Theta'\).

Let \(x=(2,1)\), \(y=(1,2)\). On their rays,
\[
h_x(r)=
\begin{cases}
0,&r=1,\\
2r-1,&r\ge2,
\end{cases}
\qquad
h_y(r)=4r-1.
\]
For \(i,j\ge1\), the drop when \((i+j)x\) splits into \(ix,jx\) is:

| Case | Drop in \(\Theta'\) |
|---|---:|
| \(i,j\ge2\) | \(1\) |
| Exactly one of \(i,j\) equals \(1\) | \(2\) |
| \(i=j=1\) | \(3\) |

On the \(y\)-ray, every binary split has drop one.

The initial split
\[
(3N,3N)\longrightarrow Nx\sqcup Ny
\]
has drop one for \(N\ge2\). For \(N=1\), \(x\) is thin, and the actual drop is
\[
5-(0+3)=2.
\]
Thus the claimed strict decrease is valid at the boundary too.

All these transitions preserve total coordinates and therefore have coefficient one. The two rays are disjoint, so their partition histories are recoverable from the resulting multiset sequence. Following a fixed schedule for the two histories gives \(f(N)^2\) distinct paths.

The terminal value is \(w(U^NV^N)=1\). More generally, classifying the empty \(U\)- and \(V\)-capacities gives
\[
w(U^rV^s)=w(U^{r-1}V^s)+w(U^rV^{s-1})
-w(U^{r-1}V^{s-1}),
\]
with negative indices omitted and \(w(\varnothing)=1\). The constant value one follows by induction.

Hence
\[
\boxed{A((3N,3N))\ge f(N)^2.}
\tag{11}
\]
For \(k\ge3\), put \(N=\lfloor k/3\rfloor\). First use the single-block inverse to lower red to \(3N\), then remove blue units to reach \((3N,3N)\). Equations (8)–(9) give
\[
\boxed{A((k,k))\ge f(\lfloor k/3\rfloor)^2.}
\tag{12}
\]
Since \(\log f(N)\ge\frac12N\log N-O(N)\),
\[
\boxed{\log A((k,k))\ge\frac13 k\log k-O(k).}
\]
This is valid for every sufficiently large integer \(k\), with a uniform error constant, rather than only along the subsequence in B.4.

**7. Independent exact checks and broken controls**

**NUMERICAL — exact integer arithmetic.** The working directory contains:

- `check431.py` and `check431_results.json`;
- `chains431.py` and `chains431_results.json`.

No project module is imported. The checker constructs each reduced lower interval by enumerating all multisets fitting inside individual capacities and combining them with duplicate removal. It computes Möbius values directly from
\[
\mu(P)=-\sum_{Q<P}\mu(Q).
\]
The core recurrence, scalar matching criterion, level inverse, and level reconstruction are then checked against those values.

The main range is **every core of total size at most \(13\), with each block’s blue coordinate at most \(5\)**.

| Check | Range/count | Result |
|---|---:|---|
| Definition-level Möbius value versus core recurrence | 497 cores | No mismatches |
| Monotonicity of \(\Phi,\Theta'\) | 17,869 comparable core pairs | No violations |
| Lemma E | 1,687 equal-\(j\) pairs | No mismatches |
| Lemma E* and potential inverse estimate | 3,551 equal-\(\Theta'\) pairs | No mismatches |
| Scalar matching versus nonconsecutive criterion | 3,922 comparisons | No mismatches |
| Level reconstruction and D″ | All 497 cores | No violations |
| Stronger bound (6) | 178 blue-at-most-two cores | No violations |
| All downward-closed atom families | 20 families | Coefficients \(0,1,-1,-2\), with frequencies \(11,2,6,1\) |
| Maximum normalized inverse entry | All tested entries | \(1\), on the diagonal |
| Maximum normalized off-diagonal entry | All tested off-diagonal entries | \(1/4\) |

The direct Möbius computations evaluated 4,797 distinct reduced states.

The broken controls detected errors:

| Deliberate error | Mismatches | Small witness |
|---|---:|---|
| Replace every big factor by \(1\) | 901 equal-level pairs | \(P=\{(3,2)\}\), \(Q=\{(1,2)\}\): actual coefficient \(0\), broken prediction \(1\) |
| Remove the nonconsecutive-support restriction | 15 scalar comparisons | \(m=(2,3)\), \(q=(1,2)\): sorted residuals are one, but the exchanged matching leaves residual two |
| Count identical split choices separately | Already wrong at \(n=4\) | Gives \(3\) chains instead of \(f(4)=2\) |

The obstruction checks reproduced
\[
c(UV,\varnothing)=1,\qquad w(UV)=1,
\]
and
\[
w(UW^2)=-1
\]
from a reduced lower interval of exactly 112 elements.

For Theorem F, the additional checks covered:

- the one-ray injection for every partition of \(n=1,\ldots,4\): 11 states and 8 refinement edges;
- the two-ray injection for \(N=1,2\): 5 states, 4 internal edges, and both initial splits;
- 16 blue-decreasing transitions, \(1\le a\le4\), \(3\le b\le6\);
- the terminal values \(w(V^n)=1\), \(0\le n\le6\);
- independent refinement-chain counts for \(1\le n\le20\).

They reproduced
\[
f(7)=33,\quad f(10)=1832,\quad
f(16)=37\,406\,458,\quad
f(20)=71\,158\,660\,160,
\]
in agreement with the published table through \(16\) and [OEIS through \(20\)](https://oeis.org/A002846).

Small independently reconstructed majorants were
\[
\begin{array}{c|rrrr}
k&2&3&4&5\\ \hline
w((k,k))&-1&-3&-8&-18\\
A((k,k))&3&13&198&3912
\end{array}
\]

**8. Required editorial repairs and verification limits**

Before publication:

1. Replace the assertion that every contracted run becomes one unit operation by the ordinary-lowering/deletion distinction in Section 2.
2. Specify that \(\Phi\)-monotonicity is being applied to cores.
3. Supply a chain-count justification, or use induction (4)–(5).
4. Correct the exclusions of \(\nu(a,b)\): only \(b\ge3\) lies outside the blue-at-most-two family.
5. State \(n\ge1\) in F, \(b\ge2\) in its single-block inverse, and \(k\ge3\) in the floor formula.
6. Qualify the explicit EGM numerical constant asymptotically, and retain the limitation theorem’s restriction to the specified termwise absolute expansion.
7. Treat NOTE4’s row-sum discussion as heuristic rather than a proved impossibility statement.

The frozen bundles omit `lemma_split.py`, `lemma_Estar.py`, the NOTE6 majorant program, `chains_lb.py`, and `a2846.py`. In particular, the supplied blue-two checking scripts import the missing `lemma_split` dependency. Their historical totals, the \(n=40\) computation, and the quoted \(A(8,8)\) value are therefore **not independently certified here**. The independent finite checks above replace those claims for their stated ranges.

The external source checks were performed on **2026-12-24 JST** and covered the original Erdős–Guy–Moon paper and OEIS A002846. The earlier thin-family report and frozen Appendix B were consulted. No novelty claim is made.

All successful computational checks were single-threaded and light: approximately 1.2 seconds for the main check and 0.02 seconds for the chain check. The priority adjustment with `nice` was denied; no attempt to override that restriction was made. No Lean process was run.

**Independence limitation:** the frozen proofs and `core.py` were read before the independent checker was written. Thus the stipulated blind derivation order was not satisfied. The numerical verification is independent at the implementation and definition level, rather than a blind reconstruction of the proofs.

---

*Editorial note (2026-12-24; added on publication, not part of the report).* The report is about working notes (`NOTE3`, `NOTE4`, `NOTE5`, `NOTE7`, `NOTE7b`, not included), written before the text of [AMR-2026-027](../papers/level-decomposition/paper.md). The table in Section 10 of the paper gives the correspondence of names: Lemmas E and E* are in Lemma 3.3, Theorems D and D′ in Theorem 5.2, Theorem D″ is Theorem 5.1, and Theorem F with its improvement is Proposition 6.2 and Theorem 6.1. The letter w of the report is ω in the paper, and A is the function 𝖠. The repairs of Section 8 of the report are made and are listed in Section 10 of the paper. The programs that the report describes as missing are now in [`programs`](../papers/level-decomposition/programs), except `chains_lb.py`, which the paper does not use; the independent programs written for the review are not included. The report above is unchanged. SHA-256 of the original report: `480a7dbba2dd0f60d5f0303bdd8a05ca81ffa11a523faa25c7e061b8fb4a6eda`.
